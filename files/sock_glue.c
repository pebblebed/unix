/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The kernel's socket layer over the network daemon (PLAN.md, n2b;
 * doc/sock-survey.md; doc/netsock.md, the wire): the trusted half.
 * The table's words, its waits and what a notification may write are
 * the emitted files/sock.c (files/sock.lean, with the theorems of
 * sock_wake.lean, sock_step.lean and sock_cover.lean); the requests
 * and their replies travel on a connection of files/fuse.c's, emitted
 * and unchanged. This file is /dev/netsock's descriptor, a table's
 * making and its free, the socket file's operations, each request's
 * encoding and each reply's checks, the notifications' decoding, and
 * socket(2) and connect(2); from n2c (the wire's 1.1) datagram
 * sockets, bind and the names, and the family's options; from 1.2
 * TCP listeners and accepted streams.
 * Trusted C (arch/x86_64/INVARIANTS.md).
 *
 * No protocol is here: a call becomes a request, and a wait is on the
 * socket's word or its receive reservation. The daemon is not
 * trusted. A reply is used only through fuse_request's contract
 * (at most `cap` bytes, an error in (-512, 0]). Each reply is
 * checked against its request below. Any other length is EIO.
 * A notification is checked whole before
 * sock_notify sees it. No lock is held anywhere in this file, so
 * none is held across a wait; every wait is fuse_request's (ended by
 * the abort or by the thread's dying) or a readiness or reservation
 * wait (ended by a signal or an optional deadline). */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "arch/x86_64/hal/apic.h"
#include "scheduler/ccb.h"
#include "arch/x86_64/hal/trap.h"
#include "arch/x86_64/hal/user.h"
#include "files/vfs.h"
#include "files/fd.h"
#include "files/fdtab_prims.h"
#include "files/fuse.h"
#include "files/fuse_prims.h"
#include "files/netsock.h"
#include "files/pipe_prims.h"
#include "files/sock.h"
#include "files/sock_glue.h"
#include "files/sock_prims.h"
#include "files/unix.h"
#include "memory_management/slab_alloc/slab.h"
#include "memory_management/page_alloc/frame.h"
#include "proc/proc.h"
#include "syscall/dispatch_prims.h"
#include "syscall/syscall.h"
#include "devices/tty/tty.h"
#include "threads/thread.h"
#include "threads/thread_prims.h"
#include "time/callout.h"
#include "lib/string.h"
#include "lib/panic.h"

uint64_t netsock_ctr;

#define NS_MAX_SEND (FUSE_ARG_MAX - sizeof(struct netsock_send_in))    /* INIT's max_send: 2040 */
#define NS_STAGE    2048                                                /* a read's stage */
#define NS_MAX_RECV 4080                                                /* INIT's max_recv */
#define NS_INLINE (FUSE_ARG_MAX - sizeof(struct netsock_sendto_in))  /* a datagram's bytes: 2024 */

_Static_assert(sizeof(struct netsock_in_header) == sizeof(struct fuse_in_header) &&
               sizeof(struct netsock_out_header) == sizeof(struct fuse_out_header) &&
               offsetof(struct netsock_in_header, sock) == offsetof(struct fuse_in_header, nodeid) &&
               offsetof(struct netsock_in_header, pid) == offsetof(struct fuse_in_header, pid),
               "the wire's headers are the connection's");
_Static_assert(NETSOCK_READ_MIN == FUSE_MIN_READ_BUFFER && NETSOCK_DEV_MAJOR == FUSE_MAJOR, "the descriptor's");
_Static_assert(NETSOCK_SEQ_MAX == SOCK_SEQ_MAX && NETSOCK_EV_ALL < SOCK_SEQ_STEP, "sock_notify's bounds");
_Static_assert(NETSOCK_EV_IN == POLLIN && NETSOCK_EV_OUT == POLLOUT && NETSOCK_EV_ERR == POLLERR &&
               NETSOCK_EV_HUP == POLLHUP && NETSOCK_EV_RDHUP == EPOLLRDHUP, "the mask is poll's");
_Static_assert(NS_MAX_SEND <= NETSOCK_IO_MAX && NS_MAX_RECV <= NETSOCK_IO_MAX && NS_STAGE <= NS_MAX_RECV &&
               NS_MAX_RECV <= FUSE_REPLY_MAX - sizeof(struct fuse_out_header), "INIT's bounds");
_Static_assert(sizeof(struct netsock_listen_in) <= FUSE_ARG_MAX &&
               sizeof(struct netsock_accept_in) <= FUSE_ARG_MAX &&
               sizeof(struct netsock_accept_out) <= NS_MAX_RECV, "TCP server requests and replies fit");
_Static_assert(sizeof(struct netsock_init_in) <= FUSE_NOREPLY_MAX, "INIT is kept in the connection");
_Static_assert(NS_INLINE <= NS_MAX_SEND && NS_INLINE <= NS_STAGE && NS_INLINE <= RECORD_SCRATCH,
               "a 1.1 datagram fits one SENDTO and one stage");
_Static_assert(SOCK_SLOT_BLK * sizeof(struct sock_slot) <= KMALLOC_MAX && sizeof(struct netsock) <= KMALLOC_MAX,
               "a table is slab objects");

/* --- The table --------------------------------------------------------- */

/* The live table, NULL for none; and the gate: a count of the threads
 * between their look at `ns_cur` and their reference. The device's
 * release exchanges NULL in and then waits for the gate to read 0, so
 * whoever saw the table has its reference before the open's is put
 * (every access is a locked instruction or sequentially consistent). */
static struct netsock *ns_cur;
static uint64_t ns_gate;
static uint64_t ns_busy;                /* 1 while an open of /dev/netsock lives */

static void ns_free(struct netsock *n)
{
    for (uint64_t b = 0; b < NETSOCK_SOCK_MAX / SOCK_SLOT_BLK; b++)
        if (n->blk[b] != NULL)
            kfree(n->blk[b]);
    if (n->conn != NULL)
        fuse_conn_put(n->conn);
    kfree(n);
}

static struct netsock *ns_new(void)
{
    struct netsock *n = kmalloc(sizeof *n);
    if (n == NULL)
        return NULL;
    memset(n, 0, sizeof *n);
    n->refs = 1;
    n->conn = fuse_conn_new();
    if (n->conn == NULL) {
        ns_free(n);
        return NULL;
    }
    for (uint64_t b = 0; b < NETSOCK_SOCK_MAX / SOCK_SLOT_BLK; b++) {
        n->blk[b] = kmalloc(SOCK_SLOT_BLK * sizeof(struct sock_slot));
        if (n->blk[b] == NULL) {
            ns_free(n);
            return NULL;
        }
        memset(n->blk[b], 0, SOCK_SLOT_BLK * sizeof(struct sock_slot));
    }
    return n;
}

static void ns_put(struct netsock *n)
{
    if (__atomic_fetch_sub(&n->refs, 1, __ATOMIC_ACQ_REL) == 1)
        ns_free(n);
}

/* The live table with a reference, or NULL. */
static struct netsock *ns_get(void)
{
    (void)__atomic_fetch_add(&ns_gate, 1, __ATOMIC_SEQ_CST);
    struct netsock *n = __atomic_load_n(&ns_cur, __ATOMIC_SEQ_CST);
    if (n != NULL)
        (void)__atomic_fetch_add(&n->refs, 1, __ATOMIC_ACQ_REL);
    (void)__atomic_fetch_sub(&ns_gate, 1, __ATOMIC_SEQ_CST);
    return n;
}

static uint64_t my_pid(void)
{
    struct proc *p = thread_self()->proc;
    return p != NULL ? p->pid : 0;
}

/* --- /dev/netsock ------------------------------------------------------ */

/* A notification, whole, in kernel memory; h is its header. */
static uint64_t ns_notify(struct netsock *n, const struct record_msg *m, const struct netsock_out_header *h)
{
    if (h->error == NETSOCK_NOTIFY_INIT) {
        struct netsock_notify_init a;
        if (m->n != sizeof *h + sizeof a)
            return ERR(EINVAL);
        record_msg_copy(&a, m, sizeof *h, sizeof a);
        if (a.major != NETSOCK_MAJOR_VERSION)
            return ERR(EPROTO);
        if (a.flags != 0 || a.zero != 0)
            return ERR(EINVAL);
        uint64_t was = 0;
        /* Claim INIT before writing the version. A rejected second
         * notification must never enable later opcodes. */
        if (!__atomic_compare_exchange_n(&n->ready, &was, 2, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE))
            return ERR(EINVAL);
        __atomic_store_n(&n->minor, a.minor, __ATOMIC_RELAXED);
        __atomic_store_n(&n->ready, 1, __ATOMIC_RELEASE);
        return m->n;
    }
    if (h->error == NETSOCK_NOTIFY_READY) {
        struct netsock_notify_ready a;
        if (m->n != sizeof *h + sizeof a)
            return ERR(EINVAL);
        record_msg_copy(&a, m, sizeof *h, sizeof a);
        if (a.zero != 0 || (a.mask & ~(uint32_t)NETSOCK_EV_ALL) != 0 || a.seq == 0 || a.seq > NETSOCK_SEQ_MAX)
            return ERR(EINVAL);
        uint64_t r = sock_notify(n, a.sock, a.seq, a.mask);
        return IS_ERR(r) ? r : m->n;
    }
    return ERR(EINVAL);
}

/* One whole message of the daemon's: a notification (unique 0, its
 * code in `error`), or a reply, which is the connection's. */
static uint64_t ns_dev_write(struct netsock *n, const struct record_msg *m)
{
    struct netsock_out_header h;
    if (m->n < sizeof h)
        return ERR(EINVAL);
    record_msg_copy(&h, m, 0, sizeof h);
    if (h.len != m->n)
        return ERR(EINVAL);
    if (h.unique == 0)
        return ns_notify(n, m, &h);
    return fuse_dev_write(n->conn, m);
}

static uint64_t dev_read_op(struct file *f, void *buf, uint64_t n)
{
    struct netsock *ns = f->priv;
    return fuse_dev_read(ns->conn, f->flags & O_NONBLOCK, buf, n);
}

static uint64_t dev_write_op(struct file *f, const void *buf, uint64_t n)
{
    struct record_msg m = { .n = n, .part = { buf } };
    return ns_dev_write(f->priv, &m);
}

static uint64_t dev_write_msg_op(struct file *f, const struct record_msg *m)
{
    return ns_dev_write(f->priv, m);
}

static uint64_t dev_poll_op(struct file *f)
{
    return fuse_poll(((struct netsock *)f->priv)->conn);
}

static uint64_t dev_gen_op(struct file *f)
{
    return __atomic_load_n(&((struct netsock *)f->priv)->conn->rseq, __ATOMIC_ACQUIRE);
}

static uint64_t dev_lseek_op(struct file *f, uint64_t off, uint64_t whence)
{
    (void)f; (void)off; (void)whence;
    return ERR(ESPIPE);
}

/* The daemon's last close, its death included: the connection ends
 * (every request answered ENOTCONN), then every socket of the table
 * is dead and its sleepers woken (sock_cover.lean, abort_covers); the
 * table is no longer the live one, and the open's reference goes once
 * nobody is between a look at it and a reference. */
static void dev_release_op(struct file *f)
{
    struct netsock *n = f->priv;
    fuse_abort(n->conn);
    sock_abort(n);
    (void)__atomic_exchange_n(&ns_cur, NULL, __ATOMIC_SEQ_CST);
    while (__atomic_load_n(&ns_gate, __ATOMIC_SEQ_CST) != 0)
        sleep_ticks(1);
    ns_put(n);
    __atomic_store_n(&ns_busy, 0, __ATOMIC_SEQ_CST);
}

static const struct file_ops netsock_dev_ops = {
    .read = dev_read_op, .write = dev_write_op, .lseek = dev_lseek_op, .poll = dev_poll_op,
    .release = dev_release_op, .gen = dev_gen_op,
    .msg_max = FUSE_REPLY_MAX, .msg_toolong = ERR(EINVAL),
    .write_msg = dev_write_msg_op,
};

/* One open at a time. The connection is mounted at once and INIT is
 * its first request; no socket is made on the table until the daemon
 * has answered it (NOTIFY_INIT). A refused open keeps the major's
 * table, whose release is none. */
uint64_t netsock_open(struct file *f)
{
    uint64_t was = 0;
    if (!__atomic_compare_exchange_n(&ns_busy, &was, 1, 0, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST))
        return ERR(EBUSY);
    struct netsock *n = ns_new();
    if (n == NULL) {
        __atomic_store_n(&ns_busy, 0, __ATOMIC_SEQ_CST);
        return ERR(ENOMEM);
    }
    n->owner = my_pid();
    (void)fuse_mount(n->conn);
    struct netsock_init_in a = { .major = NETSOCK_MAJOR_VERSION, .minor = NETSOCK_MINOR_VERSION,
                                 .max_send = NS_MAX_SEND, .max_recv = NS_MAX_RECV };
    struct fuse_req q = { .opcode = NETSOCK_INIT, .nodeid = 0, .arg = &a, .arglen = sizeof a };
    uint64_t r = fuse_request_noreply(n->conn, &q);
    if (r != 0) {                       /* the opener is dying: nothing was made */
        ns_free(n);
        __atomic_store_n(&ns_busy, 0, __ATOMIC_SEQ_CST);
        return r;
    }
    f->priv = n;
    f->flags |= FILE_RECORD;
    f->ops = &netsock_dev_ops;
    (void)__atomic_exchange_n(&ns_cur, n, __ATOMIC_SEQ_CST);
    return 0;
}

/* --- A socket ----------------------------------------------------------- */

#define SOCK_STREAM_ 1                  /* SOCK_STREAM and SOCK_DGRAM, as socket(2) has them */
#define SOCK_DGRAM_  2
#define SK_CONNECT  1                   /* CONNECT sent or stream accepted */
#define SK_RCVTIMEO 2                   /* timeout set at least once */
#define SK_SNDTIMEO 4
#define SK_LISTEN   8                   /* a stream LISTEN succeeded */

/* Linux option numbers carried unchanged on the wire. */
#define IPPROTO_IP    0
#define IP_RECVERR    11
#define IPPROTO_TCP   6
#define TCP_NODELAY   1
#define TCP_KEEPIDLE  4
#define TCP_KEEPINTVL 5
#define TCP_KEEPCNT   6
#define SO_REUSEADDR  2
#define SO_TYPE       3
#define SO_ERROR      4
#define SO_BROADCAST  6
#define SO_SNDBUF     7
#define SO_RCVBUF     8
#define SO_KEEPALIVE  9
#define SO_LINGER     13
#define SO_REUSEPORT  15
#define SO_RCVTIMEO   20
#define SO_SNDTIMEO   21

struct sock {
    struct netsock *n;                  /* one reference */
    uint64_t id;
    uint64_t state;                     /* SK_*, only ever set, by a locked or */
    uint64_t type;                      /* SOCK_STREAM or SOCK_DGRAM, for good */
    uint32_t recverr;                   /* UDP option only, no error queue */
    uint64_t receiving;                 /* one TCP reader owns the stage */
    uint64_t unread;                    /* retained bytes, also sampled by poll */
    uint64_t read_gen;                  /* local readiness changes */
    struct frame *stage;
    uint64_t start;                     /* first retained byte in stage */
};

/* The daemon serves 1.1's requests (datagrams, bind, names). */
static bool ns_v11(const struct netsock *n)
{
    return __atomic_load_n(&n->minor, __ATOMIC_RELAXED) >= 1;
}

static uint64_t sk_slot(const struct sock *sk) { return sk->id % NETSOCK_SOCK_MAX; }

static uint64_t sk_word(const struct sock *sk)
{
    return __atomic_load_n(&sock_slot(sk->n, sk_slot(sk))->word, __ATOMIC_ACQUIRE);
}

static uint64_t sk_connected(const struct sock *sk)
{
    return __atomic_load_n(&sk->state, __ATOMIC_ACQUIRE) & SK_CONNECT;
}

/* Whether a call waits on the word before its request: always on a
 * datagram socket, whose mask is live from SOCKET (doc/netsock.md,
 * 9); on a stream once a CONNECT went (5). */
static bool sk_gated(const struct sock *sk)
{
    return sk->type != SOCK_STREAM_ || sk_connected(sk);
}

/* This call does not block: the file's O_NONBLOCK or the call's
 * MSG_DONTWAIT. */
#define MSG_OOB_      0x1               /* the MSG_* flags this family reads (Linux's numbers) */
#define MSG_PEEK_     0x2
#define MSG_TRUNC_    0x20
#define MSG_DONTWAIT_ 0x40
#define MSG_NOSIGNAL_ 0x4000
#define AF_UNSPEC_    0
#define AF_INET_      2
#define INADDR_ANY_   0
static uint64_t sk_nb(const struct file *f)
{
    return (f->flags & O_NONBLOCK) != 0 || (sock_call()->flags & MSG_DONTWAIT_) != 0;
}

/* What every call on a dead socket answers (doc/netsock.md, 7). */
static uint64_t sk_dead_err(const struct sock *sk)
{
    return sk_connected(sk) ? ERR(ECONNRESET) : ERR(ENOTCONN);
}

/* One request about sk and its reply: 0 with *rlen bytes (at most
 * cap) at reply, or the error. Nothing is sent for a dead socket. */
static uint64_t sk_request(struct sock *sk, uint32_t opcode, const void *arg, uint64_t arglen,
                           void *reply, uint64_t cap, uint64_t *rlen)
{
    if (sk_word(sk) == SOCK_DEAD)
        return sk_dead_err(sk);
    struct fuse_req q = { .opcode = opcode, .nodeid = sk->id, .arg = arg, .arglen = arglen,
                          .reply = reply, .cap = cap };
    uint64_t r = fuse_request(sk->n->conn, &q);
    if (r == ERR(ENOTCONN))
        return sk_dead_err(sk);
    if (rlen != NULL)
        *rlen = q.rlen;
    else if (r == 0 && q.rlen != 0)
        return ERR(EIO);                /* a body where the opcode has none */
    return r;
}

static bool ns_v13(const struct netsock *n)
{
    return __atomic_load_n(&n->minor, __ATOMIC_RELAXED) >= NETSOCK_OPTIONS_MINOR;
}

static uint64_t sk_ticks(void)
{
    return __atomic_load_n(&ccb[0].ticks, __ATOMIC_RELAXED);
}

/* Only sockets that have set a timeout need a lookup. Snapshot
 * netd's value once on the first wait, even across stale readiness
 * and short SENDs. Zero means infinite, UINT64_MAX uninitialized. */
static uint64_t sk_deadline(struct sock *sk, uint64_t which, uint64_t *deadline)
{
    if (*deadline == UINT64_MAX) {
        *deadline = 0;
        if (__atomic_load_n(&sk->state, __ATOMIC_ACQUIRE) & which) {
            struct netsock_getsockopt_in g = { .level = SOL_SOCKET, .len = 16,
                .name = which == SK_RCVTIMEO ? SO_RCVTIMEO : SO_SNDTIMEO };
            uint64_t tv[2], got;
            uint64_t r = sk_request(sk, NETSOCK_GETSOCKOPT, &g, sizeof g, tv, sizeof tv, &got);
            if (r != 0)
                return r;
            if (got != sizeof tv || tv[1] >= 1000000 || tv[0] > INT64_MAX)
                return ERR(EIO);
            if ((tv[0] || tv[1]) && tv[0] < INT64_MAX / TICK_HZ) {
                uint64_t us = TICK_MS * 1000;
                *deadline = sk_ticks() + tv[0] * TICK_HZ + (tv[1] + us - 1) / us + 1;
            }
        }
    }
    return 0;
}

static uint64_t sk_wait(struct sock *sk, uint64_t w, uint64_t which, uint64_t *deadline)
{
    uint64_t r = sk_deadline(sk, which, deadline);
    if (r)
        return r;
    uint64_t i = sk_slot(sk);
    if (*deadline == 0)
        return sock_wait(sk->n, i, w);
    /* Same sequence-before-word order as sock_wait. The sleep
     * queue compares the sequence again under its channel lock. */
    uint64_t *seq = sock_wseq(sk->n, i);
    for (;;) {
        uint64_t sq = __atomic_load_n(seq, __ATOMIC_ACQUIRE);
        uint64_t now = sk_ticks();
        if (now >= *deadline)
            return ERR(EAGAIN);
        if (sk_word(sk) != w)
            return 0;
        uint64_t ws = sleepq_wait(sock_chan(sk->n, i), seq, sq, *deadline - now, 0);
        if (ws == SLEEPQ_INTR)
            return ERR(EINTR);
        if (ws == SLEEPQ_TIMEOUT)
            return ERR(EAGAIN);
    }
}

/* Release the reservation before waking competing readers. */
static void sk_unreserve(struct sock *sk)
{
    __atomic_store_n(&sk->receiving, 0, __ATOMIC_RELEASE);
    sleepq_wake((struct wchan){ (uint64_t)sk, 1 }, UINT64_MAX);
}

/* Only the owner waits on daemon readiness. Every other reader
 * rechecks the saved bytes when it becomes the owner. Both waits
 * share one receive deadline and are interruptible. */
static uint64_t sk_reserve(struct sock *sk, uint64_t nb, uint64_t *deadline)
{
    while (__atomic_exchange_n(&sk->receiving, 1, __ATOMIC_ACQUIRE)) {
        if (nb)
            return ERR(EAGAIN);
        uint64_t r = sk_deadline(sk, SK_RCVTIMEO, deadline);
        if (r)
            return r;
        uint64_t now = sk_ticks();
        if (*deadline && now >= *deadline)
            return ERR(EAGAIN);
        struct wchan chan = { (uint64_t)sk, 1 };
        uint64_t ws = sleepq_wait(chan, &sk->receiving, 1, *deadline ? *deadline - now : 0, 0);
        if (ws == SLEEPQ_INTR)
            return *deadline ? ERR(EINTR) : ERR(ERESTARTSYS);
        if (ws == SLEEPQ_TIMEOUT)
            return ERR(EAGAIN);
    }
    return 0;
}

/* One reply or a prefix of the retained reply, under reservation.
 * Allocate before RECV so even a complete fault needs no memory. */
static uint64_t sk_recv(struct sock *sk, uint64_t max, uint64_t nb, uint64_t *deadline)
{
    uint32_t flags = (sock_call()->flags & MSG_PEEK_) ? NETSOCK_RECV_PEEK : 0;
    if (flags && !ns_v13(sk->n))
        return ERR(EOPNOTSUPP);
    uint64_t left = __atomic_load_n(&sk->unread, __ATOMIC_RELAXED);
    if (left)
        return left < max ? left : max;
    for (;;) {
        uint64_t w = sk_word(sk);
        if (!sk_gated(sk) || (w % SOCK_SEQ_STEP & (POLLIN | POLLERR | POLLHUP | EPOLLRDHUP))) {
            sk->stage = frame_alloc(FRAME_OWNER_STAGE);
            if (!sk->stage)
                return ERR(ENOMEM);
            sk->start = 0;
            struct netsock_recv_in a = { .max = (uint32_t)max, .flags = flags };
            uint64_t got = 0;
            uint64_t r = sk_request(sk, NETSOCK_RECV, &a, sizeof a, frame_virt(sk->stage), max, &got);
            if (!r && got)
                return got;
            frame_free(sk->stage);
            sk->stage = NULL;
            if (r != ERR(EAGAIN))
                return r;
        }
        if (nb)
            return ERR(EAGAIN);
        uint64_t r = sk_wait(sk, w, SK_RCVTIMEO, deadline);
        if (r)
            return r;
    }
}

/* n bytes of buf (kernel memory) to the stream, in SENDs of at most
 * NS_MAX_SEND: the count taken, n unless the call does not block or
 * is ended; an error with none taken. EPIPE raises SIGPIPE, as a
 * pipe's. */
static uint64_t sk_send(struct sock *sk, const uint8_t *buf, uint64_t n, uint64_t nb)
{
    /* A stream write has no record stage. Keep the deadline in
     * that space for all chunks of this write or writev. */
    struct thread *t = thread_self();
    uint64_t *deadline = (uint64_t *)t->exec->pack;
    if (t->stage_serial != t->sys_serial) {
        *deadline = UINT64_MAX;
        t->stage_serial = t->sys_serial;
    }
    uint64_t done = 0, err = 0;
    struct {
        struct netsock_send_in h;
        uint8_t data[NS_MAX_SEND];
    } *a = kmalloc(sizeof *a);
    _Static_assert(sizeof *a == FUSE_ARG_MAX, "a SEND is the connection's largest argument");
    if (a == NULL)
        return ERR(ENOMEM);
    memset(&a->h, 0, sizeof a->h);
    while (done < n) {
        uint64_t w = sk_word(sk);
        if (sk_gated(sk) && (w % SOCK_SEQ_STEP & (POLLOUT | POLLERR | POLLHUP)) == 0) {
            if (nb) {
                err = ERR(EAGAIN);
                break;
            }
            err = sk_wait(sk, w, SK_SNDTIMEO, deadline);
            if (err != 0)
                break;
            continue;
        }
        uint64_t k = n - done < NS_MAX_SEND ? n - done : NS_MAX_SEND;
        struct netsock_send_out o = { 0, 0 };
        uint64_t got = 0;
        memcpy(a->data, buf + done, k);
        err = sk_request(sk, NETSOCK_SEND, a, sizeof a->h + k, &o, sizeof o, &got);
        if (err == 0) {
            if (got != sizeof o || o.count == 0 || o.count > k) {
                err = ERR(EIO);
                break;
            }
            done += o.count;
            continue;
        }
        if (err != ERR(EAGAIN) || nb)
            break;
        err = sk_wait(sk, w, SK_SNDTIMEO, deadline);
        if (err != 0)
            break;
    }
    kfree(a);
    if (done != 0)
        return done;
    if (err == ERR(EPIPE) && (sock_call()->flags & MSG_NOSIGNAL_) == 0)
        pipe_sigpipe();
    return err;
}

/* Only the first chunk may wait. Even at exhaustion keep the file
 * pinned until the call ends, so a peek cannot repeat its prefix. */
static uint64_t sk_read_op(struct file *f, void *buf, uint64_t n)
{
    struct sock *sk = f->priv;
    struct sock_call *c = sock_call();
    if (!c->tcp_file) {
        uint64_t room = c->ops != NULL ? c->recv_room : fuse_call_room();
        if (IS_ERR(room))
            return room;
        if (room > NS_STAGE)
            room = NS_STAGE;
        if (room == 0)
            return 0;
        uint64_t deadline = UINT64_MAX, nb = sk_nb(f);
        uint64_t r = sk_reserve(sk, nb, &deadline);
        if (r)
            return r;
        uint64_t got = sk_recv(sk, room, nb, &deadline);
        if (IS_ERR(got) || got == 0) {
            sk_unreserve(sk);
            return got;
        }
        c->tcp_file = file_get(f);
        c->tcp_len = got;
    }
    if (c->tcp_file != f)
        return ERR(EBADF);
    uint64_t m = c->tcp_len - c->tcp_off;
    if (m > n)
        m = n;
    memcpy(buf, (uint8_t *)frame_virt(sk->stage) + sk->start + c->tcp_off, m);
    return m;
}

/* rw.c commits only after a complete chunk reached user memory. */
static void sk_commit_op(struct file *f, uint64_t n)
{
    struct sock_call *c = sock_call();
    if (n && (c->tcp_file != f || n > c->tcp_len - c->tcp_off))
        panic("bad TCP read commit");
    c->tcp_off += n;
}

/* A piece of a write: at most PIPE_BUF by the stage (files/rw.lean),
 * at most SYS_WRITE_MAX by the chunk. */
static uint64_t sk_write_op(struct file *f, const void *buf, uint64_t n)
{
    if (n == 0)
        return 0;
    return sk_send(f->priv, buf, n, sk_nb(f));
}

/* --- A datagram socket (n2c) -------------------------------------- */

_Static_assert(NETSOCK_DGRAM_MAX == RECORD_MSG_MAX && FRAME_SIZE == RECORD_PART,
               "a UDP payload fits the record gather");
static uint64_t dg_next;

static bool ns_v12(const struct netsock *n)
{
    return __atomic_load_n(&n->minor, __ATOMIC_RELAXED) >= 2;
}

/* Independent ids let concurrent calls on one socket interleave.
 * A failed exchange may have left a prefix at the daemon. */
static void dg_abort(struct sock *sk, uint64_t id)
{
    struct fuse_req q = { .opcode = NETSOCK_DG_ABORT, .nodeid = sk->id,
                          .arg = &id, .arglen = sizeof id };
    (void)fuse_request_noreply(sk->n->conn, &q);
}

struct dg_stage {
    /* Other record readers use the first two words as length and
     * offset. Leave an empty stage if the fd changes between iovecs. */
    uint64_t len, off;
    struct netsock_recvfrom_out o;
    uint8_t bytes[NS_STAGE];
};
_Static_assert(sizeof(struct dg_stage) <= SOCK_CALL_OFF, "one reply fits before the call state");

struct dg_pages {
    struct record_msg msg;
    struct frame *fr[RECORD_PARTS];
    uint64_t count;
};

_Static_assert(sizeof(struct dg_pages) <= KMALLOC_MAX && FUSE_ARG_MAX <= KMALLOC_MAX,
               "the frame list and the request each fit a slab");

/* The call owns the pages across readv's vectors, even if the file
 * goes away. Only the call state, never the shared stage, holds pointers. */
static void dg_read_done(void)
{
    struct sock_call *c = sock_call();
    struct dg_pages *p = c->pages;
    if (p != NULL) {
        for (uint64_t i = 0; i < p->count; i++)
            frame_free(p->fr[i]);
        kfree(p);
        c->pages = NULL;
    }
}

/* The dispatcher may have counted earlier chunks or iovecs before
 * a fault. Commit only a complete payload, independently of any
 * subsequent fault writing the address or message header. */
uint64_t inet_read_done(uint64_t ret)
{
    struct sock_call *c = sock_call();
    dg_read_done();
    if (!c->tcp_file)
        return ret;
    struct sock *sk = c->tcp_file->priv;
    uint64_t left = __atomic_load_n(&sk->unread, __ATOMIC_RELAXED);
    bool retained = left != 0;
    bool complete = c->tcp_off == c->tcp_len;
    if (!complete)
        ret = ERR(EFAULT);
    if (!(c->flags & MSG_PEEK_)) {
        if (!left)
            left = c->tcp_len;
        if (complete) {
            sk->start += c->tcp_len;
            left -= c->tcp_len;
        }
        __atomic_store_n(&sk->unread, left, __ATOMIC_RELEASE);
    }
    if (!left) {
        frame_free(sk->stage);
        sk->stage = NULL;
    }
    bool changed = retained != (left != 0);
    if (changed)
        (void)__atomic_fetch_add(&sk->read_gen, 1, __ATOMIC_ACQ_REL);
    sk_unreserve(sk);
    if (changed)
        poll_notify();
    file_put(c->tcp_file);
    c->tcp_file = NULL;
    return ret;
}

/* Validate the complete datagram before handing a byte to the read
 * loop. Small or truncated receives stay in the pack, larger ones
 * use frames. */
static uint64_t dg_take(struct sock *sk, struct dg_stage *st, uint64_t id, uint64_t room)
{
    bool parts = id != 0;
    struct sock_call *c = sock_call();
    uint32_t pflag = (c->flags & MSG_PEEK_) ? NETSOCK_RECV_PEEK : 0;
    uint64_t max = room < NS_STAGE ? room : NS_STAGE;
    struct netsock_dg_in a = { .id = id, .size = NS_STAGE, .flags = pflag };
    struct netsock_recvfrom_in old = { .max = (uint32_t)max, .flags = pflag };
    st->len = st->off = 0;
    for (;;) {
        uint64_t got = 0;
        uint64_t cap = sizeof st->o + (parts ? NS_STAGE : max);
        uint64_t r = parts ? sk_request(sk, NETSOCK_DG_RECV, &a, sizeof a, &st->o, cap, &got)
                           : sk_request(sk, NETSOCK_RECVFROM, &old, sizeof old, &st->o, cap, &got);
        if (r != 0)
            return a.off && r == ERR(EAGAIN) ? ERR(EIO) : r;
        uint64_t len = st->o.len;
        if (got < sizeof st->o || len > NETSOCK_DGRAM_MAX || len < a.off ||
            (st->o.addrlen != 0 && st->o.addrlen != SOCKADDR_IN_LEN))
            return ERR(EIO);
        uint64_t n = got - sizeof st->o;
        uint64_t want = parts ? (len - a.off < NS_STAGE ? len - a.off : NS_STAGE)
                              : (len < max ? len : max);
        if (n != want)
            return ERR(EIO);
        if (!a.off) {
            c->namelen = st->o.addrlen;
            memcpy(c->name, st->o.addr, c->namelen);
            c->dg_len = parts ? len : n;
            c->dg_total = len;
            if (c->dg_len == n)
                return 0;
            c->pages = kmalloc(sizeof *c->pages);
            if (c->pages == NULL)
                return ERR(ENOMEM);
            c->pages->count = 0;
            c->pages->msg.n = len;
        } else if (len != c->dg_len || st->o.addrlen != c->namelen ||
                   memcmp(c->name, st->o.addr, c->namelen) != 0) {
            return ERR(EIO);
        }
        struct dg_pages *p = c->pages;
        _Static_assert(FRAME_SIZE == 2 * NS_STAGE, "two full replies to a frame");
        if (a.off % FRAME_SIZE == 0) {
            struct frame *fr = frame_alloc(FRAME_OWNER_STAGE);
            if (fr == FRAME_NONE)
                return ERR(ENOMEM);
            p->fr[p->count] = fr;
            p->msg.part[p->count++] = frame_virt(fr);
        }
        memcpy((uint8_t *)frame_virt(p->fr[a.off / FRAME_SIZE]) + a.off % FRAME_SIZE, st->bytes, n);
        a.off += n;
        if (a.off == len)
            return 0;
    }
}

/* Stage one datagram into the call state: 0, or EAGAIN with none
 * on a non-blocking call, or an error. Waits on IN, ERR or HUP. */
static uint64_t dg_recv(struct file *f, uint64_t room)
{
    uint64_t deadline = UINT64_MAX;
    struct sock *sk = f->priv;
    struct sock_call *c = sock_call();
    struct dg_stage *st = (struct dg_stage *)thread_self()->exec->pack;
    uint64_t nb = sk_nb(f);
    for (;;) {
        uint64_t w = sk_word(sk);
        if ((w % SOCK_SEQ_STEP & (POLLIN | POLLERR | POLLHUP)) == 0) {
            if (nb)
                return ERR(EAGAIN);
            uint64_t r = sk_wait(sk, w, SK_RCVTIMEO, &deadline);
            if (r != 0)
                return r;
            continue;
        }
        uint64_t id = (ns_v12(sk->n) && room > NS_STAGE)
                          ? __atomic_add_fetch(&dg_next, 1, __ATOMIC_RELAXED) : 0;
        uint64_t r = dg_take(sk, st, id, room);
        if (r == 0) {
            c->began = 1;
            c->record = 1;
            if (c->flags & MSG_TRUNC_)
                c->recv_len = c->dg_total;
            if (room == 0 && c->dg_total > 0)
                c->mflags |= MSG_TRUNC_;
            return 0;
        }
        dg_read_done();
        if (id && r != ERR(EAGAIN))
            dg_abort(sk, id);
        if (r != ERR(EAGAIN) || nb)
            return r;
        r = sk_wait(sk, w, SK_RCVTIMEO, &deadline);             /* the bit was stale */
        if (r != 0)
            return r;
    }
}

/* A datagram socket's read: the call's first chunk takes one whole
 * datagram (up to the call's room, still queued for MSG_PEEK)
 * and its source into the call's state; the chunks after hand it
 * out; 0 ends the call. */
static uint64_t dg_read_op(struct file *f, void *buf, uint64_t n)
{
    struct sock_call *c = sock_call();
    struct dg_stage *st = (struct dg_stage *)thread_self()->exec->pack;
    if (c->began == 0) {
        uint64_t room = c->ops != NULL ? c->recv_room : fuse_call_room();
        if (IS_ERR(room))
            room = n;
        uint64_t r = dg_recv(f, room);
        if (r != 0)
            return r;
    }
    uint64_t m = c->dg_len - c->dg_off;
    if (m > n)
        m = n;
    if (c->pages != NULL)
        record_msg_copy(buf, &c->pages->msg, c->dg_off, m);
    else
        memcpy(buf, st->bytes + c->dg_off, m);
    c->dg_off += m;
    if (c->dg_off < c->dg_total)
        c->mflags |= MSG_TRUNC_;
    else
        c->mflags &= ~MSG_TRUNC_;
    return m;
}

/* Leave room for the transfer header only on a multipart send. */
static uint64_t dg_submit(struct sock *sk, const struct record_msg *m, uint8_t *arg,
                          const struct netsock_sendto_in *dest)
{
    bool parts = m->n > NS_INLINE;
    struct netsock_dg_in a = { .size = (uint32_t)m->n };
    if (parts)
        a.id = __atomic_add_fetch(&dg_next, 1, __ATOMIC_RELAXED);
    uint64_t prefix = parts ? sizeof a : 0;
    uint64_t hdr = prefix + sizeof *dest;
    memcpy(arg + prefix, dest, sizeof *dest);
    for (;;) {
        uint64_t n = m->n - a.off;
        if (n > FUSE_ARG_MAX - hdr)
            n = FUSE_ARG_MAX - hdr;
        bool last = a.off + n == m->n;
        if (parts)
            memcpy(arg, &a, sizeof a);
        record_msg_copy(arg + hdr, m, a.off, n);
        struct netsock_send_out o;
        uint64_t got = 0;
        uint64_t r = sk_request(sk, parts ? NETSOCK_DG_SEND : NETSOCK_SENDTO,
                                arg, hdr + n, &o, last ? sizeof o : 0, &got);
        if (!r && last && (got != sizeof o || o.count != m->n || o.zero != 0))
            r = ERR(EIO);
        if (r || last) {
            if (parts && r)
                dg_abort(sk, a.id);
            return r;
        }
        a.off += n;
    }
}

static uint64_t dg_write_msg(struct file *f, const struct record_msg *m)
{
    struct sock *sk = f->priv;
    struct sock_call *c = sock_call();
    uint64_t nb = sk_nb(f);
    if (m->n > NETSOCK_DGRAM_MAX || (m->n > NS_INLINE && !ns_v12(sk->n)))
        return ERR(EMSGSIZE);
    uint8_t *a = kmalloc(FUSE_ARG_MAX);
    if (a == NULL)
        return ERR(ENOMEM);
    struct netsock_sendto_in dest = { 0 };
    uint64_t err = 0;
    if (c->namelen != 0) {
        uint16_t family;
        memcpy(&family, c->name, sizeof family);
        if (c->namelen < SOCKADDR_IN_LEN)
            err = ERR(EINVAL);
        else if (family != AF_INET_ && family != AF_UNSPEC_)
            err = ERR(EAFNOSUPPORT);
        dest.addrlen = SOCKADDR_IN_LEN;
        memcpy(dest.addr, c->name, SOCKADDR_IN_LEN);
        family = AF_INET_;              /* AF_UNSPEC is AF_INET to UDP, as the reference kernel's */
        memcpy(dest.addr, &family, sizeof family);
    }
    uint64_t deadline = UINT64_MAX;
    while (err == 0) {
        uint64_t w = sk_word(sk);
        if ((w % SOCK_SEQ_STEP & (POLLOUT | POLLERR | POLLHUP)) == 0) {
            if (nb) {
                err = ERR(EAGAIN);
                break;
            }
            err = sk_wait(sk, w, SK_SNDTIMEO, &deadline);
            continue;
        }
        err = dg_submit(sk, m, a, &dest);
        if (err != ERR(EAGAIN) || nb)
            break;
        err = sk_wait(sk, w, SK_SNDTIMEO, &deadline);
    }
    kfree(a);
    if (err != 0) {
        if (err == ERR(EPIPE) && (c->flags & MSG_NOSIGNAL_) == 0)
            pipe_sigpipe();
        return err;
    }
    c->wrote = 1;
    return m->n;
}

/* A record file's write: one call's bytes (up to PIPE_BUF in one
 * piece, a writev's gathered message) are one datagram. */
static uint64_t dg_write_op(struct file *f, const void *buf, uint64_t n)
{
    struct record_msg m = { .n = n, .part = { buf } };
    return dg_write_msg(f, &m);
}

/* --- Readiness ------------------------------------------------------- */

/* The word's mask plus any retained stream bytes. A stream socket
 * with no connect yet: writable and hung up, as Linux's; a datagram
 * socket's word is live from SOCKET. */
static uint64_t sk_poll_op(struct file *f)
{
    struct sock *sk = f->priv;
    uint64_t w = sk_word(sk);
    if (w != SOCK_DEAD && !sk_gated(sk) &&
        !(__atomic_load_n(&sk->state, __ATOMIC_ACQUIRE) & SK_LISTEN))
        return POLLOUT | POLLHUP;
    uint64_t mask = w % SOCK_SEQ_STEP & NETSOCK_EV_ALL;
    if (__atomic_load_n(&sk->unread, __ATOMIC_ACQUIRE))
        mask |= POLLIN;
    return mask;
}

/* Both sources count up before notifying poll. Only the emitted
 * socket table changes the slot's wait word. */
static uint64_t sk_gen_op(struct file *f)
{
    struct sock *sk = f->priv;
    return __atomic_load_n(sock_wseq(sk->n, sk_slot(sk)), __ATOMIC_ACQUIRE) +
           __atomic_load_n(&sk->read_gen, __ATOMIC_ACQUIRE);
}

static uint64_t sk_lseek_op(struct file *f, uint64_t off, uint64_t whence)
{
    (void)f; (void)off; (void)whence;
    return ERR(ESPIPE);
}

/* CLOSE for id: no reply, nobody waits. Not sent on a connection
 * that has ended. It is lost only where its sender is dying while
 * every slot of the connection is taken (fuse_send's EINTR). */
static void ns_send_close(struct netsock *n, uint64_t id)
{
    struct fuse_req q = { .opcode = NETSOCK_CLOSE, .nodeid = id, .arg = &q, .arglen = 0 };
    (void)fuse_request_noreply(n->conn, &q);
}

/* The last reference to the socket's file: no call is in it. */
static void sk_release_op(struct file *f)
{
    struct sock *sk = f->priv;
    if (sk->stage)
        frame_free(sk->stage);
    ns_send_close(sk->n, sk->id);
    sock_free(sk->n, sk->id);
    ns_put(sk->n);
    kfree(sk);
}

/* What the family-neutral calls ask of this family (files/sock.h;
 * files/sockcall.c has the arms). shutdown: the daemon's answer.
 * SO_ERROR clears the daemon's pending error. Each option takes
 * at most one request and does not wait on the network. */
static uint64_t sk_shutdown_op(struct file *f, uint64_t how)
{
    struct netsock_shutdown_in a = { .how = (uint32_t)how };
    return sk_request(f->priv, NETSOCK_SHUTDOWN, &a, sizeof a, NULL, 0, NULL);
}

/* SO_ERROR of sk: 0 with *e the pending errno (0 for none), or the
 * request's error; a reply of another length or value is EIO. */
static uint64_t sk_so_error(struct sock *sk, int32_t *e)
{
    struct netsock_getsockopt_in g = { .level = SOL_SOCKET, .name = SO_ERROR, .len = 4 };
    uint64_t got = 0;
    uint64_t r = sk_request(sk, NETSOCK_GETSOCKOPT, &g, sizeof g, e, sizeof *e, &got);
    if (r != 0)
        return r;
    if (got != sizeof *e || *e < 0 || *e > 4095)
        return ERR(EIO);
    return 0;
}

/* Exact wire sizes. Never forward an unknown option or let a
 * short daemon reply become a partially initialized value. */
static uint32_t sk_opt_size(struct sock *sk, uint64_t level, uint64_t opt)
{
    if (level == SOL_SOCKET && (opt == SO_REUSEADDR || opt == SO_BROADCAST))
        return ns_v11(sk->n) ? 4 : 0;
    if (!ns_v13(sk->n))
        return 0;
    if (level == IPPROTO_TCP && sk->type == SOCK_STREAM_)
        return opt == TCP_NODELAY || opt == TCP_KEEPIDLE ||
               opt == TCP_KEEPINTVL || opt == TCP_KEEPCNT ? 4 : 0;
    if (level == SOL_SOCKET) {
        switch (opt) {
        case SO_SNDBUF:
        case SO_RCVBUF:
        case SO_KEEPALIVE:
        case SO_REUSEPORT:
            return 4;
        case SO_LINGER:
            return 8;
        case SO_RCVTIMEO:
        case SO_SNDTIMEO:
            return 16;
        }
    }
    return 0;
}

static uint64_t sk_getsockopt_op(struct file *f, uint64_t level, uint64_t opt, uint8_t *val, uint64_t *len)
{
    struct sock *sk = f->priv;
    if (sk->type == SOCK_DGRAM_ && level == IPPROTO_IP && opt == IP_RECVERR) {
        uint32_t v = __atomic_load_n(&sk->recverr, __ATOMIC_RELAXED);
        memcpy(val, &v, sizeof v);
        *len = sizeof v;
        return 0;
    }
    if (level == SOL_SOCKET && (opt == SO_TYPE || opt == SO_ERROR)) {
        int32_t v = (int32_t)sk->type;
        uint64_t r = opt == SO_ERROR ? sk_so_error(sk, &v) : 0;
        memcpy(val, &v, sizeof v);
        *len = sizeof v;
        return r;
    }
    uint32_t size = sk_opt_size(sk, level, opt);
    if (!size)
        return ERR(ENOPROTOOPT);
    struct netsock_getsockopt_in g = { .level = level, .name = opt, .len = size };
    uint64_t got;
    uint64_t r = sk_request(sk, NETSOCK_GETSOCKOPT, &g, sizeof g, val, size, &got);
    if (r != 0)
        return r;
    if (got != size)
        return ERR(EIO);
    if ((level == SOL_SOCKET && (opt == SO_REUSEADDR || opt == SO_BROADCAST ||
                                 opt == SO_KEEPALIVE || opt == SO_REUSEPORT || opt == SO_LINGER)) ||
        (level == IPPROTO_TCP && opt == TCP_NODELAY)) {
        uint32_t v;
        memcpy(&v, val, sizeof v);
        if (v > 1)
            return ERR(EIO);
    }
    *len = got;
    return 0;
}

static uint64_t sk_setsockopt_op(struct file *f, uint64_t level, uint64_t opt, const uint8_t *val, uint64_t len)
{
    struct sock *sk = f->priv;
    /* glibc requires this before connecting a DNS socket. */
    if (sk->type == SOCK_DGRAM_ && level == IPPROTO_IP && opt == IP_RECVERR) {
        uint32_t v;
        if (len < sizeof v)
            return ERR(EINVAL);
        memcpy(&v, val, sizeof v);
        __atomic_store_n(&sk->recverr, v != 0, __ATOMIC_RELAXED);
        return 0;
    }
    struct netsock_setsockopt_in a = { .level = level, .name = opt };
    if (level == SOL_SOCKET && opt == SO_BINDTODEVICE && ns_v11(sk->n)) {
        a.len = len < NETSOCK_OPT_MAX ? len : NETSOCK_OPT_MAX;
    } else {
        a.len = sk_opt_size(sk, level, opt);
        if (!a.len)
            return ERR(ENOPROTOOPT);
        if (len < a.len)
            return ERR(EINVAL);
    }
    memcpy(a.val, val, a.len);
    uint64_t r = sk_request(sk, NETSOCK_SETSOCKOPT, &a, sizeof a, NULL, 0, NULL);
    if (!r && level == SOL_SOCKET && (opt == SO_RCVTIMEO || opt == SO_SNDTIMEO))
        (void)__atomic_fetch_or(&sk->state, opt == SO_RCVTIMEO ? SK_RCVTIMEO : SK_SNDTIMEO, __ATOMIC_RELEASE);
    return r;
}

/* Before a send's bytes: MSG_OOB is not served; a stream ignores an
 * address, as the reference kernel's TCP does. */
static uint64_t sk_send_check_op(struct file *f, uint64_t flags, bool has_name)
{
    (void)f;
    (void)has_name;
    return (flags & MSG_OOB_) != 0 ? ERR(EOPNOTSUPP) : 0;
}

/* One receive spans all iovecs, including on a stream peek. With
 * no room rw.c skips the file, so take a UDP datagram here. */
static uint64_t sk_recv_check_op(struct file *f, uint64_t flags)
{
    struct sock *sk = f->priv;
    if (flags & MSG_OOB_)
        return ERR(EOPNOTSUPP);
    if (sk->type == SOCK_STREAM_ && (flags & MSG_PEEK_) && !ns_v13(sk->n))
        return ERR(EOPNOTSUPP);
    struct sock_call *c = sock_call();
    c->recv_room = c->recvmsg ? fuse_iov_room(sock_iov(), sock_iovlen()) : user_frame(thread_self())->rdx;
    if (c->recvmsg && IS_ERR(c->recv_room))
        return c->recv_room;
    return sk->type == SOCK_DGRAM_ && c->recv_room == 0 ? dg_recv(f, 0) : 0;
}

/* A send of no bytes: a datagram socket's empty datagram. */
static uint64_t sk_send_empty_op(struct file *f)
{
    struct sock *sk = f->priv;
    if (sk->type != SOCK_DGRAM_)
        return 0;
    uint64_t r = dg_write_op(f, NULL, 0);
    return IS_ERR(r) ? r : 0;
}

/* bind (1.1): a struct sockaddr_in of AF_INET (AF_UNSPEC with
 * INADDR_ANY taken as AF_INET, as the reference kernel's), the rest
 * the daemon's answer. */
static uint64_t sk_bind_op(struct file *f, const uint8_t *addr, uint64_t len)
{
    struct sock *sk = f->priv;
    struct netsock_bind_in a = { .addrlen = SOCKADDR_IN_LEN, .flags = 0 };
    uint16_t family;
    uint32_t in;
    if (!ns_v11(sk->n))
        return ERR(EOPNOTSUPP);
    if (len < SOCKADDR_IN_LEN)
        return ERR(EINVAL);
    memcpy(a.addr, addr, SOCKADDR_IN_LEN);
    memcpy(&family, a.addr, sizeof family);
    memcpy(&in, a.addr + 4, sizeof in);
    if (family != AF_INET_ && (family != AF_UNSPEC_ || in != INADDR_ANY_))
        return ERR(EAFNOSUPPORT);
    family = AF_INET_;
    memcpy(a.addr, &family, sizeof family);
    return sk_request(sk, NETSOCK_BIND, &a, sizeof a, NULL, 0, NULL);
}

/* getsockname and getpeername (1.1): the daemon's answer, checked. */
static uint64_t sk_getname_op(struct file *f, uint64_t peer, uint8_t *name, uint64_t *len)
{
    struct sock *sk = f->priv;
    struct netsock_name_out o;
    uint64_t got = 0;
    uint16_t family;
    if (!ns_v11(sk->n))
        return ERR(EOPNOTSUPP);
    uint64_t r = sk_request(sk, peer ? NETSOCK_GETPEERNAME : NETSOCK_GETSOCKNAME, NULL, 0, &o, sizeof o, &got);
    if (r != 0)
        return r;
    memcpy(&family, o.addr, sizeof family);
    if (got != sizeof o || o.addrlen != SOCKADDR_IN_LEN || family != AF_INET_ || o.zero != 0)
        return ERR(EIO);
    memcpy(name, o.addr, SOCKADDR_IN_LEN);
    *len = SOCKADDR_IN_LEN;
    return 0;
}

static uint64_t sk_listen_op(struct file *f, uint64_t backlog)
{
    struct sock *sk = f->priv;
    if (sk->type != SOCK_STREAM_ || !ns_v12(sk->n))
        return ERR(EOPNOTSUPP);
    struct netsock_listen_in a = { .backlog = backlog > 4096 ? 4096 : (uint32_t)backlog };
    uint64_t r = sk_request(sk, NETSOCK_LISTEN, &a, sizeof a, NULL, 0, NULL);
    if (r == 0)
        (void)__atomic_fetch_or(&sk->state, SK_LISTEN, __ATOMIC_ACQ_REL);
    return r;
}

static const struct file_ops sock_ops;

/* The listener pins its own table even across daemon replacement.
 * Reserve a slot only for the immediate request, never while asleep.
 * Only a successful reply transfers ownership of the endpoint. */
static uint64_t sk_take(struct sock *sk, uint64_t nonblock, struct file **out, uint8_t *name, uint64_t *len)
{
    struct netsock *n = sk->n;
    struct netsock_accept_in a = { .sock = sock_alloc(n) };
    if (!a.sock)
        return ERR(ENFILE);
    struct netsock_accept_out o;
    uint64_t got = 0;
    uint64_t r = sk_request(sk, NETSOCK_ACCEPT, &a, sizeof a, &o, sizeof o, &got);
    if (r != 0) {
        sock_free(n, a.sock);
        return r;
    }
    r = ERR(EIO);
    if (got != sizeof o || o.addrlen != SOCKADDR_IN_LEN || o.addr[0] != AF_INET_ || o.addr[1] ||
        (o.mask & ~NETSOCK_EV_ALL))
        goto discard;
    r = ERR(ENOMEM);
    struct sock *child = kmalloc(sizeof *child);
    if (!child)
        goto discard;
    uint64_t timeouts = __atomic_load_n(&sk->state, __ATOMIC_ACQUIRE) & (SK_RCVTIMEO | SK_SNDTIMEO);
    *child = (struct sock){ .n = n, .id = a.sock, .state = SK_CONNECT | timeouts, .type = SOCK_STREAM_ };
    *out = file_new(&sock_ops, O_RDWR | nonblock | FILE_READ | FILE_WRITE | FILE_STREAM, child);
    if (!*out) {
        kfree(child);
        goto discard;
    }
    (void)__atomic_fetch_add(&n->refs, 1, __ATOMIC_ACQ_REL);
    /* A newer READY can have overtaken the reply. */
    (void)sock_notify(n, a.sock, 1, o.mask);
    memcpy(name, o.addr, sizeof o.addr);
    *len = sizeof o.addr;
    return 0;
discard:
    ns_send_close(n, a.sock);
    sock_free(n, a.sock);
    return r;
}

static uint64_t sk_accept_op(struct file *f, uint64_t nonblock, struct file **out, uint8_t *name, uint64_t *len)
{
    struct sock *sk = f->priv;
    if (sk->type != SOCK_STREAM_ || !ns_v12(sk->n))
        return ERR(EOPNOTSUPP);
    if (!(__atomic_load_n(&sk->state, __ATOMIC_ACQUIRE) & SK_LISTEN))
        return ERR(EINVAL);
    uint64_t deadline = UINT64_MAX;
    for (;;) {
        uint64_t w = sk_word(sk);
        if (w % SOCK_SEQ_STEP & (POLLIN | POLLERR | POLLHUP)) {
            uint64_t r = sk_take(sk, nonblock, out, name, len);
            if (r != ERR(EAGAIN))
                return r;
        }
        if (f->flags & O_NONBLOCK)
            return ERR(EAGAIN);
        uint64_t r = sk_wait(sk, w, SK_RCVTIMEO, &deadline);
        if (r != 0)
            return r == ERR(ERESTARTSYS) ? ERR(EINTR) : r;
    }
}

/* A blocked reader can own the TCP stage while waiting for input.
 * Sample its published count without waiting for that reservation. */
static uint64_t sk_ioctl_op(struct file *f, uint64_t req, uint64_t arg, void *buf)
{
    (void)arg;
    struct sock *sk = f->priv;
    if (req != FIONREAD || __atomic_load_n(&sk->n->minor, __ATOMIC_RELAXED) < NETSOCK_FIONREAD_MINOR)
        return ERR(ENOTTY);
    uint32_t n;
    uint64_t got;
    uint64_t r = sk_request(sk, NETSOCK_FIONREAD, NULL, 0, &n, sizeof n, &got);
    if (r)
        return r;
    if (got != sizeof n)
        return ERR(EIO);
    uint64_t retained = __atomic_load_n(&sk->unread, __ATOMIC_ACQUIRE);
    if (n > (sk->type == SOCK_DGRAM_ ? NETSOCK_DGRAM_MAX : INT32_MAX - retained))
        return ERR(EIO);
    n += retained;
    memcpy(buf, &n, sizeof n);
    return 0;
}

static const struct sock_ops inet_sock_ops = {
    .shutdown = sk_shutdown_op, .getsockopt = sk_getsockopt_op, .setsockopt = sk_setsockopt_op,
    .send_check = sk_send_check_op, .recv_check = sk_recv_check_op, .send_empty = sk_send_empty_op,
    .bind = sk_bind_op, .getname = sk_getname_op, .listen = sk_listen_op, .accept = sk_accept_op,
};

static const struct file_ops sock_ops = {
    .read = sk_read_op, .commit = sk_commit_op, .staged_read = true,
    .write = sk_write_op, .lseek = sk_lseek_op, .poll = sk_poll_op,
    .release = sk_release_op, .gen = sk_gen_op, .ioctl = sk_ioctl_op, .sock = &inet_sock_ops,
};

/* A datagram socket: a record file, each call's bytes one datagram. */
static const struct file_ops dgram_ops = {
    .read = dg_read_op, .write = dg_write_op, .lseek = sk_lseek_op, .poll = sk_poll_op,
    .release = sk_release_op, .gen = sk_gen_op, .ioctl = sk_ioctl_op, .sock = &inet_sock_ops,
    .gather_write = true, .write_msg = dg_write_msg,
    .msg_max = NETSOCK_DGRAM_MAX, .msg_toolong = ERR(EMSGSIZE),
};

bool sock_file_is(struct file *f)
{
    return f->ops == &sock_ops || f->ops == &dgram_ops;
}

/* --- socket(2) ----------------------------------------------------------- */

#define AF_INET       2
#define SOCK_STREAM   1
#define SOCK_DGRAM    2
#define SOCK_TYPE_MASK 0xf
#define IPPROTO_UDP   17
_Static_assert(O_NONBLOCK == 04000 && O_CLOEXEC == 02000000, "SOCK_NONBLOCK and SOCK_CLOEXEC are open's");

/* A family's maker: a new open file (one reference, the caller's) for
 * (type, protocol), `nonblock` its O_NONBLOCK; or the error. */
typedef uint64_t sock_maker(uint64_t type, uint64_t protocol, uint64_t nonblock, struct file **out);

/* AF_INET: the daemon's. Stream sockets of protocol 0 or TCP, and
 * from 1.1 datagram sockets of protocol 0 or UDP; with no daemon, or
 * one that has not answered INIT, or from the daemon itself, the
 * family is not there. */
static uint64_t inet_make(uint64_t type, uint64_t protocol, uint64_t nonblock, struct file **out)
{
    if (type != SOCK_STREAM && type != SOCK_DGRAM)
        return ERR(ESOCKTNOSUPPORT);
    if (protocol != 0 && protocol != (type == SOCK_STREAM ? IPPROTO_TCP : IPPROTO_UDP))
        return ERR(EPROTONOSUPPORT);
    struct netsock *n = ns_get();
    if (n == NULL)
        return ERR(EAFNOSUPPORT);
    if (__atomic_load_n(&n->ready, __ATOMIC_ACQUIRE) != 1 || n->owner == my_pid()) {
        ns_put(n);
        return ERR(EAFNOSUPPORT);
    }
    if (type == SOCK_DGRAM && !ns_v11(n)) {
        ns_put(n);
        return ERR(ESOCKTNOSUPPORT);    /* a 1.0 daemon's streams only */
    }
    struct sock *sk = kmalloc(sizeof *sk);
    if (sk == NULL) {
        ns_put(n);
        return ERR(ENOMEM);
    }
    *sk = (struct sock){ .n = n, .type = type, .id = sock_alloc(n) };
    if (sk->id == 0) {
        kfree(sk);
        ns_put(n);
        return ERR(ENFILE);
    }
    struct netsock_socket_in a = { .family = AF_INET, .type = (uint32_t)type, .protocol = (uint32_t)protocol };
    uint64_t r = sk_request(sk, NETSOCK_SOCKET, &a, sizeof a, NULL, 0, NULL);
    struct file *f = NULL;
    if (r == 0) {
        if (type == SOCK_STREAM)
            f = file_new(&sock_ops, O_RDWR | nonblock | FILE_READ | FILE_WRITE | FILE_STREAM, sk);
        else
            f = file_new(&dgram_ops, O_RDWR | nonblock | FILE_READ | FILE_WRITE | FILE_STREAM | FILE_RECORD, sk);
        if (f == NULL)
            r = ERR(ENOMEM);
    }
    if (r != 0) {
        /* The daemon may hold the id (its answer unseen, or seen and
         * no file made): CLOSE, which it drops for an id it has not. */
        ns_send_close(n, sk->id);
        sock_free(n, sk->id);
        kfree(sk);
        ns_put(n);
        return r == ERR(ENOTCONN) || r == ERR(ECONNRESET) ? ERR(EAFNOSUPPORT) : r;
    }
    *out = f;
    return 0;
}

/* The families, by number: one line a family. */
#define AF_MAX_KERNEL 46
#define AF_UNIX 1
static sock_maker *const sock_families[AF_MAX_KERNEL] = {
    [AF_UNIX] = unix_make,              /* local sockets: files/unix_glue.c (n2f.2) */
    [AF_INET] = inet_make,
};

uint64_t sys_socket(uint64_t domain, uint64_t type, uint64_t protocol)
{
    domain = (uint32_t)domain;
    type = (uint32_t)type;
    protocol = (uint32_t)protocol;
    if ((type & ~(uint64_t)(SOCK_TYPE_MASK | O_NONBLOCK | O_CLOEXEC)) != 0)
        return ERR(EINVAL);
    if (domain >= AF_MAX_KERNEL || sock_families[domain] == NULL)
        return ERR(EAFNOSUPPORT);
    struct fdtable *t = fd_table();
    if (t == NULL)
        return ERR(EPERM);
    struct file *f = NULL;
    uint64_t r = sock_families[domain](type & SOCK_TYPE_MASK, protocol, type & O_NONBLOCK, &f);
    if (r != 0)
        return r;
    r = fd_install(t, f, (type & O_CLOEXEC) != 0, 0);
    if (IS_ERR(r))
        file_put(f);                    /* the last reference: the release sends CLOSE */
    return r;
}

/* --- connect(2) ---------------------------------------------------------- */

/* connect on a datagram socket (1.1): the peer set, or forgotten by
 * AF_UNSPEC (any length that holds the family, as the reference
 * kernel's inet_dgram_connect); answered at once. */
static uint64_t dg_connect(struct sock *sk, struct netsock_connect_in *a, uint64_t addrlen)
{
    uint16_t family;
    memcpy(&family, a->addr, sizeof family);
    if ((int32_t)addrlen < (int32_t)sizeof family)
        return ERR(EINVAL);
    if (family == AF_UNSPEC_)
        memset(a->addr, 0, sizeof a->addr);
    else if ((int32_t)addrlen < (int32_t)SOCKADDR_IN_LEN)
        return ERR(EINVAL);
    else if (family != AF_INET)
        return ERR(EAFNOSUPPORT);
    return sk_request(sk, NETSOCK_CONNECT, a, sizeof *a, NULL, 0, NULL);
}

static uint64_t inet_connect(struct file *f, bool has, uint64_t addrlen)
{
    uint64_t deadline = UINT64_MAX;
    struct sock *sk = f->priv;
    struct netsock_connect_in a = { .addrlen = SOCKADDR_IN_LEN, .flags = 0 };
    uint16_t family;
    if (!has)
        return ERR(EFAULT);
    memcpy(a.addr, thread_self()->exec->scratch, SOCKADDR_IN_LEN);
    if (sk->type == SOCK_DGRAM)
        return dg_connect(sk, &a, addrlen);
    if ((int32_t)addrlen < (int32_t)SOCKADDR_IN_LEN)
        return ERR(EINVAL);
    memcpy(&family, a.addr, sizeof family);
    if (family != AF_INET)
        return ERR(EAFNOSUPPORT);
    uint64_t w0 = sk_word(sk);
    (void)__atomic_fetch_or(&sk->state, SK_CONNECT, __ATOMIC_ACQ_REL);
    uint64_t r = sk_request(sk, NETSOCK_CONNECT, &a, sizeof a, NULL, 0, NULL);
    if (r != ERR(EINPROGRESS) || (f->flags & O_NONBLOCK) != 0)
        return r;
    /* Blocking: the outcome is the first word after the request's that
     * shows OUT, ERR or HUP; then SO_ERROR says which. */
    for (;;) {
        uint64_t w = sk_word(sk);
        if (w != w0 && (w % SOCK_SEQ_STEP & (POLLOUT | POLLERR | POLLHUP)) != 0)
            break;
        r = sk_wait(sk, w, SK_SNDTIMEO, &deadline);
        if (r == ERR(EAGAIN))           /* the send timeout's end: the connect goes on, as Linux's
                                           (inet_stream_connect answers what it set before the wait) */
            return ERR(EINPROGRESS);
        if (r != 0)
            return r == ERR(ERESTARTSYS) ? ERR(EINTR) : r;
    }
    int32_t e = 0;
    r = sk_so_error(sk, &e);
    if (r != 0)
        return r;
    return e == 0 ? 0 : ERR((uint64_t)e);
}

/* connect with an address of SOCKADDR_IN_LEN bytes, in the scratch
 * area when `has` (the dispatcher's first connect arm): the daemon's
 * sockets here; another family's by its own operation (n2f.2). */
uint64_t sys_connect(uint32_t fd, bool has, uint64_t addrlen)
{
    struct fdtable *t = fd_table();
    struct file *f = t != NULL ? fd_lookup(t, fd) : NULL;
    if (f == NULL)
        return ERR(EBADF);
    const struct sock_ops *ops = sock_ops_of(f);
    uint64_t r;
    if (sock_file_is(f)) {
        r = inet_connect(f, has, addrlen);
    } else if (ops == NULL) {
        r = ERR(ENOTSOCK);
    } else if (!has) {
        r = ERR(EFAULT);
    } else if (ops->connect == NULL) {
        r = ERR(EOPNOTSUPP);
    } else {
        uint8_t a[SOCKADDR_IN_LEN];
        memcpy(a, thread_self()->exec->scratch, sizeof a);
        r = ops->connect(f, a, sizeof a);
    }
    file_put(f);
    return r;
}

/* connect with an address of any other length, its n bytes
 * (0..SOCK_NAME_MAX) in the scratch area (the dispatcher's second
 * connect arm, n2f.2, which looked the descriptor up first). The
 * daemon's sockets read SOCKADDR_IN_LEN bytes of the area whatever n
 * is, and refuse a shorter address by its length before they trust
 * any byte past it. */
uint64_t sys_connect_name(uint32_t fd, uint64_t n)
{
    if (n > SOCK_NAME_MAX)
        panic("sys_connect_name: an address of %lu bytes", n);
    struct fdtable *t = fd_table();
    struct file *f = t != NULL ? fd_lookup(t, fd) : NULL;
    if (f == NULL)
        return ERR(EBADF);
    const struct sock_ops *ops = sock_ops_of(f);
    uint64_t r;
    if (sock_file_is(f)) {
        r = inet_connect(f, true, n);
    } else if (ops == NULL) {
        r = ERR(ENOTSOCK);
    } else if (ops->connect == NULL) {
        r = ERR(EOPNOTSUPP);
    } else {
        uint8_t a[SOCK_NAME_MAX];
        memset(a, 0, sizeof a);
        memcpy(a, thread_self()->exec->scratch, n);
        r = ops->connect(f, a, n);
    }
    file_put(f);
    return r;
}
