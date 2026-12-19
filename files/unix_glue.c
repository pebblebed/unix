/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Local sockets, AF_UNIX: the trusted half (files/INVARIANTS.md,
 * "file_ops", local socket; arch/x86_64/INVARIANTS.md,
 * "files/unix_glue.c"; PLAN.md, n2f; doc/sock-survey.md). A pair made
 * by socketpair(2): two sockets, each an open file, of one type.
 *
 * What carries the bytes is files/pipe.c, the pipe's emitted program,
 * unchanged. A direction of a stream pair is a pipe of its bytes and
 * a pipe of control records; a direction of a datagram or seqpacket
 * pair is a pipe of records. A record is eight bytes, the address of
 * a message (struct unix_msg) its sender made: a write of eight is
 * whole (PIPE_BUF) and every read asks for eight, so the ring holds
 * whole records, each read once and in order (files/pipe2_bytes.lean),
 * and the message is its reader's to free. A message's passed files
 * (SCM_RIGHTS) are in cells of files/flight.c, emitted, whose theorem
 * counts them among a file's holders.
 *
 * The ends. A socket holds end files of pipe_create's making, never
 * a pipe by itself, so that an end is released (files/pipe.c's
 * pipe_end_release, by the end file's last file_put) only after every
 * operation inside it has left:
 *   rx, crx    the read ends of the pipes toward this socket. Taken
 *              away only by the socket's release, when no operation
 *              is inside (the socket's file has no reference left).
 *   tx, ctx    the write ends of the pipes away from it. Taken away
 *              by shutdown(SHUT_WR) of a stream or seqpacket socket,
 *              or by the release; read and taken under the socket
 *              file's position lock (the file is a stream file, whose
 *              position lock the core never takes), an operation
 *              taking its own reference under that lock.
 *   keep_rd,   a second reference to the peer's read ends of tx's and
 *   keep_crd   ctx's pipes, so that those pipes always have a reader
 *              while this socket can write: pipe_write's "no reader"
 *              (EPIPE, SIGPIPE) is never reached, and EPIPE, SIGPIPE,
 *              MSG_NOSIGNAL, ECONNREFUSED and ENOTCONN are this
 *              file's, from the shutdown bits.
 *   keep_wr    a datagram socket's second reference to the peer's
 *              write end of rx's pipe: a datagram socket never reads
 *              end of file.
 * A stream or seqpacket socket's reader is woken at the peer's close
 * or shutdown by the pipe itself (its last write end released: end of
 * file, files/pipe2_wakeup.lean).
 *
 * A call's state (struct sock_call, files/sock.h) and a record read's
 * stage are in the calling thread's exec buffer's pack: the state is
 * files/sockcall.c's to make this call's (sock_call), and the stage
 * is read only while the state says this call's read took a record.
 * Nothing of the pack is trusted before that.
 *
 * Stream and seqpacket names. A new socket is one half of a
 * pair whose other half does not exist yet. Its states, bits of
 * `state` that are only ever set: US_NAMED (it has a name, `addr`),
 * US_BOUND (it owns the name record `rec` of files/unixname.c, the
 * emitted pool of names and listeners' queues), US_LISTEN, US_CONN
 * (its ends are made: every operation that touches an end looks at
 * this bit first, and the bit is set after the ends are). bind
 * claims a record and publishes it under the name; listen sets the
 * record's backlog; connect makes the pair's pipes, as socketpair
 * does, and hands the other half, the embryo, to the listener's
 * queue (unix_name_connect: the name found and the embryo queued in
 * one section of the name lock), after which the client is connected
 * and may write; accept takes the oldest embryo and makes its file.
 * A queue's cell owns the embryo it holds, which is a counted half of
 * the pair (struct unix_pair's refs): it is handed to accept's file,
 * or released by the listener's close (unix_name_unbind, then
 * unix_name_drain until empty, then unix_name_free), which resets its
 * client. US_BUSY is held by the one bind, listen or connect that is
 * changing the socket's state; a second at the same moment is
 * refused. The discipline files/unixname.lean's test stands for is
 * kept here: a record is bound, listened on, unbound, drained and
 * freed by the socket that claimed it (the token is the socket's
 * address), and the close runs at the file's release, with no other
 * call on the socket in flight.
 *
 * A standalone datagram socket starts with one receive pipe.
 * It holds both ends and a connected peer's numeric identity.
 * The name lock protects publication, peer selection and taking
 * references to those ends. All VFS operations, file puts and
 * pipe calls take place outside it. A bound socket keeps the
 * public vnode returned by mksock until after unpublication.
 * The pathname bytes are for reporting the original address.
 *
 * Locks: the socket file's position lock around two words, the
 * pipes' own inside pipe.c and the name lock for the table.
 * Sleep on pipe or listener channels with none of these held. */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "files/vfs.h"
#include "files/fd.h"
#include "files/unix.h"
#include "files/sock.h"
#include "files/pipe.h"
#include "files/pipe_prims.h"
#include "files/fdcall_prims.h"
#include "files/fdtab_prims.h"
#include "files/pipe2call_prims.h"
#include "files/unixname_prims.h"
#include "scheduler/sleepq.h"
#include "scheduler/pollwait.h"
#include "threads/thread.h"
#include "threads/thread_prims.h"
#include "proc/proc.h"
#include "syscall/syscall.h"
#include "devices/tty/tty.h"
#include "syscall/dispatch_prims.h"
#include "syscall/ucopy_prims.h"
#include "memory_management/slab_alloc/slab.h"
#include "lib/string.h"
#include "lib/panic.h"

#define SHUT_RCV  1u                    /* the socket reads no more */
#define SHUT_SEND 2u                    /* the socket writes no more */

/* A message in flight. `cell` is nfiles words of files/flight.c. For
 * a stream it is a control record: no data, `pos` the offset in the
 * direction's stream of the first byte sent with it and `len` how
 * many bytes that send wrote. */
struct unix_msg {
    uint64_t refs;                      /* who may still touch it: its queue's reader, and a stream's
                                           sender until its bytes are written; RMW; freed at zero */
    uint64_t state;                     /* a stream's control record: MSG_PENDING, then MSG_TAKEN by the
                                           receive that delivers it or MSG_DEAD by the sender whose
                                           bytes did not go; one compare-and-swap decides */
    uint64_t len;
    uint64_t pos;
    uint64_t nfiles;
    uint64_t fromlen;
    uint8_t from[SOCK_NAME_MAX];
    uint8_t *data;                      /* len bytes, kmalloc; NULL with none */
    struct file **cell;                 /* nfiles cells, kmalloc; NULL with none */
};

#define MSG_PENDING 0
#define MSG_TAKEN   1
#define MSG_DEAD    2

struct unix_pair;
struct unix_sock {
    struct unix_pair *pair;
    struct unix_sock *peer;
    struct file *self;                  /* the socket's open file: its position lock guards tx and ctx */
    struct file *rx, *crx;              /* read ends toward this socket; taken by the release only */
    struct file *tx, *ctx;              /* write ends away; under self's position lock */
    struct file *keep_rd, *keep_crd, *keep_wr;      /* above; put by the release */
    uint64_t shut;                      /* SHUT_RCV | SHUT_SEND; atomic or */
    uint64_t err;                       /* an error to report once (ECONNRESET); exchanged */
    uint64_t gen;                       /* counted up before poll_notify at each shutdown and close */
    uint64_t sent, rcvd;                /* a stream's bytes written and read by this socket; atomic adds */
    struct unix_msg *pend;              /* a stream's control record read and not yet due; exchanged */
    uint64_t closed;                    /* released; read by the peer */
    uint64_t passcred;                  /* SO_PASSCRED as set */
    uint64_t state;                     /* US_*; atomic or, and */
    uint64_t id;                        /* unique datagram endpoint, even after name reuse */
    uint64_t dest;                      /* connected datagram peer id, under unix_name_lock */
    struct unix_addr remote;            /* peer name snapshot, under unix_name_lock */
    uint64_t rec;                       /* its name record, written before US_BOUND is set */
    uint64_t peerids;
    uint64_t peerpid;                   /* SO_PEERCRED's pid, written before US_CONN is set */
    struct unix_addr addr;              /* its name, written before US_NAMED is set, never after */
};

#define US_NAMED  1u                    /* addr is the socket's name */
#define US_BOUND  2u                    /* rec is the socket's record (files/unixname.c) */
#define US_LISTEN 4u
#define US_CONN   8u                    /* the ends are made: connected */
#define US_BUSY   16u                   /* a bind, listen or connect is changing the state */

struct unix_pair {
    uint64_t type;                      /* SOCK_STREAM, SOCK_DGRAM or SOCK_SEQPACKET */
    uint64_t refs;                      /* sockets not yet released; RMW */
    uint64_t pid;                       /* the maker's */
    struct unix_sock s[2];
};

/* The socket calls' numbers (Linux's). */
#define AF_UNSPEC       0
#define AF_UNIX         1
#define UNIX_AUTOBIND_TRIES 64          /* names tried by one autobind before ENOSPC */
#define SOCK_STREAM     1
#define SOCK_DGRAM      2
#define SOCK_RAW        3
#define SOCK_SEQPACKET  5
#define SOCK_MAX        11
#define SOL_SOCKET      1
#define SO_TYPE         3
#define SO_ERROR        4
#define SO_SNDBUF       7
#define SO_RCVBUF       8
#define SO_PASSCRED     16
#define SO_PEERCRED     17
#define SO_ACCEPTCONN   30
#define SO_PROTOCOL     38
#define SO_DOMAIN       39
#define SCM_RIGHTS      1
#define SCM_CREDENTIALS 2
#define MSG_OOB         0x1
#define MSG_PEEK        0x2
#define MSG_CTRUNC      0x8
#define MSG_TRUNC       0x20
#define MSG_DONTWAIT    0x40
#define MSG_NOSIGNAL    0x4000
#define MSG_CMSG_CLOEXEC 0x40000000
#define UNIX_BUF_REPORTED 212992        /* SO_SNDBUF and SO_RCVBUF as the reference kernel answers them */

_Static_assert(2 + UNIX_PATH_MAX + 1 <= SOCK_NAME_MAX, "family, sun_path and trailing NUL");
_Static_assert(UNIX_QUEUE_MAX == PIPE_SIZE / 8, "a record pipe holds PIPE_SIZE / 8 records");
_Static_assert(8 <= PIPE_BUF && PIPE_SIZE % 8 == 0, "a record is written whole and the ring holds whole records");
_Static_assert(UNIX_MSG_MAX <= KMALLOC_MAX && SCM_MAX_FD * sizeof(struct file *) <= KMALLOC_MAX &&
               SOCK_CTL_MAX <= KMALLOC_MAX, "a message's bytes, its cells and a call's control each fit an allocation");

/* --- a call's state -------------------------------------------------- */

/* A record read's stage: the record's bytes for the call's chunks,
 * at the pack's start, valid while the call's state says a record
 * was taken (sock_call()->record). */
struct unix_stage {
    uint64_t len, off;
    uint8_t data[UNIX_MSG_MAX];
};
_Static_assert(sizeof(struct unix_stage) <= SOCK_CALL_OFF, "the read stage ends before the call's state");

static struct unix_stage *stage(void)
{
    return (struct unix_stage *)thread_self()->exec->pack;
}

/* --- messages --------------------------------------------------------- */

static struct unix_msg *msg_new(uint64_t nfiles)
{
    struct unix_msg *m = kmalloc(sizeof *m);
    if (m == NULL)
        return NULL;
    memset(m, 0, sizeof *m);
    m->refs = 1;
    if (nfiles != 0) {
        m->cell = kmalloc(nfiles * sizeof(struct file *));
        if (m->cell == NULL) {
            kfree(m);
            return NULL;
        }
        memset(m->cell, 0, nfiles * sizeof(struct file *));
        m->nfiles = nfiles;
    }
    return m;
}

/* Drop a reference to a message; at the last, every file still in a
 * cell of it is put and it is freed. */
static void msg_free(struct unix_msg *m)
{
    if (__atomic_sub_fetch(&m->refs, 1, __ATOMIC_ACQ_REL) != 0)
        return;
    for (uint64_t i = 0; i < m->nfiles; i++)
        flight_drop(&m->cell[i]);
    if (m->cell != NULL)
        kfree(m->cell);
    if (m->data != NULL)
        kfree(m->data);
    kfree(m);
}

/* A record is one pointer. The ring lock or exclusive ownership
 * at final release keeps the message alive while we inspect it. */
static struct unix_msg *queued_msg(struct pipe *p, uint64_t off)
{
    struct unix_msg *m;
    uint8_t b[sizeof m];
    for (uint64_t i = 0; i < sizeof m; i++)
        b[i] = p->ring[(p->head + off + i) % PIPE_SIZE];
    memcpy(&m, b, sizeof m);
    return m;
}

static void unix_drain(struct pipe *p)
{
    for (uint64_t off = 0; off + sizeof(struct unix_msg *) <= p->len; off += sizeof(struct unix_msg *))
        msg_free(queued_msg(p, off));
}

static struct pipe *pipe_of(struct file *end) { return end->priv; }

/* One record from a record pipe, without waiting; NULL with none. */
static struct unix_msg *rec_try(struct file *end)
{
    struct unix_msg *m;
    uint64_t r = pipe_read(pipe_of(end), &m, sizeof m, 1);
    if (r == 0 || IS_ERR(r))
        return NULL;
    if (r != sizeof m)
        panic("unix: a record of %lu bytes", r);
    return m;
}

/* --- the socket's ends ------------------------------------------------ */

static bool is_stream(const struct unix_sock *s) { return s->pair->type == SOCK_STREAM; }
static bool is_dgram(const struct unix_sock *s) { return s->pair->type == SOCK_DGRAM; }

static uint64_t ld(uint64_t *w) { return __atomic_load_n(w, __ATOMIC_ACQUIRE); }

/* The socket's ends are made. */
static bool connected(struct unix_sock *s) { return (ld(&s->state) & US_CONN) != 0; }

/* A reference to the write end *word names, or NULL once it is taken
 * away; under the socket file's position lock. */
static struct file *tx_get(struct unix_sock *s, struct file **word)
{
    adaptive_acquire(&s->self->pos_lock);
    struct file *f = *word;
    if (f != NULL)
        file_get(f);
    adaptive_release(&s->self->pos_lock);
    return f;
}

/* Take the write ends away and put them: the peer's readers see end
 * of file once every writer inside has left. */
static void tx_shut(struct unix_sock *s)
{
    adaptive_acquire(&s->self->pos_lock);
    struct file *a = s->tx, *b = s->ctx;
    s->tx = NULL;
    s->ctx = NULL;
    adaptive_release(&s->self->pos_lock);
    if (a != NULL)
        file_put(a);
    if (b != NULL)
        file_put(b);
}

static void event(struct unix_sock *s)
{
    (void)__atomic_fetch_add(&s->gen, 1, __ATOMIC_ACQ_REL);
}

/* EPIPE for a write the socket may no longer make; a stream's also
 * signals unless the call said MSG_NOSIGNAL. */
static uint64_t epipe(struct unix_sock *s, struct sock_call *c)
{
    if (is_stream(s) && (c->flags & MSG_NOSIGNAL) == 0)
        pipe_sigpipe();
    return ERR(EPIPE);
}

/* Why a write may not go, or 0. */
static uint64_t write_refused(struct unix_sock *s, struct sock_call *c)
{
    if ((ld(&s->shut) & SHUT_SEND) != 0)
        return epipe(s, c);
    return 0;
}

static bool nonblock(struct file *f, struct sock_call *c)
{
    return (f->flags & O_NONBLOCK) != 0 || (c->flags & MSG_DONTWAIT) != 0;
}

/* --- receiving a message's files -------------------------------------- */

/* A message with files reached a reader: kept whole for
 * sys_recvmsg_ctl when the call collects and has none yet, else freed,
 * its files put, and the call told its control was cut. */
static void deliver(struct sock_call *c, struct unix_msg *m)
{
    uint64_t was = MSG_PENDING;
    if (!__atomic_compare_exchange_n(&m->state, &was, MSG_TAKEN, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE)) {
        msg_free(m);                                 /* its sender took it back: nothing arrives */
        return;
    }
    if (m->data != NULL) {
        kfree(m->data);
        m->data = NULL;
    }
    if (m->nfiles == 0) {
        msg_free(m);
        return;
    }
    if (c->recvmsg != 0 && c->in == NULL) {
        c->in = m;
        return;
    }
    c->mflags |= MSG_CTRUNC;
    msg_free(m);
}

/* --- a stream socket's operations -------------------------------------- */

/* The stream's next control record: the one parked, or the pipe's. */
static struct unix_msg *ctl_next(struct unix_sock *s)
{
    struct unix_msg *m = __atomic_exchange_n(&s->pend, NULL, __ATOMIC_ACQ_REL);
    for (;;) {
        if (m == NULL)
            m = rec_try(s->crx);
        if (m == NULL || ld(&m->state) != MSG_DEAD)
            return m;
        msg_free(m);                                 /* a record whose bytes never went */
        m = NULL;
    }
}

/* Park a record not yet due. Another reader's parked meanwhile is
 * delivered now, early, rather than lost (callers one at a time never
 * meet it). */
static void ctl_park(struct unix_sock *s, struct sock_call *c, struct unix_msg *m)
{
    if (m == NULL)
        return;
    struct unix_msg *old = __atomic_exchange_n(&s->pend, m, __ATOMIC_ACQ_REL);
    if (old != NULL)
        deliver(c, old);
}

static uint64_t stream_read(struct file *f, void *buf, uint64_t k)
{
    struct unix_sock *s = f->priv;
    struct sock_call *c = sock_call();
    bool later = c->began != 0;
    if (!connected(s))
        return ERR(EINVAL);                          /* as the reference kernel's unconnected stream */
    if (later && c->stop != 0)
        return 0;
    /* A read stops at the end of the bytes sent with files, as the
     * reference kernel's stops at that buffer's end. */
    struct unix_msg *m = ctl_next(s);
    uint64_t rc = ld(&s->rcvd);
    uint64_t cap = k;
    if (m != NULL && m->pos + m->len > rc && m->pos + m->len - rc < cap)
        cap = m->pos + m->len - rc;
    struct pipe *p = pipe_of(s->rx);
    uint64_t r = pipe_read(p, buf, cap, 1);
    if (r == ERR(EAGAIN)) {
        if ((ld(&s->shut) & SHUT_RCV) != 0) {
            r = 0;
        } else if (later || nonblock(f, c)) {
            ctl_park(s, c, m);
            return later ? 0 : ERR(EAGAIN);
        } else {
            r = pipe_read(p, buf, cap, 0);
        }
    }
    if (IS_ERR(r) || r == 0) {
        ctl_park(s, c, m);
        if (r == 0 && !later) {                      /* the end: an error kept for it comes first, once */
            uint64_t e = __atomic_exchange_n(&s->err, 0, __ATOMIC_ACQ_REL);
            if (e != 0)
                return ERR(e);
        }
        return r;
    }
    c->began = 1;
    uint64_t now = __atomic_fetch_add(&s->rcvd, r, __ATOMIC_ACQ_REL) + r;
    if (m == NULL)
        m = ctl_next(s);                             /* queued while this read waited: before its bytes */
    while (m != NULL && m->pos < now) {              /* its first byte was read: its files arrive */
        deliver(c, m);
        c->stop = 1;
        m = ctl_next(s);
    }
    ctl_park(s, c, m);
    return r;
}

static uint64_t stream_write(struct file *f, const void *buf, uint64_t n)
{
    struct unix_sock *s = f->priv;
    struct sock_call *c = sock_call();
    if (!connected(s))
        return ERR(ENOTCONN);
    uint64_t e = write_refused(s, c);
    if (e != 0)
        return e;
    struct file *tx = tx_get(s, &s->tx);
    if (tx == NULL)
        return epipe(s, c);
    /* The call's files go with its first bytes: a control record
     * queued before them, naming the stream offset they will have,
     * so a reader the bytes wake finds it there. The sender keeps a
     * reference to the record across the write of the bytes; if they
     * do not go it marks the record dead, unless a receive took it
     * meanwhile, and puts the files itself. */
    struct unix_msg *m = c->out;
    if (m != NULL) {
        struct file *ctx = tx_get(s, &s->ctx);
        if (ctx == NULL) {
            file_put(tx);
            return epipe(s, c);
        }
        m->pos = ld(&s->sent);
        m->len = n;
        (void)__atomic_fetch_add(&m->refs, 1, __ATOMIC_ACQ_REL);
        uint64_t w = pipe_write(pipe_of(ctx), &m, sizeof m, nonblock(f, c), 0);
        file_put(ctx);
        if (IS_ERR(w)) {                             /* not queued: the message is still the call's alone */
            (void)__atomic_sub_fetch(&m->refs, 1, __ATOMIC_ACQ_REL);
            file_put(tx);
            return w;
        }
        c->out = NULL;
    }
    uint64_t r = pipe_write(pipe_of(tx), buf, n, nonblock(f, c), 0);
    file_put(tx);
    if (!IS_ERR(r))
        (void)__atomic_fetch_add(&s->sent, r, __ATOMIC_ACQ_REL);
    if (m != NULL) {
        uint64_t was = MSG_PENDING;
        if (IS_ERR(r) &&
            __atomic_compare_exchange_n(&m->state, &was, MSG_DEAD, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE)) {
            for (uint64_t i = 0; i < m->nfiles; i++)
                flight_drop(&m->cell[i]);
        }
        msg_free(m);                                 /* the sender's reference */
    }
    return r;
}

/* --- a datagram or seqpacket socket's operations ----------------------- */

static uint64_t name_out(struct unix_sock *s, uint8_t *out);
static uint64_t dgram_write(struct unix_sock *s, struct sock_call *c, struct unix_msg *m, bool nb);

static uint64_t rec_read(struct file *f, void *buf, uint64_t k)
{
    struct unix_sock *s = f->priv;
    struct sock_call *c = sock_call();
    struct unix_stage *st = stage();
    if (!is_dgram(s) && !connected(s))
        return ERR(ENOTCONN);
    if (c->began == 0) {
        struct unix_msg *m;
        struct pipe *p = pipe_of(s->rx);
        uint64_t r;
        /* A datagram reset wakes the same channel as an arriving
         * record. Sample before both checks to avoid a lost wake. */
        for (;;) {
            uint64_t sq = ld(&p->rseq);
            if (is_dgram(s)) {
                uint64_t e = __atomic_exchange_n(&s->err, 0, __ATOMIC_ACQ_REL);
                if (e)
                    return ERR(e);
            }
            r = pipe_read(p, &m, sizeof m, 1);
            if (r != ERR(EAGAIN))
                break;
            if (ld(&s->shut) & SHUT_RCV) {
                r = 0;
                break;
            }
            if (nonblock(f, c))
                return r;
            if (sleepq_wait(pipe_rchan(p), &p->rseq, sq, 0, 0) == SLEEPQ_INTR)
                return ERR(ERESTARTSYS);
        }
        if (IS_ERR(r))
            return r;
        if (r == 0) {
            uint64_t e = __atomic_exchange_n(&s->err, 0, __ATOMIC_ACQ_REL);
            return e != 0 ? ERR(e) : 0;
        }
        if (r != sizeof m)
            panic("unix: a record of %lu bytes", r);
        if (m->len > UNIX_MSG_MAX)
            panic("unix: a message of %lu bytes", m->len);
        c->namelen = m->fromlen;
        memcpy(c->name, m->from, m->fromlen);
        st->len = m->len;
        st->off = 0;
        if (m->len != 0)
            memcpy(st->data, m->data, m->len);
        deliver(c, m);
        c->began = 1;
        c->record = 1;
    }
    uint64_t n = st->len - st->off;
    if (n > k)
        n = k;
    memcpy(buf, st->data + st->off, n);
    st->off += n;
    return n;                                        /* 0 once the record is out: the call ends */
}

static uint64_t pair_write(struct unix_sock *s, struct sock_call *c, struct unix_msg *m, bool nb)
{
    struct file *tx = tx_get(s, &s->tx);
    if (!tx)
        return epipe(s, c);
    uint64_t w = pipe_write(pipe_of(tx), &m, sizeof m, nb, 0);
    file_put(tx);
    return w;
}

/* One message of n bytes (0 for an empty one), with the call's files. */
static uint64_t rec_send(struct file *f, const void *buf, uint64_t n)
{
    struct unix_sock *s = f->priv;
    struct sock_call *c = sock_call();
    if (!is_dgram(s) && !connected(s))
        return ERR(ENOTCONN);
    if (n > UNIX_MSG_MAX)
        return ERR(EMSGSIZE);
    uint64_t e = write_refused(s, c);
    if (e != 0)
        return e;
    struct unix_msg *m = c->out != NULL ? c->out : msg_new(0);
    if (m == NULL)
        return ERR(ENOMEM);
    if (n != 0) {
        m->data = kmalloc(n);
        if (m->data == NULL) {
            if (c->out == NULL)
                msg_free(m);
            return ERR(ENOMEM);
        }
        memcpy(m->data, buf, n);
    }
    m->len = n;
    if (is_dgram(s) && (ld(&s->state) & US_NAMED))
        m->fromlen = name_out(s, m->from);
    bool nb = nonblock(f, c);
    uint64_t w = is_dgram(s) ? dgram_write(s, c, m, nb) : pair_write(s, c, m, nb);
    if (IS_ERR(w)) {                                 /* not queued: the message is still the call's */
        if (m->data != NULL)
            kfree(m->data);
        m->data = NULL;
        m->len = 0;
        if (c->out == NULL)
            msg_free(m);
        return w;
    }
    c->out = NULL;
    c->wrote = 1;
    return n;
}

static uint64_t rec_write(struct file *f, const void *buf, uint64_t n)
{
    return rec_send(f, buf, n);
}

/* --- readiness --------------------------------------------------------- */

/* A connection waits in a cell of record r. */
static bool name_waiting(uint64_t r)
{
    for (uint64_t j = 0; j < UNIX_BACKLOG_MAX; j++) {
        if (ld(&unix_q[r * UNIX_BACKLOG_MAX + j]) != 0)
            return true;
    }
    return false;
}

static uint64_t sock_ioctl(struct file *f, uint64_t req, uint64_t arg, void *buf)
{
    (void)arg;
    if (req != FIONREAD)
        return ERR(ENOTTY);
    struct unix_sock *s = f->priv;
    uint64_t state = ld(&s->state);
    if (state & US_LISTEN)
        return ERR(EINVAL);
    uint32_t n = 0;
    if (is_dgram(s) || (state & US_CONN)) {
        struct pipe *p = pipe_of(s->rx);
        adaptive_acquire(&p->lock);
        if (is_stream(s)) {
            n = (uint32_t)p->len;
        } else {
            for (uint64_t off = 0; off < p->len; off += sizeof(struct unix_msg *)) {
                n += queued_msg(p, off)->len;
                if (is_dgram(s))
                    break;
            }
        }
        adaptive_release(&p->lock);
    }
    memcpy(buf, &n, sizeof n);
    return 0;
}

static uint64_t sock_poll(struct file *f)
{
    struct unix_sock *s = f->priv;
    uint64_t ev = 0;
    uint64_t shut = ld(&s->shut);
    uint64_t st = ld(&s->state);
    if (is_dgram(s) && !(st & US_CONN))
        return POLLOUT | (pipe_read_poll(pipe_of(s->rx)) & POLLIN) | (ld(&s->err) ? POLLERR : 0);
    if ((st & US_CONN) == 0) {
        /* A listener is readable with a connection waiting and never
         * writable; a socket not yet connected is hung up and
         * writable (the reference kernel's unix_poll). */
        if ((st & US_LISTEN) != 0) {
            if (name_waiting(s->rec))
                ev |= POLLIN;
        } else {
            ev |= POLLOUT | POLLHUP;
        }
        if ((shut & SHUT_RCV) != 0)
            ev |= POLLIN | EPOLLRDHUP;
        if (shut == (SHUT_RCV | SHUT_SEND))
            ev |= POLLHUP;
        return ev;
    }
    if ((pipe_read_poll(pipe_of(s->rx)) & POLLIN) != 0)
        ev |= POLLIN;
    if ((pipe_write_poll(pipe_of(s->keep_rd)) & POLLOUT) != 0)
        ev |= POLLOUT;
    if (!is_dgram(s)) {
        if ((shut & SHUT_RCV) != 0)
            ev |= POLLIN | EPOLLRDHUP;
        if (shut == (SHUT_RCV | SHUT_SEND))
            ev |= POLLHUP;
    }
    if (ld(&s->err) != 0)
        ev |= POLLERR;
    return ev;
}

/* The event generation (file_ops' gen): the two pipes' wait words
 * toward this socket's waits, which pipe_wake counts up before it
 * notifies poll at every write, read and release, the socket's own
 * count of its shutdowns, closes and connects, and a bound socket's
 * record's wait word, which unix_name_wake counts up before it
 * notifies at every connection queued, taken or refused. Each only
 * counts up, and a term joins the sum when its bit of `state` is
 * set, which is for good. */
static uint64_t sock_gen(struct file *f)
{
    struct unix_sock *s = f->priv;
    uint64_t st = ld(&s->state), g = ld(&s->gen);
    if ((st & US_BOUND) != 0)
        g += ld(&unix_names[s->rec].seq);
    if (is_dgram(s) && !(st & US_CONN))
        g += ld(&pipe_of(s->rx)->rseq);
    if ((st & US_CONN) != 0)
        g += __atomic_load_n(&pipe_of(s->rx)->rseq, __ATOMIC_ACQUIRE) +
             __atomic_load_n(&pipe_of(s->keep_rd)->wseq, __ATOMIC_ACQUIRE);
    return g;
}

/* --- the release -------------------------------------------------------- */

static void put_end(struct file **word)
{
    struct file *f = *word;
    *word = NULL;
    if (f != NULL)
        file_put(f);
}

/* Put every end the socket holds. No operation is inside the socket. */
static void sock_ends_put(struct unix_sock *s)
{
    put_end(&s->tx);
    put_end(&s->ctx);
    put_end(&s->rx);
    put_end(&s->crx);
    put_end(&s->keep_rd);
    put_end(&s->keep_crd);
    put_end(&s->keep_wr);
}

static void pair_put(struct unix_pair *pr)
{
    if (__atomic_sub_fetch(&pr->refs, 1, __ATOMIC_ACQ_REL) == 0)
        kfree(pr);
}

/* A half of a pair is released: a socket whose file's last reference
 * is gone, or an embryo its listener's close found still queued. A
 * half never connected has no ends and no peer to tell. Else the
 * peer is told first (its bits, its error: an embryo's client is
 * reset whatever it sent, as the reference kernel's), then what was
 * sent here and never received is freed, its files put, then the
 * ends go, which wakes the peer. A record a sender queues after this
 * drain stays in its pipe until that pipe is freed, at the sender's
 * own release at the latest (unix_drain). */
static void sock_drop(struct unix_sock *s, bool embryo)
{
    struct unix_sock *p = s->peer;
    bool conn = !is_dgram(s);
    bool unread = embryo;
    if (!connected(s)) {
        sock_ends_put(s);
        pair_put(s->pair);
        return;
    }
    (void)__atomic_exchange_n(&s->closed, 1, __ATOMIC_ACQ_REL);
    if (conn)
        (void)__atomic_fetch_or(&p->shut, SHUT_RCV | SHUT_SEND, __ATOMIC_ACQ_REL);
    if (is_stream(s)) {
        uint8_t b[64];
        uint64_t r;
        while ((r = pipe_read(pipe_of(s->rx), b, sizeof b, 1)) != 0 && !IS_ERR(r))
            unread = true;
        struct unix_msg *m;
        while ((m = ctl_next(s)) != NULL)
            msg_free(m);
    } else {
        struct unix_msg *m;
        while ((m = rec_try(s->rx)) != NULL) {
            unread = true;
            msg_free(m);
        }
    }
    if (conn && unread)
        (void)__atomic_exchange_n(&p->err, ECONNRESET, __ATOMIC_ACQ_REL);
    event(p);
    sock_ends_put(s);
    poll_notify();
    pair_put(s->pair);
}

/* The last reference to the socket's file is gone. A bound socket
 * gives its name back first: unpublished (a connect from here on
 * finds no such name, and one asleep at the full queue is woken to
 * find so), then every connection still waiting released, then the
 * record freed. */
static void sock_release(struct file *f)
{
    struct unix_sock *s = f->priv;
    if ((ld(&s->state) & US_BOUND) != 0) {
        uint64_t e;
        unix_name_unbind(s->rec);
        while ((e = unix_name_drain(s->rec)) != 0)
            sock_drop((struct unix_sock *)e, true);
        unix_name_free(s->rec);
        if (s->addr.node)
            vnode_put(s->addr.node);
    }
    sock_drop(s, false);
}

static const struct file_ops unix_stream_ops, unix_rec_ops;

/* --- the making --------------------------------------------------------- */

/* One direction, from a to b: a's write end and b's read end of a new
 * pipe, a's second reference to the read end, and for a datagram
 * pair b's to the write end; with ctl, the stream's control pipe. */
static uint64_t direction(struct unix_sock *a, struct unix_sock *b, bool ctl, bool dgram)
{
    struct file *rd, *wr;
    uint64_t r = pipe_create(0, &rd, &wr);
    if (IS_ERR(r))
        return r;
    if (ctl) {
        pipe_of(rd)->drain = unix_drain;
        a->ctx = wr;
        b->crx = rd;
        a->keep_crd = file_get(rd);
        return 0;
    }
    if (!is_stream(a))
        pipe_of(rd)->drain = unix_drain;
    a->tx = wr;
    b->rx = rd;
    a->keep_rd = file_get(rd);
    if (dgram)
        b->keep_wr = file_get(wr);
    return 0;
}

static uint64_t my_pid(void)
{
    struct proc *me = me_proc();
    return me != NULL ? me->pid : 0;
}

/* A pair's record with no ends and no file: one reference, its first
 * half's. */
static struct unix_pair *pair_new(uint64_t type)
{
    struct unix_pair *pr = kmalloc(sizeof *pr);
    if (pr == NULL)
        return NULL;
    memset(pr, 0, sizeof *pr);
    pr->type = type;
    static uint64_t next_id;
    if (type == SOCK_DGRAM) {
        pr->s[0].id = __atomic_add_fetch(&next_id, 2, __ATOMIC_RELAXED);
        pr->s[1].id = pr->s[0].id - 1;
    }
    pr->refs = 1;
    pr->pid = my_pid();
    for (int i = 0; i < 2; i++) {
        pr->s[i].pair = pr;
        pr->s[i].peer = &pr->s[1 - i];
    }
    return pr;
}

/* The pair's pipes, both ways; or an error and none left. */
static uint64_t ends_make(struct unix_pair *pr)
{
    bool stream = pr->type == SOCK_STREAM, dgram = pr->type == SOCK_DGRAM;
    uint64_t r = direction(&pr->s[0], &pr->s[1], false, dgram);
    if (!IS_ERR(r))
        r = direction(&pr->s[1], &pr->s[0], false, dgram);
    if (!IS_ERR(r) && stream)
        r = direction(&pr->s[0], &pr->s[1], true, false);
    if (!IS_ERR(r) && stream)
        r = direction(&pr->s[1], &pr->s[0], true, false);
    if (IS_ERR(r)) {
        sock_ends_put(&pr->s[0]);
        sock_ends_put(&pr->s[1]);
    }
    return r;
}

/* A new open file for a half of a pair of type `type`. */
static struct file *half_file(struct unix_sock *s, uint64_t type, uint64_t nb)
{
    bool stream = type == SOCK_STREAM;
    return file_new(stream ? &unix_stream_ops : &unix_rec_ops,
                    O_RDWR | nb | FILE_READ | FILE_WRITE | FILE_STREAM | (stream ? 0 : FILE_RECORD), s);
}

/* A pair of type `type`: two files with one reference each, or an
 * error and nothing made. */
static uint64_t pair_make(uint64_t type, uint64_t nb, struct file **f0, struct file **f1)
{
    struct unix_pair *pr = pair_new(type);
    if (pr == NULL)
        return ERR(ENOMEM);
    pr->refs = 2;
    uint64_t r = ends_make(pr);
    struct file *f[2] = { NULL, NULL };
    if (!IS_ERR(r)) {
        f[0] = half_file(&pr->s[0], type, nb);
        f[1] = half_file(&pr->s[1], type, nb);
        if (f[0] == NULL || f[1] == NULL)
            r = ERR(ENOMEM);
    }
    if (IS_ERR(r)) {                                 /* nothing names the pair: undo it by hand */
        for (int i = 0; i < 2; i++) {
            if (f[i] != NULL)
                kfree(f[i]);
            sock_ends_put(&pr->s[i]);
        }
        kfree(pr);
        return r;
    }
    for (int i = 0; i < 2; i++) {
        pr->s[i].self = f[i];
        pr->s[i].peerids = cred_effective();
        pr->s[i].peerpid = pr->pid;
        pr->s[i].state = US_CONN;
        if (type == SOCK_DGRAM)
            pr->s[i].dest = pr->s[i].peer->id;
    }
    *f0 = f[0];
    *f1 = f[1];
    return 0;
}

/* socketpair(domain, type, protocol, sv), its first half, as
 * sys_pipe2's (files/pipe2call.lean): the pair made, two descriptors
 * reserved, the two numbers kept in the scratch area for the
 * dispatcher's copy; then sys_pipe2_commit or sys_pipe2_abort, the
 * emitted second halves, by the dispatcher. The errors in the
 * reference kernel's order. */
uint64_t sys_socketpair(uint64_t domain, uint64_t type, uint64_t protocol)
{
    domain = (uint32_t)domain;
    type = (uint32_t)type;
    protocol = (uint32_t)protocol;
    uint64_t flags = type & ~UINT64_C(0xf);
    type &= 0xf;
    if ((flags & ~(uint64_t)(O_CLOEXEC | O_NONBLOCK)) != 0)
        return ERR(EINVAL);
    if (domain != AF_UNIX)
        return ERR(EAFNOSUPPORT);
    if (type >= SOCK_MAX)
        return ERR(EINVAL);
    if (protocol != 0 && protocol != AF_UNIX)
        return ERR(EPROTONOSUPPORT);
    if (type == SOCK_RAW)
        type = SOCK_DGRAM;                           /* as the reference kernel's unix_create */
    if (type != SOCK_STREAM && type != SOCK_DGRAM && type != SOCK_SEQPACKET)
        return ERR(ESOCKTNOSUPPORT);
    struct fdtable *t = fd_table();
    if (t == NULL)
        return ERR(EPERM);
    struct file *f0, *f1;
    uint64_t r = pair_make(type, flags & O_NONBLOCK, &f0, &f1);
    if (IS_ERR(r))
        return r;
    uint64_t a = fd_reserve(t, 0);
    uint64_t b = IS_ERR(a) ? a : fd_reserve(t, 0);
    if (IS_ERR(b)) {
        if (!IS_ERR(a))
            fd_unreserve(t, a);
        file_put(f0);
        file_put(f1);
        return b;
    }
    pipe2_keep(t, a, b, f0, f1, (flags & O_CLOEXEC) != 0);
    return 0;
}

/* --- names: the trusted primitives of files/unixname.c ------------------ */

struct unix_name_rec unix_names[UNIX_NAMES_MAX + 1];
uint64_t unix_q[(UNIX_NAMES_MAX + 1) * UNIX_BACKLOG_MAX];
uint64_t unix_qs[(UNIX_NAMES_MAX + 1) * UNIX_BACKLOG_MAX];
struct adaptive unix_name_lock = ADAPTIVE_INIT(ADAPTIVE_UNIXNAME);
static uint64_t unix_auto;              /* autobind's next name; counted up */

static struct wchan name_chan(uint64_t r) { return (struct wchan){ (uint64_t)&unix_names[r], 1 }; }

uint64_t unix_name_same(uint64_t j, uint64_t key)
{
    const struct unix_addr *a = (const struct unix_addr *)key;
    struct unix_name_rec *n = &unix_names[j];
    if (!ld(&n->bound) || n->addr.type != a->type)
        return 0;
    if (a->node || n->addr.node)
        return a->node == n->addr.node ? key : 0;
    if (n->addr.len != a->len ||
        memcmp(n->addr.name, a->name, a->len) != 0)
        return 0;
    return key;
}

void unix_name_publish(uint64_t r, uint64_t key)
{
    unix_names[r].addr = *(const struct unix_addr *)key;
    (void)__atomic_exchange_n(&unix_names[r].bound, 1, __ATOMIC_ACQ_REL);
}

void unix_name_unpublish(uint64_t r)
{
    (void)__atomic_exchange_n(&unix_names[r].bound, 0, __ATOMIC_ACQ_REL);
}

void unix_name_wake(uint64_t r)
{
    struct wchan c = name_chan(r);
    sleepq_acquire(c);
    (void)__atomic_fetch_add(&unix_names[r].seq, 1, __ATOMIC_ACQ_REL);
    (void)sleepq_wake_locked(c, ~UINT64_C(0));
    sleepq_release(c);
    poll_notify();                      /* a poll, select or epoll on the listener may now be ready */
}

/* Under the name lock. Only a live path binding can mismatch.
 * Abstract namespaces are disjoint by type. */
static uint64_t find_name(const struct unix_addr *a, uint64_t *r)
{
    *r = unix_name_lookup((uint64_t)a);
    if (*r)
        return 0;
    if (a->node) {
        for (uint64_t j = 1; j <= UNIX_NAMES_MAX; j++)
            if (ld(&unix_names[j].bound) && unix_names[j].addr.node == a->node)
                return ERR(EPROTOTYPE);
    }
    return ERR(ECONNREFUSED);
}

/* --- names: the family's bind, listen, connect, accept ------------------ */

/* The one bind, listen or connect that may change the socket's
 * state now. */
static bool busy_enter(struct unix_sock *s)
{
    return (__atomic_fetch_or(&s->state, US_BUSY, __ATOMIC_ACQ_REL) & US_BUSY) == 0;
}

static void busy_leave(struct unix_sock *s)
{
    (void)__atomic_fetch_and(&s->state, ~(uint64_t)US_BUSY, __ATOMIC_ACQ_REL);
}

/* The program's address, len bytes of a struct sockaddr_un, as a name
 * of the socket's type: the reference kernel's unix_validate_addr
 * (EINVAL for no byte of a name, for more than sun_path holds, for
 * another family). */
static uint64_t addr_parse(struct unix_sock *s, const uint8_t *addr, uint64_t len, struct unix_addr *a)
{
    uint16_t family;
    if (len <= 2 || len > 2 + UNIX_PATH_MAX)
        return ERR(EINVAL);
    memcpy(&family, addr, sizeof family);
    if (family != AF_UNIX)
        return ERR(EINVAL);
    memset(a, 0, sizeof *a);
    a->type = s->pair->type;
    a->len = len - 2;
    memcpy(a->name, addr + 2, len - 2);
    if (a->name[0])
        a->len = strlen((const char *)a->name) + 1;
    return 0;
}

static uint64_t resolve_name(struct unix_sock *s, const uint8_t *addr, uint64_t len, struct unix_addr *a)
{
    uint64_t x = addr_parse(s, addr, len, a);
    if (x || !a->name[0])
        return x;
    x = vfs_lookup(NULL, (const char *)a->name, true, &a->node);
    if (x)
        return x;
    x = vfs_may(a->node, W_OK, false);
    if (x)
        vnode_put(a->node);
    return x;
}

/* The exclusive insert hands its public vnode reference to the
 * binding. A racing insert still gets EADDRINUSE. */
static uint64_t make_path(struct unix_addr *a)
{
    struct vnode *dir, *old;
    const char *base;
    uint64_t n;
    uint64_t x = vfs_lookup_parent(NULL, (const char *)a->name, &dir, &base, &n);
    if (x)
        return x;
    if (!n || (n == 1 && base[0] == '.') || (n == 2 && !memcmp(base, "..", 2))) {
        x = ERR(EEXIST);
    } else {
        x = dir->ops->lookup ? dir->ops->lookup(dir, base, n, &old) : ERR(ENOTDIR);
        if (!x) {
            vnode_put(old);
            x = ERR(EEXIST);
        } else if (x == ERR(ENOENT) && base[n] != '/') {
            uint32_t mode = 0777 & ~__atomic_load_n(&me_proc()->fs->umask, __ATOMIC_ACQUIRE);
            x = vfs_may(dir, W_OK | X_OK, false);
            if (!x)
                x = vnode_rdonly(dir) || !dir->ops->mksock ? ERR(EROFS) :
                    dir->ops->mksock(dir, base, n, mode, &a->node);
        }
    }
    vnode_put(dir);
    return x == ERR(EEXIST) ? ERR(EADDRINUSE) : x;
}

static uint64_t addr_out(const struct unix_addr *a, uint8_t *out)
{
    uint16_t family = AF_UNIX;
    memcpy(out, &family, sizeof family);
    if (!a)
        return 2;
    memcpy(out + 2, a->name, a->len);
    return 2 + a->len;
}

static uint64_t name_out(struct unix_sock *s, uint8_t *out)
{
    return addr_out(ld(&s->state) & US_NAMED ? &s->addr : NULL, out);
}

/* Under unix_name_lock, even for a pair whose ends have no names. */
static bool dgram_allows(struct unix_sock *to, struct unix_sock *from)
{
    return !to->dest || to->dest == from->id;
}

/* Under unix_name_lock. A fresh bind, even in the same record,
 * gets a different endpoint number. */
static uint64_t dgram_record(uint64_t id)
{
    for (uint64_t j = 1; j <= UNIX_NAMES_MAX; j++)
        if (ld(&unix_names[j].bound) &&
            ((struct unix_sock *)ld(&unix_names[j].owner))->id == id)
            return j;
    return 0;
}

static void dgram_disconnected(struct unix_sock *s, uint64_t old)
{
    /* Never nest the name and pipe locks. Bound the drain even if
     * senders refill the pipe. rec_try hands us one whole message
     * with neither lock held, so flight_drop can put its files. */
    struct unix_msg *m = rec_try(s->rx);
    if (!m)
        return;
    msg_free(m);
    for (uint64_t i = 1; i < UNIX_QUEUE_MAX && (m = rec_try(s->rx)) != NULL; i++)
        msg_free(m);

    /* Look up the old endpoint afresh. The pair pins its other
     * half, but only our keep_rd survives that half's close. */
    struct file *rd = NULL;
    adaptive_acquire(&unix_name_lock);
    struct unix_sock *peer = s->peer;
    if (old != peer->id) {
        uint64_t r = dgram_record(old);
        peer = r ? (struct unix_sock *)ld(&unix_names[r].owner) : NULL;
    }
    if (peer && peer->dest == s->id && !ld(&peer->closed)) {
        rd = file_get(peer == s->peer ? s->keep_rd : peer->rx);
        (void)__atomic_exchange_n(&peer->err, ECONNRESET, __ATOMIC_ACQ_REL);
    }
    adaptive_release(&unix_name_lock);
    if (rd) {
        struct pipe *p = pipe_of(rd);
        pipe_wake(pipe_rchan(p), &p->rseq);
        file_put(rd);
    }
}

/* NULL is AF_UNSPEC. Only a successful change leaves the old peer. */
static uint64_t dgram_connect(struct unix_sock *s, const struct unix_addr *a)
{
    uint64_t r;
    adaptive_acquire(&unix_name_lock);
    uint64_t old = s->dest;
    uint64_t x = a ? find_name(a, &r) : 0;
    if (!a) {
        s->dest = 0;
    } else if (!x) {
        struct unix_sock *to = (struct unix_sock *)ld(&unix_names[r].owner);
        if (!dgram_allows(to, s)) {
            x = ERR(EPERM);
        } else {
            s->dest = to->id;
            s->remote = unix_names[r].addr;
            s->remote.node = NULL;
        }
    }
    bool left = old && old != s->dest;
    adaptive_release(&unix_name_lock);
    if (left)
        dgram_disconnected(s, old);
    return x;
}

/* Take both pipe ends while publication guarantees their lifetime.
 * Drop the reader before sleeping so close can wake a full writer.
 * No file_put, VFS operation or pipe lock under the name lock. */
static uint64_t dgram_write(struct unix_sock *s, struct sock_call *c, struct unix_msg *m, bool nb)
{
    struct unix_addr a = {0};
    uint64_t x = c->namelen ? resolve_name(s, c->name, c->namelen, &a) : 0;
    if (x)
        return x;
    for (;;) {
        struct file *rd = NULL, *wr = NULL;
        uint64_t r = 0;
        adaptive_acquire(&unix_name_lock);
        if (c->namelen) {
            x = find_name(&a, &r);
        } else if (s->dest == s->peer->id) {
            /* The pair keeps the peer record alive even after close.
             * Use our own write end, never the peer's released ends. */
            if (ld(&s->peer->closed)) {
                s->dest = 0;
                x = ERR(ECONNREFUSED);
            } else if (!dgram_allows(s->peer, s)) {
                x = ERR(EPERM);
            } else if (ld(&s->peer->shut) & SHUT_RCV) {
                x = ERR(EPIPE);
            }
            adaptive_release(&unix_name_lock);
            return x ? x : pair_write(s, c, m, nb);
        } else {
            r = s->dest ? dgram_record(s->dest) : 0;
            x = r ? 0 : s->dest ? ERR(ECONNREFUSED) : ERR(ENOTCONN);
            if (x)
                s->dest = 0;
        }
        if (!x) {
            struct unix_sock *to = (struct unix_sock *)ld(&unix_names[r].owner);
            if (!dgram_allows(to, s))
                x = ERR(EPERM);
            else if (ld(&to->shut) & SHUT_RCV)
                x = ERR(EPIPE);
            else {
                rd = file_get(to->rx);
                wr = file_get(to->keep_wr);
            }
        }
        adaptive_release(&unix_name_lock);
        if (x)
            break;
        struct pipe *p = pipe_of(wr);
        uint64_t sq = ld(&p->wseq);
        x = pipe_write(p, &m, sizeof m, 1, 0);
        file_put(rd);
        bool wait = !nb && x == ERR(EAGAIN);
        if (wait && sleepq_wait(pipe_wchan(p), &p->wseq, sq, 0, 0) == SLEEPQ_INTR) {
            x = ERR(ERESTARTSYS);
            wait = false;
        }
        file_put(wr);
        if (!wait)
            break;
    }
    if (a.node)
        vnode_put(a.node);
    return x;
}

/* bind(2). An address of the family alone asks for a name of the
 * kernel's choosing (autobind: a NUL and five hex digits, as the
 * reference kernel's), and is no error on a socket that has a name.
 * A pathname creates its node before publishing the key. */
static uint64_t unix_bind(struct file *f, const uint8_t *addr, uint64_t len)
{
    struct unix_sock *s = f->priv;
    struct unix_addr a;
    uint16_t family = 0;
    if (len >= 2)
        memcpy(&family, addr, sizeof family);
    bool autob = len == 2 && family == AF_UNIX;
    if (!autob) {
        uint64_t e = addr_parse(s, addr, len, &a);
        if (e != 0)
            return e;
    }
    if (!busy_enter(s))
        return ERR(EINVAL);
    uint64_t x;
    if ((ld(&s->state) & US_NAMED) != 0) {
        x = autob ? 0 : ERR(EINVAL);
    } else {
        uint64_t r = unix_name_alloc((uint64_t)s);
        if (r == 0) {
            x = ERR(ENOMEM);
        } else {
            if (autob) {
                x = ERR(EADDRINUSE);
                for (int i = 0; i < UNIX_AUTOBIND_TRIES && x == ERR(EADDRINUSE); i++) {
                    static const char hex[] = "0123456789abcdef";
                    uint64_t k = __atomic_fetch_add(&unix_auto, 1, __ATOMIC_ACQ_REL);
                    memset(&a, 0, sizeof a);
                    a.type = s->pair->type;
                    a.len = 6;
                    for (int d = 0; d < 5; d++)
                        a.name[1 + d] = (uint8_t)hex[(k >> (4 * (4 - d))) & 0xf];
                    x = unix_name_bind(r, (uint64_t)&a);
                }
                if (x == ERR(EADDRINUSE))
                    x = ERR(ENOSPC);
            } else {
                x = a.name[0] ? make_path(&a) : 0;
                if (!x)
                    x = unix_name_bind(r, (uint64_t)&a);
            }
            if (x != 0) {
                if (a.node)
                    vnode_put(a.node);
                unix_name_free(r);                   /* claimed and never published */
            } else {
                s->addr = a;
                s->rec = r;
                (void)__atomic_fetch_or(&s->state, US_NAMED | US_BOUND, __ATOMIC_ACQ_REL);
            }
        }
    }
    busy_leave(s);
    return x;
}

/* listen(2): the backlog and one may wait (unixname.c cuts it to its
 * cells); a second listen changes it, and a connect asleep at the
 * full queue looks again. */
static uint64_t unix_listen(struct file *f, uint64_t backlog)
{
    struct unix_sock *s = f->priv;
    if (is_dgram(s))
        return ERR(EOPNOTSUPP);
    if (!busy_enter(s))
        return ERR(EINVAL);
    uint64_t st = ld(&s->state), x = 0;
    if ((st & US_BOUND) == 0 || (st & US_CONN) != 0) {
        x = ERR(EINVAL);
    } else {
        adaptive_acquire(&unix_name_lock);
        unix_names[s->rec].pid = my_pid();
        unix_names[s->rec].effective = cred_effective();
        adaptive_release(&unix_name_lock);
        unix_name_listen(s->rec, (uint64_t)(uint32_t)backlog + 1);
        (void)__atomic_fetch_or(&s->state, US_LISTEN, __ATOMIC_ACQ_REL);
        unix_name_wake(s->rec);
    }
    busy_leave(s);
    return x;
}

/* The preliminary lookup snapshots the original spelling even
 * after rename. The emitted enqueue checks the key again. */
static uint64_t connect_name(struct file *f, struct unix_addr *a)
{
    struct unix_sock *s = f->priv, *e = s->peer;
    struct unix_pair *pr = s->pair;
    uint64_t pid = 0, ids = 0, r;
    if (is_dgram(s))
        return dgram_connect(s, a);
    adaptive_acquire(&unix_name_lock);
    uint64_t x = find_name(a, &r);
    if (!x) {
        if (!ld(&unix_names[r].backlog))
            x = ERR(ECONNREFUSED);
        else {
            pid = unix_names[r].pid;
            ids = unix_names[r].effective;
            *a = unix_names[r].addr;
        }
    }
    adaptive_release(&unix_name_lock);
    if (x)
        return x;
    if (!busy_enter(s))
        return ERR(EALREADY);
    uint64_t st = ld(&s->state);
    if ((st & US_LISTEN) != 0)
        x = ERR(EINVAL);
    else if ((st & US_CONN) != 0)
        x = ERR(EISCONN);
    else
        x = ends_make(pr);
    if (x != 0) {
        busy_leave(s);
        return x;
    }
    e->addr = *a;
    e->addr.node = NULL;
    e->peerids = cred_effective();
    e->peerpid = my_pid();
    e->state = US_NAMED | US_CONN;
    s->peerids = ids;
    s->peerpid = pid;
    (void)__atomic_fetch_add(&pr->refs, 1, __ATOMIC_ACQ_REL);      /* the embryo's half */
    for (;;) {
        x = unix_name_connect((uint64_t)a, (uint64_t)e);
        if (x == 0 || IS_ERR(x))
            break;
        if ((f->flags & O_NONBLOCK) != 0) {
            x = ERR(EAGAIN);
            break;
        }
        uint64_t r = x, sq = ld(&unix_names[r].seq);
        x = unix_name_connect((uint64_t)a, (uint64_t)e);
        if (x == 0 || IS_ERR(x))
            break;
        if (x == r && sleepq_wait(name_chan(r), &unix_names[r].seq, sq, 0, 0) == SLEEPQ_INTR) {
            x = ERR(ERESTARTSYS);
            break;
        }
    }
    if (x != 0) {                                    /* not queued: the embryo was never seen; unmake it */
        sock_ends_put(s);
        sock_ends_put(e);
        e->state = 0;
        (void)__atomic_sub_fetch(&pr->refs, 1, __ATOMIC_ACQ_REL);
    } else {
        (void)__atomic_fetch_or(&s->state, US_CONN, __ATOMIC_ACQ_REL);
        event(s);
        poll_notify();
    }
    busy_leave(s);
    return x;
}

static uint64_t unix_connect(struct file *f, const uint8_t *addr, uint64_t len)
{
    struct unix_addr a;
    struct unix_sock *s = f->priv;
    uint16_t family;
    if (is_dgram(s) && len >= sizeof family) {
        memcpy(&family, addr, sizeof family);
        if (family == AF_UNSPEC)
            return dgram_connect(s, NULL);
    }
    uint64_t x = resolve_name(s, addr, len, &a);
    if (x)
        return x;
    x = connect_name(f, &a);
    if (a.node)
        vnode_put(a.node);
    return x;
}

/* accept(2): the connection that waited longest, its file made here;
 * the client's name into `name`. With none waiting a non-blocking
 * listener answers EAGAIN and another sleeps on the record's wait
 * word, read before the second look. */
static uint64_t unix_accept(struct file *f, uint64_t nonblock, struct file **out, uint8_t *name, uint64_t *len)
{
    struct unix_sock *s = f->priv;
    if ((ld(&s->state) & US_LISTEN) == 0)
        return ERR(EINVAL);
    uint64_t r = s->rec, e;
    for (;;) {
        if ((ld(&s->shut) & SHUT_RCV) != 0)
            return ERR(EINVAL);
        e = unix_name_accept(r);
        if (e != 0)
            break;
        if ((f->flags & O_NONBLOCK) != 0)
            return ERR(EAGAIN);
        uint64_t sq = ld(&unix_names[r].seq);
        e = unix_name_accept(r);
        if (e != 0)
            break;
        if (sleepq_wait(name_chan(r), &unix_names[r].seq, sq, 0, 0) == SLEEPQ_INTR)
            return ERR(ERESTARTSYS);
    }
    struct unix_sock *n = (struct unix_sock *)e;
    struct file *nf = half_file(n, n->pair->type, nonblock);
    if (nf == NULL) {
        sock_drop(n, true);                          /* taken and not kept: its client is reset */
        return ERR(ENOMEM);
    }
    n->self = nf;
    *len = name_out(n->peer, name);
    *out = nf;
    return 0;
}

/* getsockname(2) and getpeername(2): a socket's name is its own for
 * good; an accepted socket carries its listener's. */
static uint64_t unix_getname(struct file *f, uint64_t peer, uint8_t *name, uint64_t *len)
{
    struct unix_sock *s = f->priv;
    if (peer && is_dgram(s)) {
        adaptive_acquire(&unix_name_lock);
        bool has_peer = s->dest != 0;
        if (s->dest == s->peer->id)
            *len = name_out(s->peer, name);
        else if (has_peer)
            *len = addr_out(&s->remote, name);
        adaptive_release(&unix_name_lock);
        return has_peer ? 0 : ERR(ENOTCONN);
    }
    if (peer != 0) {
        if (!connected(s))
            return ERR(ENOTCONN);
        s = s->peer;
    }
    *len = name_out(s, name);
    return 0;
}

/* socket(AF_UNIX, type, protocol): files/sock_glue.c's maker for the
 * family. Only a datagram socket needs its pipe immediately. */
uint64_t unix_make(uint64_t type, uint64_t protocol, uint64_t nonblock, struct file **out)
{
    if (type >= SOCK_MAX)
        return ERR(EINVAL);
    if (protocol != 0 && protocol != AF_UNIX)
        return ERR(EPROTONOSUPPORT);
    if (type == SOCK_RAW)
        type = SOCK_DGRAM;                           /* as the reference kernel's unix_create */
    if (type != SOCK_STREAM && type != SOCK_DGRAM && type != SOCK_SEQPACKET)
        return ERR(ESOCKTNOSUPPORT);
    struct unix_pair *pr = pair_new(type);
    if (pr == NULL)
        return ERR(ENOMEM);
    struct file *f = half_file(&pr->s[0], type, nonblock);
    if (f == NULL) {
        kfree(pr);
        return ERR(ENOMEM);
    }
    if (type == SOCK_DGRAM) {
        struct unix_sock *s = &pr->s[0];
        uint64_t x = pipe_create(0, &s->rx, &s->keep_wr);
        if (x) {
            kfree(f);
            kfree(pr);
            return x;
        }
        pipe_of(s->rx)->drain = unix_drain;
    }
    pr->s[0].self = f;
    *out = f;
    return 0;
}

/* --- the family's operations (files/sock.h) ----------------------------- */

static uint64_t unix_shutdown(struct file *f, uint64_t how)
{
    struct unix_sock *s = f->priv, *p = s->peer;
    bool rd = how != 1, wr = how != 0, conn = !is_dgram(s);
    if (!connected(s)) {
        /* Not connected: the socket's own bits and nothing else, 0
         * as the reference kernel answers; a listener shut for
         * reading takes no more connections and accepts none. */
        uint64_t st = ld(&s->state);
        (void)__atomic_fetch_or(&s->shut, (rd ? SHUT_RCV : 0) | (wr ? SHUT_SEND : 0), __ATOMIC_ACQ_REL);
        event(s);
        if (rd && (st & US_BOUND) != 0) {
            unix_name_listen(s->rec, 0);
            unix_name_wake(s->rec);
        } else {
            poll_notify();
        }
        return 0;
    }
    if (rd) {
        (void)__atomic_fetch_or(&s->shut, SHUT_RCV, __ATOMIC_ACQ_REL);
        if (conn)
            (void)__atomic_fetch_or(&p->shut, SHUT_SEND, __ATOMIC_ACQ_REL);
    }
    if (wr) {
        (void)__atomic_fetch_or(&s->shut, SHUT_SEND, __ATOMIC_ACQ_REL);
        if (conn)
            (void)__atomic_fetch_or(&p->shut, SHUT_RCV, __ATOMIC_ACQ_REL);
    }
    event(s);
    event(p);
    if (wr && conn)
        tx_shut(s);                                  /* the peer's readers: end of file */
    poll_notify();
    return 0;
}

/* An address is the connected stream's EISCONN, ignored by a
 * seqpacket socket and a destination for a datagram. */
static uint64_t unix_send_check(struct file *f, uint64_t flags, bool has_name)
{
    struct unix_sock *s = f->priv;
    if (has_name && is_stream(s))
        return connected(s) ? ERR(EISCONN) : ERR(EOPNOTSUPP);
    if ((flags & MSG_OOB) != 0)
        return ERR(EOPNOTSUPP);
    return 0;
}

/* MSG_PEEK is not implemented (syscall/ABI.md). */
static uint64_t unix_recv_check(struct file *f, uint64_t flags)
{
    (void)f;
    return (flags & (MSG_PEEK | MSG_OOB)) != 0 ? ERR(EOPNOTSUPP) : 0;
}

/* The empty message a send of no bytes is, on a datagram or
 * seqpacket socket; a stream's sends nothing, and the files the call
 * carried are put at its end, as the reference kernel's. */
static uint64_t unix_send_empty(struct file *f)
{
    return is_stream(f->priv) ? 0 : rec_send(f, NULL, 0);
}

static void unix_call_end(struct sock_call *c)
{
    if (c->out != NULL)
        msg_free(c->out);
    if (c->in != NULL)
        msg_free(c->in);
    c->out = NULL;
    c->in = NULL;
}

struct cmsghdr64 {
    uint64_t len;
    uint32_t level, type;
};

/* sendmsg's control bytes: every SCM_RIGHTS descriptor looked up and
 * its reference parked in a cell of the call's message. The
 * reference kernel's errors: EINVAL for a header shorter than itself
 * or longer than what is left, for more than SCM_MAX_FD descriptors
 * and for another type of SOL_SOCKET's; EBADF for a descriptor not
 * open; a message of another level is passed over. This kernel's
 * own: ETOOMANYREFS for a descriptor that is a local socket
 * (files/INVARIANTS.md: no socket travels in a socket). */
static uint64_t unix_send_ctl(struct file *f, const uint8_t *ctl, uint64_t len)
{
    (void)f;
    struct sock_call *c = sock_call();
    uint64_t nfd = 0;
    for (int pass = 0; pass < 2; pass++) {
        struct unix_msg *m = NULL;
        if (pass == 1) {
            if (nfd == 0)
                return 0;
            m = msg_new(nfd);
            if (m == NULL)
                return ERR(ENOMEM);
        }
        uint64_t at = 0;
        for (uint64_t off = 0; len - off >= sizeof(struct cmsghdr64);) {
            struct cmsghdr64 h;
            memcpy(&h, ctl + off, sizeof h);
            if (h.len < sizeof h || h.len > len - off) {
                if (m != NULL)
                    msg_free(m);
                return ERR(EINVAL);
            }
            if (h.level == SOL_SOCKET) {
                if (h.type == SCM_RIGHTS) {
                    uint64_t k = (h.len - sizeof h) / 4;
                    if (pass == 0) {
                        if (k > SCM_MAX_FD || nfd + k > SCM_MAX_FD)
                            return ERR(EINVAL);
                        nfd += k;
                    }
                    for (uint64_t i = 0; pass == 1 && i < k; i++) {
                        int32_t fd;
                        memcpy(&fd, ctl + off + sizeof h + 4 * i, sizeof fd);
                        struct file *pf = fd >= 0 ? fd_file((uint64_t)fd) : NULL;
                        uint64_t e = pf == NULL ? ERR(EBADF) : unix_is_sock(pf) ? ERR(ETOOMANYREFS) : 0;
                        if (e == 0 && flight_park(&m->cell[at], pf) != NULL)
                            panic("unix: a cell of a new message was taken");
                        if (e != 0) {
                            if (pf != NULL)
                                file_put(pf);
                            msg_free(m);
                            return e;
                        }
                        at++;
                    }
                } else if (h.type != SCM_CREDENTIALS || h.len != sizeof h + 12) {
                    if (m != NULL)
                        msg_free(m);
                    return ERR(EINVAL);
                }
            }
            uint64_t step = (h.len + 7) & ~UINT64_C(7);
            if (step > len - off)
                break;
            off += step;
        }
        if (pass == 1)
            c->out = m;
    }
    return 0;
}

/* recvmsg after its bytes: the files received are installed, as many
 * as the caller's control buffer has room for, the rest put and
 * MSG_CTRUNC set; the control message built in ctl. MSG_TRUNC for a
 * record longer than the call's buffers. */
static uint64_t unix_recv_ctl(struct file *f, uint8_t *ctl, uint64_t room, uint64_t *used)
{
    (void)f;
    struct sock_call *c = sock_call();
    struct unix_msg *m = c->in;
    uint64_t n = 0, len = 0;
    *used = 0;
    if (m != NULL) {
        uint64_t max = room >= sizeof(struct cmsghdr64) ? (room - sizeof(struct cmsghdr64)) / 4 : 0;
        struct fdtable *t = fd_table();
        if (max > m->nfiles)
            max = m->nfiles;
        if (t == NULL || ctl == NULL)
            max = 0;
        for (; n < max; n++) {
            struct file *pf = flight_take(&m->cell[n]);
            if (pf == NULL)
                break;
            uint64_t fd = fd_install(t, pf, (c->flags & MSG_CMSG_CLOEXEC) != 0, 0);
            if (IS_ERR(fd)) {
                file_put(pf);
                break;
            }
            int32_t v = (int32_t)fd;
            memcpy(ctl + sizeof(struct cmsghdr64) + 4 * n, &v, sizeof v);
        }
        if (n < m->nfiles)
            c->mflags |= MSG_CTRUNC;
        if (n != 0) {
            struct cmsghdr64 h = { sizeof h + 4 * n, SOL_SOCKET, SCM_RIGHTS };
            memcpy(ctl, &h, sizeof h);
            len = h.len;
            *used = (h.len + 7) & ~UINT64_C(7);
            if (*used > room)
                *used = room;
        }
        c->in = NULL;
        msg_free(m);                                 /* the cells not taken are put */
    }
    if (c->record != 0 && stage()->off < stage()->len)
        c->mflags |= MSG_TRUNC;
    return len;
}

/* The options, as measured on the reference kernel. */
static uint64_t unix_getsockopt(struct file *f, uint64_t level, uint64_t opt, uint8_t *val, uint64_t *len)
{
    struct unix_sock *s = f->priv;
    uint32_t v[3] = { 0, 0, 0 };
    *len = 4;
    if (level != SOL_SOCKET)
        return ERR(EOPNOTSUPP);
    switch (opt) {
    case SO_TYPE: v[0] = (uint32_t)s->pair->type; break;
    case SO_ERROR: v[0] = (uint32_t)__atomic_exchange_n(&s->err, 0, __ATOMIC_ACQ_REL); break;
    case SO_SNDBUF: case SO_RCVBUF: v[0] = UNIX_BUF_REPORTED; break;
    case SO_ACCEPTCONN: v[0] = (ld(&s->state) & US_LISTEN) != 0; break;
    case SO_PROTOCOL: v[0] = 0; break;
    case SO_DOMAIN: v[0] = AF_UNIX; break;
    case SO_PASSCRED: v[0] = (uint32_t)ld(&s->passcred); break;
    case SO_PEERCRED:                                /* with no peer, the reference kernel's 0, -1, -1 */
        if (connected(s)) {
            v[0] = (uint32_t)s->peerpid;
            v[1] = (uint32_t)s->peerids;
            v[2] = s->peerids >> 32;
        } else {
            v[1] = ~0u;
            v[2] = ~0u;
        }
        *len = 12;
        break;
    default: return ERR(ENOPROTOOPT);
    }
    memcpy(val, v, *len);
    return 0;
}

static uint64_t unix_setsockopt(struct file *f, uint64_t level, uint64_t opt, const uint8_t *val, uint64_t len)
{
    struct unix_sock *s = f->priv;
    int32_t v = 0;
    if (level != SOL_SOCKET)
        return ERR(EOPNOTSUPP);
    if (len >= sizeof v)
        memcpy(&v, val, sizeof v);
    switch (opt) {
    case SO_PASSCRED:
        if (len < sizeof v)
            return ERR(EINVAL);
        (void)__atomic_exchange_n(&s->passcred, v != 0, __ATOMIC_ACQ_REL);
        return 0;
    case SO_SNDBUF: case SO_RCVBUF:                  /* taken and not acted on: the bounds are the pipes' */
        return len < sizeof v ? ERR(EINVAL) : 0;
    default:
        return ERR(ENOPROTOOPT);
    }
}

static const struct sock_ops unix_sock_ops = {
    .shutdown = unix_shutdown, .getsockopt = unix_getsockopt, .setsockopt = unix_setsockopt,
    .send_check = unix_send_check, .recv_check = unix_recv_check, .send_ctl = unix_send_ctl,
    .send_empty = unix_send_empty, .recv_ctl = unix_recv_ctl, .call_end = unix_call_end,
    .bind = unix_bind, .getname = unix_getname, .connect = unix_connect, .listen = unix_listen,
    .accept = unix_accept,
};

static const struct file_ops unix_stream_ops = {
    .read = stream_read, .write = stream_write, .poll = sock_poll, .release = sock_release, .gen = sock_gen,
    .ioctl = sock_ioctl, .sock = &unix_sock_ops,
};
static const struct file_ops unix_rec_ops = {
    .read = rec_read, .write = rec_write, .poll = sock_poll, .release = sock_release, .gen = sock_gen,
    .msg_max = UNIX_MSG_MAX, .msg_toolong = ERR(EMSGSIZE), .ioctl = sock_ioctl, .sock = &unix_sock_ops,
};

bool unix_is_sock(struct file *f)
{
    return f->ops == &unix_stream_ops || f->ops == &unix_rec_ops;
}
