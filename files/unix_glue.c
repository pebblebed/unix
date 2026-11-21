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
 * Locks: the socket file's position lock around two words; the
 * pipes' own inside pipe.c. Nothing here sleeps but inside pipe_read
 * and pipe_write, with no lock of this file held. */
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
#include "threads/thread.h"
#include "threads/thread_prims.h"
#include "proc/proc.h"
#include "syscall/syscall.h"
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
    uint64_t refused;                   /* a datagram socket has answered ECONNREFUSED once; exchanged */
    uint64_t passcred;                  /* SO_PASSCRED as set */
};

struct unix_pair {
    uint64_t type;                      /* SOCK_STREAM, SOCK_DGRAM or SOCK_SEQPACKET */
    uint64_t refs;                      /* sockets not yet released; RMW */
    uint64_t pid;                       /* the maker's, for SO_PEERCRED */
    struct unix_sock s[2];
};

/* The socket calls' numbers (Linux's). */
#define AF_UNIX         1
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

_Static_assert(UNIX_QUEUE_MAX == PIPE_SIZE / 8, "a record pipe holds PIPE_SIZE / 8 records");
_Static_assert(8 <= PIPE_BUF && PIPE_SIZE % 8 == 0, "a record is written whole and the ring holds whole records");
_Static_assert(UNIX_MSG_MAX <= KMALLOC_MAX && SCM_MAX_FD * sizeof(struct file *) <= KMALLOC_MAX &&
               SOCK_CTL_MAX <= KMALLOC_MAX, "a message's bytes, its cells and a call's control each fit an allocation");

/* --- a call's state -------------------------------------------------- */

/* A record read's stage: the record's bytes for the call's chunks,
 * at the pack's start, valid while the call's state says a record
 * was taken (sock_sock_call()->record). */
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

/* pipe_free's walk of a record pipe that is freed with records in it
 * (files/pipe_alloc.c calls it with no other CPU on the pipe): each is
 * a message nobody will read. */
static void unix_drain(struct pipe *p)
{
    for (uint64_t off = 0; off + 8 <= p->len; off += 8) {
        struct unix_msg *m;
        uint8_t b[8];
        for (uint64_t i = 0; i < 8; i++)
            b[i] = p->ring[(p->head + off + i) % PIPE_SIZE];
        memcpy(&m, b, sizeof m);
        msg_free(m);
    }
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
    if (is_dgram(s) && ld(&s->peer->closed) != 0)
        return __atomic_exchange_n(&s->refused, 1, __ATOMIC_ACQ_REL) != 0 ? ERR(ENOTCONN) : ERR(ECONNREFUSED);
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

static uint64_t rec_read(struct file *f, void *buf, uint64_t k)
{
    struct unix_sock *s = f->priv;
    struct sock_call *c = sock_call();
    struct unix_stage *st = stage();
    if (c->began == 0) {
        struct unix_msg *m;
        struct pipe *p = pipe_of(s->rx);
        uint64_t r = pipe_read(p, &m, sizeof m, 1);
        if (r == ERR(EAGAIN)) {
            if ((ld(&s->shut) & SHUT_RCV) != 0)
                r = 0;
            else if (nonblock(f, c))
                return ERR(EAGAIN);
            else
                r = pipe_read(p, &m, sizeof m, 0);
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

/* One message of n bytes (0 for an empty one), with the call's files. */
static uint64_t rec_send(struct file *f, const void *buf, uint64_t n)
{
    struct unix_sock *s = f->priv;
    struct sock_call *c = sock_call();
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
    struct file *tx = tx_get(s, &s->tx);
    uint64_t w = tx != NULL ? pipe_write(pipe_of(tx), &m, sizeof m, nonblock(f, c), 0) : epipe(s, c);
    if (tx != NULL)
        file_put(tx);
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

static uint64_t sock_poll(struct file *f)
{
    struct unix_sock *s = f->priv;
    uint64_t ev = 0;
    uint64_t shut = ld(&s->shut);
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
 * notifies poll at every write, read and release, and the socket's
 * own count of its shutdowns and closes. Each only counts up. */
static uint64_t sock_gen(struct file *f)
{
    struct unix_sock *s = f->priv;
    return __atomic_load_n(&pipe_of(s->rx)->rseq, __ATOMIC_ACQUIRE) +
           __atomic_load_n(&pipe_of(s->keep_rd)->wseq, __ATOMIC_ACQUIRE) + ld(&s->gen);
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

/* The last reference to the socket's file is gone. The peer is told
 * first (its bits, its error), then what was sent here and never
 * received is freed, its files put, then the ends go, which wakes the
 * peer. A record a sender queues after this drain stays in its pipe
 * until that pipe is freed, at the sender's own release at the latest
 * (unix_drain). */
static void sock_release(struct file *f)
{
    struct unix_sock *s = f->priv;
    struct unix_sock *p = s->peer;
    bool conn = !is_dgram(s);
    bool unread = false;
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

/* A pair of type `type`: two files with one reference each, or an
 * error and nothing made. */
static uint64_t pair_make(uint64_t type, uint64_t nb, struct file **f0, struct file **f1)
{
    struct unix_pair *pr = kmalloc(sizeof *pr);
    if (pr == NULL)
        return ERR(ENOMEM);
    memset(pr, 0, sizeof *pr);
    pr->type = type;
    pr->refs = 2;
    struct proc *me = me_proc();
    pr->pid = me != NULL ? me->pid : 0;
    for (int i = 0; i < 2; i++) {
        pr->s[i].pair = pr;
        pr->s[i].peer = &pr->s[1 - i];
    }
    bool stream = type == SOCK_STREAM, dgram = type == SOCK_DGRAM;
    uint64_t r = direction(&pr->s[0], &pr->s[1], false, dgram);
    if (!IS_ERR(r))
        r = direction(&pr->s[1], &pr->s[0], false, dgram);
    if (!IS_ERR(r) && stream)
        r = direction(&pr->s[0], &pr->s[1], true, false);
    if (!IS_ERR(r) && stream)
        r = direction(&pr->s[1], &pr->s[0], true, false);
    struct file *f[2] = { NULL, NULL };
    if (!IS_ERR(r)) {
        const struct file_ops *ops = stream ? &unix_stream_ops : &unix_rec_ops;
        uint64_t fl = O_RDWR | nb | FILE_READ | FILE_WRITE | FILE_STREAM | (stream ? 0 : FILE_RECORD);
        f[0] = file_new(ops, fl, &pr->s[0]);
        f[1] = file_new(ops, fl, &pr->s[1]);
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
    pr->s[0].self = f[0];
    pr->s[1].self = f[1];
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

/* --- the family's operations (files/sock.h) ----------------------------- */

static uint64_t unix_shutdown(struct file *f, uint64_t how)
{
    struct unix_sock *s = f->priv, *p = s->peer;
    bool rd = how != 1, wr = how != 0, conn = !is_dgram(s);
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
 * seqpacket socket as the reference kernel ignores it, and not yet
 * taken by a datagram socket (cut 2: names). */
static uint64_t unix_send_check(struct file *f, uint64_t flags, bool has_name)
{
    struct unix_sock *s = f->priv;
    if (has_name && is_stream(s))
        return ERR(EISCONN);
    if (has_name && is_dgram(s))
        return ERR(EOPNOTSUPP);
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
    case SO_ACCEPTCONN: v[0] = 0; break;
    case SO_PROTOCOL: v[0] = 0; break;
    case SO_DOMAIN: v[0] = AF_UNIX; break;
    case SO_PASSCRED: v[0] = (uint32_t)ld(&s->passcred); break;
    case SO_PEERCRED: v[0] = (uint32_t)s->pair->pid; *len = 12; break;      /* uid and gid 0 */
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
};

static const struct file_ops unix_stream_ops = {
    .read = stream_read, .write = stream_write, .poll = sock_poll, .release = sock_release, .gen = sock_gen,
    .sock = &unix_sock_ops,
};
static const struct file_ops unix_rec_ops = {
    .read = rec_read, .write = rec_write, .poll = sock_poll, .release = sock_release, .gen = sock_gen,
    .msg_max = UNIX_MSG_MAX, .msg_toolong = ERR(EMSGSIZE), .sock = &unix_sock_ops,
};

bool unix_is_sock(struct file *f)
{
    return f->ops == &unix_stream_ops || f->ops == &unix_rec_ops;
}
