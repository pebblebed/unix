/* Copyright 2026 Pebblebed Management Company, LLC. */
/* /dev/fuse, character major FUSE_MAJOR minor FUSE_MINOR, and the
 * kernel's side of a FUSE request (files/INVARIANTS.md, "file_ops",
 * fuse; PLAN.md, u1c): the trusted half. The connection's words, its
 * waits and what a misbehaving daemon can do to them are the emitted
 * files/fuse.c (files/fuse.lean, with fuse_inv.lean's and
 * fuse_step.lean's theorems). This file is the connection's making
 * and its free, the file_ops table that calls the emitted operations,
 * a request's bytes between its sender, the daemon's reader and the
 * daemon's writer (the four fuse_slot_* functions of fuse_prims.h),
 * the checks of a reply's header, and the boot's selftest. Trusted C
 * (arch/x86_64/INVARIANTS.md).
 *
 * One request a read, one reply a write. The file layer moves a
 * call's bytes in chunks of at most SYS_WRITE_MAX (files/rw.lean), so
 * a read's first chunk in a call takes a request into the thread's
 * stage (the exec buffer's pack, as the frame descriptor's:
 * files/netdev_glue.c), which that call's later chunks continue and,
 * once it is out, answer 0. After INIT a reader needs at least
 * FUSE_MIN_READ_BUFFER bytes and room for both WRITE headers plus
 * the advertised max_write. The stage holds the inline bytes and
 * references to any WRITE frames until syscall return. The room
 * is read from the thread's saved
 * user frame, read(2)'s third argument or the sum of readv(2)'s
 * iovecs, those read again from user memory by the file layer's chunk
 * copy. A daemon that changes its iovecs between that sum and the
 * dispatcher's own read of them can only cut its own request short.
 *
 * The file layer gathers one whole reply up to FUSE_REPLY_MAX.
 * Plain write uses record_begin and record_end above PIPE_BUF.
 * The writev gather uses frames above RECORD_SCRATCH. A longer
 * record is refused with EINVAL before the request is claimed.
 * Either way the reply reaches the connection as a struct record_msg
 * (files/vfs.h), which the emitted fuse_reply passes through to
 * fuse_slot_in as its `buf`. */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "files/vfs.h"
#include "files/fuse.h"
#include "files/fuse_reply.h"
#include "files/fdcall_prims.h"
#include "files/fuse_prims.h"
#include "files/pipe_prims.h"
#include "arch/x86_64/boot/layout.h"
#include "arch/x86_64/hal/trap.h"
#include "arch/x86_64/hal/user.h"
#include "devices/console/console.h"
#include "memory_management/page_alloc/frame.h"
#include "memory_management/slab_alloc/slab.h"
#include "proc/proc.h"
#include "scheduler/sched.h"
#include "syscall/dispatch_prims.h"
#include "syscall/syscall.h"
#include "threads/thread.h"
#include "scheduler/ccb.h"
#include "threads/thread_prims.h"
#include "time/callout.h"
#include "lib/string.h"
#include "lib/panic.h"

uint64_t fuse_test_enabled;
/* The selftest's dying thread: a kernel thread has no group to die
 * with. Read by fuse_fatal alone. */
static struct thread *fuse_test_dying;

/* --- The thread's stage ---------------------------------------------- */

/* The request a read in progress has taken, in the exec buffer's
 * pack. The serial identifies subsequent chunks. The pin count
 * lives on the thread so cleanup can skip the pack on other reads. */
struct fuse_stage {
    uint64_t len;
    uint64_t off;
    uint64_t head, skip;
    uint8_t bytes[FUSE_INLINE_MAX];
    struct frame *pages[8];
};
_Static_assert(sizeof(struct fuse_stage) <= sizeof ((struct exec_buf *)0)->pack,
               "a request's stage fits the exec buffer's pack");
_Static_assert(sizeof(struct fuse_in_header) + FUSE_ARG_MAX == FUSE_INLINE_MAX,
               "a request is its header and its argument");
_Static_assert(FUSE_INLINE_MAX <= FUSE_MIN_READ_BUFFER,
               "inline bytes fit the smallest buffer a read may bring");
_Static_assert(FUSE_REPLY_MAX <= RECORD_MSG_MAX, "a reply fits the writev gather");
_Static_assert(FUSE_REPLY_MAX > RECORD_SCRATCH, "a long reply is staged in frames (write_msg)");

#define FUSE_STAGE_PAGES (sizeof ((struct fuse_stage *)0)->pages / sizeof(struct frame *))
_Static_assert(RECORD_PART == FRAME_SIZE && FUSE_STAGE_PAGES * FRAME_SIZE >= FUSE_IO_MAX,
               "a daemon can pin every page of one write batch");
_Static_assert(FUSE_STAGE_PAGES <= UINT8_MAX, "the thread can count every pin");

static struct fuse_stage *stage(void)
{
    return (struct fuse_stage *)thread_self()->exec->pack;
}

/* A short buffer after fuse_take can leave pins even though the
 * read returned EINVAL before setting stage_serial. */
void fuse_read_done(void)
{
    struct thread *t = thread_self();
    if (!t->fuse_npages)
        return;
    struct fuse_stage *st = stage();
    while (t->fuse_npages)
        frame_drop(st->pages[--t->fuse_npages]);
}

/* --- What the emitted code calls (fuse_prims.h) ---------------------- */

bool fuse_exit_write(void)
{
    return thread_self()->fuse_exit_until != 0;
}

uint64_t fuse_fatal(void)
{
    struct thread *t = thread_self();
    if (__atomic_load_n(&fuse_test_dying, __ATOMIC_ACQUIRE) == t)
        return 1;
    struct proc *p = t->proc;
    if (p == NULL)
        return 0;
    /* The last SYS_exit need not have set group_exit. Off the group
     * (proc_thread_exit cleared space), it can no longer be kicked,
     * so only bounded final writeback can wait for a daemon. */
    if (t->fuse_exit_until)
        return __atomic_load_n(&ccb[0].ticks, __ATOMIC_RELAXED) >= t->fuse_exit_until;
    if (t->space == NULL)
        return 1;
    return __atomic_load_n(&p->pending, __ATOMIC_ACQUIRE) != 0 ||
           __atomic_load_n(&p->group_exit, __ATOMIC_ACQUIRE) != 0 ||
           __atomic_load_n(&p->exec_pending, __ATOMIC_ACQUIRE) != 0;
}

void fuse_pause(void)
{
    sleep_ticks(1);
}

void fuse_slot_fill(struct fuse_conn *c, uint64_t i, uint64_t uq, struct fuse_req *q)
{
    struct fuse_slot *s = fuse_slot_at(c, i);
    struct proc *p = thread_self()->proc;
    s->unique = uq;
    s->nodeid = q->nodeid;
    s->opcode = q->opcode;
    s->effective = cred_effective();
    s->pid = p != NULL ? (uint32_t)p->pid : 0;
    s->arglen = q->arglen;
    if (q->noreply) {                   /* the sender will not wait: its bytes are kept here */
        memcpy(s->keep, q->arg, q->arglen);
        s->arg = s->keep;
        s->reply = NULL;
        s->cap = 0;
    } else {
        s->payload = q->payload;
        s->taken = &q->taken;
        s->arg = q->arg;
        s->reply = q->reply;
        s->cap = q->cap;
    }
    s->rlen = 0;
    s->err = 0;
}

void fuse_slot_out(struct fuse_conn *c, uint64_t i)
{
    struct fuse_slot *s = fuse_slot_at(c, i);
    struct fuse_stage *st = stage();
    struct fuse_in_header h = {
        .len = (uint32_t)(sizeof h + s->arglen), .opcode = s->opcode, .unique = s->unique,
        .nodeid = s->nodeid, .uid = (uint32_t)s->effective, .gid = s->effective >> 32, .pid = s->pid,
    };
    st->head = h.len;
    /* READ owns the slot and the sender cannot return before SENT,
     * so its request is still there to write. From here the daemon
     * has the request, even if the sender then takes it back. */
    if (s->arg != s->keep)
        *s->taken = 1;
    /* Pin the slice before SENT allows the sender to return, even
     * on a fatal signal or early reply. */
    if (s->arg != s->keep && s->payload.len) {
        const struct fuse_payload *p = &s->payload;
        struct thread *t = thread_self();
        st->skip = p->off % FRAME_SIZE;
        for (uint64_t j = p->off / FRAME_SIZE; j * FRAME_SIZE < p->off + p->len; j++) {
            struct frame *fr = frame_of_virt(p->msg->part[j]);
            frame_share(fr);
            st->pages[t->fuse_npages++] = fr;
        }
        h.len += p->len;
    }
    memcpy(st->bytes, &h, sizeof h);
    memcpy(st->bytes + sizeof h, s->arg, s->arglen);
    st->len = h.len;
    st->off = 0;
}

uint64_t fuse_slot_in(struct fuse_conn *c, uint64_t i, const void *buf, uint64_t len)
{
    struct fuse_slot *s = fuse_slot_at(c, i);
    const struct record_msg *m = buf;
    struct fuse_out_header h;
    if (len != m->n)
        panic("fuse_slot_in: %lu bytes of a reply of %lu", len, m->n);
    record_msg_copy(&h, m, 0, sizeof h);
    uint64_t body = len - sizeof h;
    if ((h.error != 0 && body != 0) || body > s->cap) {
        s->rlen = 0;
        s->err = EIO;                   /* the sender's answer; the daemon's is EINVAL, as Linux's */
        return ERR(EINVAL);
    }
    if (body != 0)
        record_msg_copy(s->reply, m, sizeof h, body);
    /* Publish before the daemon can issue its next read, even if
     * the mount thread has yet to run after its INIT wait. */
    if (s->opcode == FUSE_INIT && s->nodeid == 0 && body == FUSE_INIT_OUT_SIZE) {
        struct fuse_rinit ri;
        if (fuse_reply_init(s->reply, body, &ri) == 0)
            __atomic_store_n(&c->max_write, ri.max_write, __ATOMIC_RELEASE);
    }
    s->rlen = body;
    s->err = (uint64_t)(-(int64_t)h.error);
    return len;
}

uint64_t fuse_slot_result(struct fuse_conn *c, uint64_t i, struct fuse_req *q)
{
    struct fuse_slot *s = fuse_slot_at(c, i);
    q->rlen = s->rlen;
    return s->err != 0 ? ERR((uint64_t)s->err) : 0;
}

/* --- The connection --------------------------------------------------- */

_Static_assert(sizeof(struct fuse_conn) <= KMALLOC_MAX && FUSE_SLOT_BLK * sizeof(struct fuse_slot) <= KMALLOC_MAX,
               "a connection is five objects of the slab");

static void conn_free(struct fuse_conn *c)
{
    for (uint64_t b = 0; b < FUSE_REQ_MAX / FUSE_SLOT_BLK; b++)
        if (c->blk[b] != NULL)
            kfree(c->blk[b]);
    kfree(c);
}

static struct fuse_conn *conn_new(void)
{
    struct fuse_conn *c = kmalloc(sizeof *c);
    if (c == NULL)
        return NULL;
    memset(c, 0, sizeof *c);
    for (uint64_t b = 0; b < FUSE_REQ_MAX / FUSE_SLOT_BLK; b++) {
        c->blk[b] = kmalloc(FUSE_SLOT_BLK * sizeof(struct fuse_slot));
        if (c->blk[b] == NULL) {
            conn_free(c);
            return NULL;
        }
        memset(c->blk[b], 0, FUSE_SLOT_BLK * sizeof(struct fuse_slot));
    }
    c->refs = 1;
    return c;
}

struct fuse_conn *fuse_conn_get(struct fuse_conn *c)
{
    (void)__atomic_fetch_add(&c->refs, 1, __ATOMIC_ACQ_REL);
    return c;
}

void fuse_conn_put(struct fuse_conn *c)
{
    if (__atomic_fetch_sub(&c->refs, 1, __ATOMIC_ACQ_REL) == 1)
        conn_free(c);
}

uint64_t fuse_conn_dead(struct fuse_conn *c)
{
    return __atomic_load_n(&c->abort, __ATOMIC_ACQUIRE) != 0;
}

uint64_t fuse_request(struct fuse_conn *c, struct fuse_req *q)
{
    if (q->arglen > FUSE_ARG_MAX || q->cap > FUSE_REPLY_MAX - sizeof(struct fuse_out_header))
        return ERR(EINVAL);
    const struct fuse_payload *p = &q->payload;
    if (p->len && (q->opcode != FUSE_WRITE || q->arglen != FUSE_WRITE_HEADER ||
                   !p->msg || p->msg->n > FUSE_IO_MAX || p->off > p->msg->n || p->len > p->msg->n - p->off))
        return ERR(EINVAL);
    q->noreply = 0;
    q->rlen = 0;
    q->taken = 0;
    return fuse_send(c, q, 0);
}

uint64_t fuse_request_noreply(struct fuse_conn *c, struct fuse_req *q)
{
    if (q->arglen > FUSE_NOREPLY_MAX || q->payload.len)
        return ERR(EINVAL);
    q->noreply = 1;
    return fuse_send(c, q, 1);
}

/* One whole reply, m's n bytes, in kernel memory: Linux's checks in
 * Linux's order (fs/fuse/dev.c, fuse_dev_do_write), then the claim of
 * the request it names. A notification (unique 0) is refused: none
 * is taken. */
static uint64_t dev_write(struct fuse_conn *c, const struct record_msg *m)
{
    struct fuse_out_header h;
    uint64_t n = m->n;
    if (__atomic_load_n(&c->mounted, __ATOMIC_ACQUIRE) == 0)
        return ERR(EPERM);
    if (n < sizeof h)
        return ERR(EINVAL);
    if (n > FUSE_REPLY_MAX)
        panic("fuse dev_write: %lu bytes", n);
    record_msg_copy(&h, m, 0, sizeof h);
    if (h.len != n || h.unique == 0 || h.error <= -512 || h.error > 0)
        return ERR(EINVAL);
    return fuse_reply(c, h.unique, m, n);
}

/* --- The descriptor ---------------------------------------------------- */

/* The bytes the calling read(2) or readv(2) has room for, or an
 * error. */
uint64_t fuse_call_room(void)
{
    struct thread *t = thread_self();
    struct trap_frame *f = user_frame(t);
    uint64_t nr = t->sys_nr - 1;
    if (nr == SYS_read)
        return f->rdx;
    if (nr != SYS_readv)
        return ERR(EINVAL);
    return fuse_iov_room(f->rsi, f->rdx);
}

/* readv and UDP recvmsg share the same bounded iovec layout. */
uint64_t fuse_iov_room(uint64_t p, uint64_t cnt)
{
    struct thread *t = thread_self();
    uint64_t sum = 0;
    if (cnt > WRITEV_IOV_MAX)
        return ERR(EINVAL);
    if (cnt == 0)
        return 0;
    if (p >= USER_TOP || 16 * cnt > USER_TOP - p || vfs_copy_in_chunk(p, 16 * cnt) != 0)
        return ERR(EFAULT);
    for (uint64_t j = 0; j < cnt; j++) {
        uint64_t len;
        memcpy(&len, t->exec->chunk + 16 * j + 8, sizeof len);
        sum = len > UINT64_MAX / 2 - sum ? UINT64_MAX / 2 : sum + len;
    }
    return sum;
}
_Static_assert(16 * WRITEV_IOV_MAX <= SYS_WRITE_MAX, "readv's iovecs fit one chunk");

uint64_t fuse_dev_read(struct fuse_conn *c, uint64_t nb, void *buf, uint64_t n)
{
    struct thread *t = thread_self();
    struct fuse_stage *st = stage();
    if (t->sock_serial == t->sys_serial)
        return 0;                     /* a socket already used the pack in this readv */
    if (t->stage_serial != t->sys_serial) {         /* the call's first chunk: take a request */
        if (__atomic_load_n(&c->mounted, __ATOMIC_ACQUIRE) == 0)
            return ERR(EPERM);
        uint64_t room = fuse_call_room();
        if (IS_ERR(room))
            return room;
        uint64_t max = __atomic_load_n(&c->max_write, __ATOMIC_ACQUIRE);
        if (room < FUSE_MIN_READ_BUFFER || room < sizeof(struct fuse_in_header) + FUSE_WRITE_HEADER + max)
            return ERR(EINVAL);
        uint64_t r = fuse_take(c, nb);
        if (r == 0)
            return ERR(EAGAIN);
        if (IS_ERR(r))
            return r;
        if (room < st->len) {
            /* A second reader already asleep before INIT can miss
             * the new minimum. Fail that request as Linux does. */
            struct fuse_in_header h;
            memcpy(&h, st->bytes, sizeof h);
            struct fuse_out_header out = { .len = sizeof out, .unique = h.unique, .error = -EIO };
            struct record_msg m = { .n = sizeof out, .part = { (const uint8_t *)&out } };
            (void)dev_write(c, &m);
            return ERR(EINVAL);
        }
        t->stage_serial = t->sys_serial;
        t->fuse_stage = true;
    } else if (!t->fuse_stage) {
        return 0;                     /* fd replaced between readv elements */
    }
    uint64_t m = st->len - st->off;
    if (m > n)
        m = n;
    uint64_t copied = 0;
    if (st->off < st->head) {
        copied = st->head - st->off;
        if (copied > m)
            copied = m;
        memcpy(buf, st->bytes + st->off, copied);
    }
    while (copied < m) {
        uint64_t p = st->skip + st->off + copied - st->head;
        uint64_t k = FRAME_SIZE - p % FRAME_SIZE;
        if (k > m - copied)
            k = m - copied;
        const uint8_t *page = frame_virt(st->pages[p / FRAME_SIZE]);
        memcpy((uint8_t *)buf + copied, page + p % FRAME_SIZE, k);
        copied += k;
    }
    st->off += m;
    return m;                                       /* 0 once the request is out: the call ends */
}

/* A file starts unbound. Mount and CLONE compete for one publication.
 * The winner owns one device count and reference until release, so
 * any caller holding the file may use this pointer across a wait. */
static struct fuse_conn *bound(struct file *f)
{
    return __atomic_load_n(&f->priv, __ATOMIC_ACQUIRE);
}

static bool publish(struct file *f, struct fuse_conn *c)
{
    void *empty = NULL;
    return __atomic_compare_exchange_n(&f->priv, &empty, c, false, __ATOMIC_RELEASE, __ATOMIC_RELAXED);
}

static uint64_t read_op(struct file *f, void *buf, uint64_t n)
{
    struct fuse_conn *c = bound(f);
    return c == NULL ? ERR(EPERM) : fuse_dev_read(c, f->flags & O_NONBLOCK, buf, n);
}

/* A piece of write(2) (at most PIPE_BUF), or a writev gathered into
 * the scratch stage (at most RECORD_SCRATCH): one part. */
static uint64_t write_op(struct file *f, const void *buf, uint64_t n)
{
    _Static_assert(PIPE_BUF <= RECORD_PART && RECORD_SCRATCH <= RECORD_PART, "one part");
    struct record_msg m = { .n = n, .part = { buf } };
    struct fuse_conn *c = bound(f);
    return c == NULL ? ERR(EPERM) : dev_write(c, &m);
}

/* A write or writev gathered into frames, up to FUSE_REPLY_MAX. */
static uint64_t write_msg_op(struct file *f, const struct record_msg *m)
{
    /* The boot ioctl exercises a one-page device limit. Reject a
     * larger record before claiming the request so it can be retried. */
    struct fuse_conn *c = bound(f);
    if (c == NULL)
        return ERR(EPERM);
    if (m->n > sizeof(struct fuse_out_header) + FRAME_SIZE &&
        __atomic_load_n(&c->test_page, __ATOMIC_ACQUIRE))
        return ERR(EINVAL);
    return dev_write(c, m);
}

static uint64_t poll_op(struct file *f)
{
    struct fuse_conn *c = bound(f);
    return c == NULL ? POLLERR : fuse_poll(c);
}

/* The event generation (file_ops' gen): the readers' wait word,
 * counted up before poll is notified after every request queued and
 * at the abort. */
static uint64_t gen_op(struct file *f)
{
    struct fuse_conn *c = bound(f);
    return c == NULL ? 0 : __atomic_load_n(&c->rseq, __ATOMIC_ACQUIRE);
}

static uint64_t lseek_op(struct file *f, uint64_t off, uint64_t whence)
{
    (void)f; (void)off; (void)whence;
    return ERR(ESPIPE);
}

static void test_sender(void *arg);
static void test_sender_io(void *arg);

static const struct file_ops fuse_ops;

static uint64_t clone_device(struct file *f, uint64_t arg, void *buf)
{
    uint32_t fd;
    if (arg > USER_TOP - sizeof fd || copy_in_scratch(arg, sizeof fd) != 0)
        return ERR(EFAULT);
    memcpy(&fd, buf, sizeof fd);
    struct file *src = fd_file(fd);
    if (src == NULL)
        return ERR(EINVAL);
    struct fuse_conn *c = src->ops == &fuse_ops ? bound(src) : NULL;
    uint64_t r = ERR(EINVAL);
    if (c != NULL) {
        /* src pins a device until after publication or rollback. */
        fuse_conn_get(c);
        __atomic_fetch_add(&c->devices, 1, __ATOMIC_ACQ_REL);
        if (publish(f, c))
            r = 0;
        else {
            __atomic_fetch_sub(&c->devices, 1, __ATOMIC_ACQ_REL);
            fuse_conn_put(c);
        }
    }
    file_put(src);
    return r;
}

static uint64_t ioctl_op(struct file *f, uint64_t req, uint64_t arg, void *buf)
{
    if ((uint32_t)req == FUSE_DEV_IOC_CLONE)
        return clone_device(f, arg, buf);
    if (!fuse_test_enabled || req != FUSE_DEV_IOC_SELFTEST)
        return ERR(ENOTTY);
    struct fuse_conn *c = bound(f);
    if (c == NULL)
        return ERR(EPERM);
    if (arg == 2 || arg == 3) {
        fuse_conn_get(c);
        if (thread_create_try("fusereq", arg == 2 ? test_sender : test_sender_io, c, 1) == THREAD_NONE) {
            fuse_conn_put(c);
            return ERR(ENOMEM);
        }
        return 0;
    }
    return ERR(EINVAL);
}

static void release_op(struct file *f)
{
    struct fuse_conn *c = bound(f);
    if (c == NULL)
        return;
    if (__atomic_fetch_sub(&c->devices, 1, __ATOMIC_ACQ_REL) == 1)
        fuse_abort(c);
    fuse_conn_put(c);
}

static const struct file_ops fuse_ops = {
    .read = read_op, .write = write_op, .lseek = lseek_op, .ioctl = ioctl_op, .poll = poll_op,
    .release = release_op, .gen = gen_op,
    .msg_max = FUSE_REPLY_MAX, .msg_toolong = ERR(EINVAL),     /* Linux's answer to a reply too long */
    .gather_write = true, .write_msg = write_msg_op,
};

/* Defer allocation until mount. A clone needs no private slots. */
uint64_t fusedev_open(struct file *f)
{
    f->priv = NULL;
    f->flags |= FILE_RECORD;
    f->ops = &fuse_ops;
    return 0;
}

/* /dev/netsock's (files/sock_glue.c): a connection of its own, and a
 * whole reply handed to it. */
struct fuse_conn *fuse_conn_new(void) { return conn_new(); }
uint64_t fuse_dev_write(struct fuse_conn *c, const struct record_msg *m) { return dev_write(c, m); }

uint64_t fuse_file_mount(struct file *f, uint64_t busy, struct fuse_conn **out)
{
    if (f->ops != &fuse_ops)
        return ERR(EINVAL);
    if (busy)
        return ERR(EBUSY);
    struct fuse_conn *c = bound(f);
    if (c == NULL) {
        c = conn_new();
        if (c == NULL)
            return ERR(ENOMEM);
        c->devices = 1;
        (void)fuse_mount(c);
        if (publish(f, c)) {
            *out = fuse_conn_get(c);
            return 0;
        }
        fuse_conn_put(c);
        c = bound(f);
    }
    return fuse_conn_dead(c) ? ERR(ENOTCONN) : ERR(EINVAL);
}

/* --- The selftests ------------------------------------------------------ */

#define ST_ECHO   0x7001                /* the daemon answers with the argument */
#define ST_HOLD   0x7002                /* it holds two and answers the second first */
#define ST_NEVER  0x7003                /* it reads and never answers */
#define ST_LARGE  0x7005                /* a full record, including the final partial frame */
#define ST_FORGET 0x7004                /* no reply expected */
/* A step of the selftest that takes longer has failed, with a panic
 * that names it: fewer ticks than test/boot gives a case (its
 * `deadline`), so the name is on the serial port before the case is
 * abandoned. */
#define ST_TICKS  1000

/* The boot test's request from a kernel thread to the daemon that is
 * user/t_fusedev.c (FUSE_DEV_IOC_SELFTEST, arg 2). */
static void test_sender(void *arg)
{
    struct fuse_conn *c = arg;
    static const char msg[] = "hello fuse";
    char reply[64];
    struct fuse_req q = { .opcode = ST_ECHO, .nodeid = 7, .arg = msg, .arglen = 10,
                          .reply = reply, .cap = sizeof reply };
    uint64_t r = fuse_request(c, &q);
    if (r == 0)
        printk("fuse selftest: user answered: error 0, %lu bytes, echo %s\n", q.rlen,
               q.rlen == 10 && memcmp(reply, msg, 10) == 0 ? "ok" : "differs");
    else
        printk("fuse selftest: user answered: error %lu\n", (uint64_t)-r);
    fuse_conn_put(c);
}

/* The same with room for one page: the daemon answers with
 * the whole page, byte i being (7 * i + 3) mod 256 (the judge of the
 * gathered reply, user/t_fusedev.c). One at a time. */
static uint8_t test_page[FRAME_SIZE];

static void test_sender_io(void *arg)
{
    struct fuse_conn *c = arg;
    static const char msg[] = "hello fuse";
    memset(test_page, 0, sizeof test_page);
    struct fuse_req q = { .opcode = ST_ECHO, .nodeid = 7, .arg = msg, .arglen = 10,
                          .reply = test_page, .cap = sizeof test_page };
    __atomic_store_n(&c->test_page, 1, __ATOMIC_RELEASE);
    uint64_t r = fuse_request(c, &q);
    __atomic_store_n(&c->test_page, 0, __ATOMIC_RELEASE);
    if (r == 0) {
        bool same = true;
        for (uint64_t i = 0; i < q.rlen; i++)
            same = same && test_page[i] == (uint8_t)(7 * i + 3);
        printk("fuse selftest: user answered: error 0, %lu bytes, the page %s\n", q.rlen,
               same ? "exact" : "differs");
    } else {
        printk("fuse selftest: user answered: error %lu\n", (uint64_t)-r);
    }
    fuse_conn_put(c);
}

static struct {
    struct fuse_conn *c;
    uint64_t pause;                     /* the daemon takes nothing while set */
    uint64_t paused;
    uint64_t echoed, last_echo;         /* ST_ECHO requests answered; the last one's unique */
    uint64_t nheld;
    uint64_t held_uq[2];
    uint64_t held_arg[2];
    uint64_t out_of_order;              /* pairs answered second first */
    uint64_t nnever;
    uint64_t never_uq[4];
    uint64_t nforget, forget_uq;
    uint64_t daemon_done;
    /* a sender thread's request and what it got */
    struct {
        uint64_t op, arg, done, r, rlen, got;
        struct thread *t;
    } s[4];
} st_;

static void st_wait(const uint64_t *word, uint64_t atleast, const char *what)
{
    for (uint64_t i = 0; i < ST_TICKS; i++) {
        if (__atomic_load_n(word, __ATOMIC_ACQUIRE) >= atleast)
            return;
        sleep_ticks(1);
    }
    panic("fuse selftest: timed out waiting for %s", what);
}

/* A reply of error `err` (0 or a negative errno) and n bytes. */
static uint64_t st_reply(uint64_t uq, int32_t err, const void *body, uint64_t n)
{
    uint8_t buf[sizeof(struct fuse_out_header) + 16];
    struct fuse_out_header h = { .len = (uint32_t)(sizeof h + n), .error = err, .unique = uq };
    if (n > 16)
        panic("fuse selftest: a reply of %lu bytes", n);
    memcpy(buf, &h, sizeof h);
    memcpy(buf + sizeof h, body, n);
    struct record_msg m = { .n = sizeof h + n, .part = { buf } };
    return dev_write(st_.c, &m);
}

static void st_daemon(void *arg)
{
    (void)arg;
    for (;;) {
        while (__atomic_load_n(&st_.pause, __ATOMIC_ACQUIRE) != 0) {
            __atomic_store_n(&st_.paused, 1, __ATOMIC_RELEASE);
            sleep_ticks(1);
        }
        __atomic_store_n(&st_.paused, 0, __ATOMIC_RELEASE);
        uint64_t r = fuse_take(st_.c, 0);
        if (r == ERR(ENODEV))
            break;
        if (r != 1)
            panic("fuse selftest: the daemon's take answered %lx", r);
        struct fuse_stage *sg = stage();
        struct fuse_in_header h;
        uint64_t a = 0;
        memcpy(&h, sg->bytes, sizeof h);
        if (h.len != sg->len || h.len < sizeof h || h.len > sizeof h + 8 || h.unique == 0 || h.nodeid != 1)
            panic("fuse selftest: a request of %u bytes, unique %lx", h.len, h.unique);
        memcpy(&a, sg->bytes + sizeof h, h.len - sizeof h);
        switch (h.opcode) {
        case ST_ECHO:
            if (st_reply(h.unique, 0, &a, 8) != sizeof(struct fuse_out_header) + 8)
                panic("fuse selftest: an echo's reply refused");
            __atomic_store_n(&st_.last_echo, h.unique, __ATOMIC_RELEASE);
            (void)__atomic_fetch_add(&st_.echoed, 1, __ATOMIC_ACQ_REL);
            break;
        case ST_LARGE: {
            static uint8_t first[RECORD_PART], rest[RECORD_PART];
            struct fuse_out_header out = { .len = FUSE_REPLY_MAX, .unique = h.unique };
            struct record_msg m = { .n = out.len, .part = { first } };
            memcpy(first, &out, sizeof out);
            memset(first + sizeof out, 0x53, sizeof first - sizeof out);
            memset(rest, 0xa7, sizeof rest);
            for (uint64_t i = 1; i * RECORD_PART < m.n; i++)
                m.part[i] = rest;
            if (dev_write(st_.c, &m) != m.n)
                panic("fuse selftest: maximum reply refused");
            break;
        }
        case ST_HOLD:
            st_.held_uq[st_.nheld] = h.unique;
            st_.held_arg[st_.nheld] = a;
            if (++st_.nheld == 2) {     /* the second read is answered first */
                st_.nheld = 0;
                if (st_reply(st_.held_uq[1], 0, &st_.held_arg[1], 8) != 24 ||
                    st_reply(st_.held_uq[0], 0, &st_.held_arg[0], 8) != 24)
                    panic("fuse selftest: a held reply refused");
                (void)__atomic_fetch_add(&st_.out_of_order, 1, __ATOMIC_ACQ_REL);
            }
            break;
        case ST_NEVER:
            st_.never_uq[__atomic_load_n(&st_.nnever, __ATOMIC_ACQUIRE) % 4] = h.unique;
            (void)__atomic_fetch_add(&st_.nnever, 1, __ATOMIC_ACQ_REL);
            break;
        case ST_FORGET:
            st_.forget_uq = h.unique;
            (void)__atomic_fetch_add(&st_.nforget, 1, __ATOMIC_ACQ_REL);
            break;
        default:
            panic("fuse selftest: opcode %u", h.opcode);
        }
    }
    __atomic_store_n(&st_.daemon_done, 1, __ATOMIC_RELEASE);
}

static void st_sender(void *arg)
{
    uint64_t k = (uint64_t)arg;
    uint64_t reply = 0;
    struct fuse_req q = { .opcode = (uint32_t)st_.s[k].op, .nodeid = 1, .arg = &st_.s[k].arg, .arglen = 8,
                          .reply = &reply, .cap = 8 };
    __atomic_store_n(&st_.s[k].t, thread_self(), __ATOMIC_RELEASE);
    st_.s[k].r = fuse_request(st_.c, &q);
    st_.s[k].rlen = q.rlen;
    st_.s[k].got = reply;
    __atomic_store_n(&st_.s[k].done, 1, __ATOMIC_RELEASE);
}

static void st_start(uint64_t k, uint64_t op, uint64_t arg)
{
    st_.s[k].op = op;
    st_.s[k].arg = arg;
    st_.s[k].t = NULL;
    __atomic_store_n(&st_.s[k].done, 0, __ATOMIC_RELEASE);
    thread_create("fusesend", st_sender, (void *)k, 1);
}

static uint64_t st_echo(uint64_t arg)
{
    uint64_t reply = 0;
    struct fuse_req q = { .opcode = ST_ECHO, .nodeid = 1, .arg = &arg, .arglen = 8, .reply = &reply, .cap = 8 };
    uint64_t r = fuse_request(st_.c, &q);
    if (r != 0 || q.rlen != 8 || reply != arg)
        panic("fuse selftest: an echo answered %lx, %lu bytes, %lx for %lx", r, q.rlen, reply, arg);
    return reply;
}

/* A sender made to die (fuse_fatal says so of it; the kick is a fatal
 * signal's) leaves with EINTR. */
static void st_kill(uint64_t k)
{
    st_wait((const uint64_t *)&st_.s[k].t, 1, "a sender to start");
    __atomic_store_n(&fuse_test_dying, st_.s[k].t, __ATOMIC_RELEASE);
    for (uint64_t i = 0; i < ST_TICKS && __atomic_load_n(&st_.s[k].done, __ATOMIC_ACQUIRE) == 0; i++) {
        sleepq_kick(st_.s[k].t, SLEEPQ_INTR);
        sleep_ticks(1);
    }
    st_wait(&st_.s[k].done, 1, "a dying sender to leave");
    __atomic_store_n(&fuse_test_dying, NULL, __ATOMIC_RELEASE);
    if (st_.s[k].r != ERR(EINTR))
        panic("fuse selftest: a dying sender answered %lx", st_.s[k].r);
}

void fuse_selftest(void)
{
    uint64_t one = 1;
    struct fuse_conn *c = conn_new();
    if (c == NULL)
        panic("fuse selftest: no memory");
    memset(&st_, 0, sizeof st_);
    st_.c = c;

    /* Before the mount the descriptor's two calls are refused. */
    if (fuse_take(c, 1) != ERR(EPERM) || st_reply(1024, 0, &one, 8) != ERR(EPERM) || fuse_poll(c) != POLLERR)
        panic("fuse selftest: an unmounted connection");
    if (fuse_mount(c) != 0 || fuse_mount(c) != 1)
        panic("fuse selftest: the mount");
    if (fuse_take(c, 1) != 0 || fuse_poll(c) != POLLOUT)
        panic("fuse selftest: an idle connection");
    thread_create("fusedaemon", st_daemon, NULL, 1);

    /* A request and its reply; then a second reply to it, and a reply
     * to an id that was never drawn. */
    st_echo(0x1111);
    st_wait(&st_.echoed, 1, "the echo");
    if (st_reply(st_.last_echo, 0, &one, 8) != ERR(ENOENT) || st_reply(977 * FUSE_UNIQ_STEP, 0, &one, 8) != ERR(ENOENT))
        panic("fuse selftest: a second reply or an unknown id was taken");
    printk("fuse selftest: a request and its reply ok\n");

    /* Exercise the largest successful copy independently of rw.c's
     * chunk size and the one-page boot ioctl. */
    static uint8_t large[FUSE_IO_MAX];
    struct fuse_req big = { .opcode = ST_LARGE, .nodeid = 1, .arg = &one, .arglen = 8,
                            .reply = large, .cap = sizeof large };
    if (fuse_request(c, &big) != 0 || big.rlen != sizeof large)
        panic("fuse selftest: maximum reply missing");
    for (uint64_t i = 0; i < sizeof large; i++)
        if (large[i] != (i + sizeof(struct fuse_out_header) < RECORD_PART ? 0x53 : 0xa7))
            panic("fuse selftest: maximum reply differs at %lu", i);

    /* Two requests answered in the other order: each sender gets its
     * own bytes. */
    st_start(0, ST_HOLD, 0xAAAA);
    st_start(1, ST_HOLD, 0xBBBB);
    st_wait(&st_.s[0].done, 1, "the first held sender");
    st_wait(&st_.s[1].done, 1, "the second held sender");
    /* The daemon counts the pair after its two replies, and each
     * reply wakes a sender, so both senders can be done before the
     * count is written: wait for the count too before reading it
     * (PEB-1161). */
    st_wait(&st_.out_of_order, 1, "the daemon's count of the pair");
    if (st_.s[0].r != 0 || st_.s[0].got != 0xAAAA || st_.s[1].r != 0 || st_.s[1].got != 0xBBBB ||
        __atomic_load_n(&st_.out_of_order, __ATOMIC_ACQUIRE) != 1)
        panic("fuse selftest: out of order: %lx %lx, %lx %lx", st_.s[0].r, st_.s[0].got, st_.s[1].r, st_.s[1].got);
    printk("fuse selftest: replies out of order ok\n");

    /* A request that expects no reply is read once; a reply to it is
     * refused. */
    struct fuse_req fq = { .opcode = ST_FORGET, .nodeid = 1, .arg = &one, .arglen = 8 };
    if (fuse_request_noreply(c, &fq) != 0)
        panic("fuse selftest: a request with no reply");
    st_wait(&st_.nforget, 1, "the request with no reply");
    if (st_reply(st_.forget_uq, 0, &one, 8) != ERR(ENOENT))
        panic("fuse selftest: a reply to a request that expects none was taken");
    printk("fuse selftest: a request with no reply ok\n");

    /* A sender interrupted after the daemon read its request: it
     * leaves; the late reply is refused, as is its id with a phase
     * added; the next request has the slot and its own answer. */
    st_start(2, ST_NEVER, 0xCCCC);
    st_wait(&st_.nnever, 1, "the daemon to read a request it will not answer");
    uint64_t late = st_.never_uq[0];
    if (st_reply(late + FUSE_REQ_MAX, 0, &one, 8) != ERR(ENOENT))
        panic("fuse selftest: an id with a phase in it was taken");
    st_kill(2);
    if (st_reply(late, 0, &one, 8) != ERR(ENOENT))
        panic("fuse selftest: a late reply was taken");
    st_echo(0x2222);
    if (st_reply(late, 0, &one, 8) != ERR(ENOENT))
        panic("fuse selftest: a late reply was given to a later request");
    printk("fuse selftest: a late reply after an interrupted sender is dropped ok\n");

    /* A sender interrupted before its request is read: the daemon
     * never sees the request. */
    __atomic_store_n(&st_.pause, 1, __ATOMIC_RELEASE);
    struct fuse_req nq = { .opcode = ST_FORGET, .nodeid = 1, .arg = &one, .arglen = 8 };
    if (fuse_request_noreply(c, &nq) != 0)                 /* wakes the daemon into its pause */
        panic("fuse selftest: a request with no reply");
    /* The daemon pauses at its loop's top: after reading this request
     * where it was asleep in its take, before reading it where it was
     * still on its way back from the echo above (then the request
     * waits, and is read after the pause). Either way no request is
     * read while it is paused, which is all the step needs; to wait
     * for the read as well was to wait ST_TICKS for nothing in the
     * second case. */
    st_wait(&st_.paused, 1, "the daemon's pause");
    st_start(3, ST_NEVER, 0xDDDD);
    st_kill(3);
    __atomic_store_n(&st_.pause, 0, __ATOMIC_RELEASE);
    st_echo(0x3333);
    if (__atomic_load_n(&st_.nnever, __ATOMIC_ACQUIRE) != 1)
        panic("fuse selftest: the daemon read a request its sender had taken back");
    printk("fuse selftest: a sender interrupted before the read ok\n");

    /* An abort with senders asleep: each is answered ENOTCONN, the
     * daemon's read ENODEV, a later request refused at once, a late
     * reply refused. */
    st_start(0, ST_NEVER, 0xEEEE);
    st_start(1, ST_NEVER, 0xFFFF);
    st_wait(&st_.nnever, 3, "the daemon to read two more");
    fuse_abort(c);
    st_wait(&st_.s[0].done, 1, "an aborted sender");
    st_wait(&st_.s[1].done, 1, "an aborted sender");
    st_wait(&st_.daemon_done, 1, "the daemon's ENODEV");
    uint64_t arg = 5, reply = 0;
    struct fuse_req aq = { .opcode = ST_ECHO, .nodeid = 1, .arg = &arg, .arglen = 8, .reply = &reply, .cap = 8 };
    if (st_.s[0].r != ERR(ENOTCONN) || st_.s[1].r != ERR(ENOTCONN) || fuse_request(c, &aq) != ERR(ENOTCONN) ||
        fuse_request_noreply(c, &fq) != ERR(ENOTCONN) || st_reply(st_.never_uq[1], 0, &one, 8) != ERR(ENOENT) ||
        fuse_take(c, 1) != ERR(ENODEV) || fuse_poll(c) != POLLERR)
        panic("fuse selftest: after the abort: %lx %lx", st_.s[0].r, st_.s[1].r);
    for (uint64_t i = 0; i < FUSE_REQ_MAX; i++)
        if (__atomic_load_n(&c->state[i], __ATOMIC_ACQUIRE) != 0)
            panic("fuse selftest: slot %lu was not freed: %lx", i, c->state[i]);
    printk("fuse selftest: an abort with senders asleep ok\n");
    fuse_conn_put(c);
    printk("fuse selftest: PASS\n");
}
