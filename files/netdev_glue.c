/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The frame descriptor /dev/net0, character major NETDEV_MAJOR,
 * minor 0 (files/INVARIANTS.md, "file_ops", netdev; PLAN.md, n1j):
 * the trusted half. The open count, the waits and the readiness are
 * the emitted files/netdev.c (files/netdev.lean, with
 * netdev_inv.lean's theorems); this file is the file_ops table that
 * calls them, the frame's bytes between the driver and the file
 * layer's chunks, the ioctls, and the tests the emitted code names
 * (netdev_prims.h). Trusted C (arch/x86_64/INVARIANTS.md).
 *
 * One frame a call. The file layer moves a call's bytes in chunks of
 * at most SYS_WRITE_MAX (files/rw.lean), and readv is a read an iovec
 * (syscall/dispatch.lean), so a frame's boundary is a system call's:
 * the entry glue counts each thread's calls (thread.sys_serial,
 * arch/x86_64/hal/user.c), and a read's first chunk in a call takes a
 * frame into the thread's stage (its exec buffer's pack, idle outside
 * execve and select), which that call's later chunks continue and,
 * once it is out, answer 0, ending the call. A frame longer than the
 * call's buffers is cut, the rest discarded with the call, as a
 * datagram's (Linux's TAP answers so; gVisor's endpoint reads into
 * 65408 bytes of iovecs and never meets it). A write hands the file
 * its piece whole: up to PIPE_BUF through the stage (FILE_RECORD,
 * files/vfs.c's file_stages_write), at most SYS_WRITE_MAX as one
 * chunk. write(2) sends one frame. writev sends one frame of all its
 * iovecs: the dispatcher asks sys_fd_record whether the descriptor
 * names a record file open for writing, gathers the iovecs through
 * the file layer's chunk copy into the thread's stage by record_put,
 * and hands the stage to the file's write once by sys_write_record
 * (syscall/dispatch.lean, `gather`; below). */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "files/vfs.h"
#include "files/netdev.h"
#include "files/netdev_prims.h"
#include "files/fuse.h"
#include "files/netsock.h"
#include "files/sock_glue.h"
#include "files/sock.h"
#include "devices/virtio/virtq.h"
#include "threads/thread.h"
#include "threads/thread_prims.h"
#include "syscall/syscall.h"
#include "files/fdcall_prims.h"
#include "arch/x86_64/boot/layout.h"
#include "arch/x86_64/hal/trap.h"
#include "arch/x86_64/hal/user.h"
#include "memory_management/page_alloc/frame.h"
#include "syscall/dispatch_prims.h"
#include "lib/string.h"
#include "lib/panic.h"

uint64_t netdev_owner;
uint8_t netdev_sink[1];

/* A thread's stage: the frame a read in progress has taken, in the
 * exec buffer's pack. Its length and how much of it the call has
 * delivered are valid while thread.stage_serial is the thread's
 * current call (sys_serial); select (SEL_AREA) and execve use the
 * pack only in calls of their own. */
struct netdev_stage {
    uint64_t len;
    uint64_t off;
    uint8_t frame[NET_FRAME_MAX];
};
_Static_assert(sizeof(struct netdev_stage) <= sizeof ((struct exec_buf *)0)->pack,
               "a frame's stage fits the exec buffer's pack");

static struct netdev_stage *stage(void)
{
    return (struct netdev_stage *)thread_self()->exec->pack;
}

uint8_t *netdev_stage(void)
{
    return stage()->frame;
}

uint64_t netdev_tx_room(void)
{
    struct virtio_net_stats st;
    virtio_net_stats_read(&st);
    return st.tx_frames - st.tx_done < VIRTQ_N;
}

static uint64_t read_op(struct file *f, void *buf, uint64_t n)
{
    struct thread *t = thread_self();
    struct netdev_stage *st = stage();
    if (t->stage_serial != t->sys_serial) {         /* the call's first chunk: take a frame */
        uint64_t r = netdev_take(f->flags & O_NONBLOCK);
        if (r == 0)
            return ERR(EAGAIN);
        if (r == NETDEV_INTR)
            return ERR(ERESTARTSYS);
        st->len = r < NET_FRAME_MAX ? r : NET_FRAME_MAX;
        st->off = 0;
        t->stage_serial = t->sys_serial;
        t->fuse_stage = false;
    } else if (t->fuse_stage) {
        return 0;                     /* fd replaced between readv elements */
    }
    uint64_t m = st->len - st->off;
    if (m > n)
        m = n;
    memcpy(buf, st->frame + st->off, m);
    st->off += m;
    return m;                                       /* 0 once the frame is out: the call ends */
}

static uint64_t write_op(struct file *f, const void *buf, uint64_t n)
{
    uint64_t r = netdev_send(buf, n, f->flags & O_NONBLOCK);
    return r != 0 ? r : n;
}

static uint64_t poll_op(struct file *f)
{
    (void)f;
    return netdev_poll();
}

/* The event generation (file_ops' gen): the driver's sequence word,
 * counted up before poll is notified after every frame queued and
 * every transmit buffer returned. */
static uint64_t gen_op(struct file *f)
{
    (void)f;
    return virtio_net_seq();
}

static uint64_t ioctl_op(struct file *f, uint64_t req, uint64_t arg, void *buf)
{
    (void)f; (void)arg;
    switch (req) {
    case NETDEV_GETMAC: {
        uint8_t mac[6];
        virtio_net_mac(mac);
        memcpy(buf, mac, sizeof mac);
        return 0;
    }
    case NETDEV_GETMTU: {
        uint32_t mtu = NET_FRAME_MAX - NET_FRAME_MIN;
        memcpy(buf, &mtu, sizeof mtu);
        return 0;
    }
    case NETDEV_GETTXCOUNT: {
        struct virtio_net_stats st;
        virtio_net_stats_read(&st);
        memcpy(buf, &st.tx_frames, sizeof st.tx_frames);
        return 0;
    }
    default:
        return ERR(ENOTTY);
    }
}

static uint64_t lseek_op(struct file *f, uint64_t off, uint64_t whence)
{
    (void)f; (void)off; (void)whence;
    return ERR(ESPIPE);
}

/* The last reference to the open file: the frames held dropped, the
 * device free (netdev.lean's release). */
static void release_op(struct file *f)
{
    (void)f;
    netdev_release();
}

static const struct file_ops net_ops = {
    .read = read_op, .write = write_op, .lseek = lseek_op, .ioctl = ioctl_op, .poll = poll_op,
    .release = release_op, .gen = gen_op,
    .msg_max = NET_FRAME_MAX, .msg_toolong = ERR(EMSGSIZE),     /* a frame, Linux's TAP answer */
};

/* The major's open: a device that is up, the one open (EBUSY while
 * another is live), then the open file's own table. A refused open
 * keeps this table, whose release is none, so its put frees nothing
 * of the device's. */
static uint64_t net_open(struct file *f)
{
    if (vnode_minor(f->v) == FUSE_MINOR)            /* the misc major's other device: /dev/fuse */
        return fusedev_open(f);
    if (vnode_minor(f->v) == NETSOCK_DEV_MINOR)     /* and /dev/netsock (files/sock_glue.c) */
        return netsock_open(f);
    if (vnode_minor(f->v) != 0 || !virtio_net_up())
        return ERR(ENXIO);
    uint64_t r = netdev_open();
    if (r != 0)
        return r;
    f->flags |= FILE_RECORD;
    f->ops = &net_ops;
    return 0;
}

static const struct file_ops net_major_ops = { .open = net_open };

uint64_t netdev_ioctl_len(uint64_t req)
{
    switch (req) {
    case NETDEV_GETMAC: return 6;
    case NETDEV_GETMTU: return 4;
    case NETDEV_GETTXCOUNT: return 8;
    default: return 0;
    }
}

/* --- writev on a record file (syscall/dispatch.lean, `gather`) ---------
 *
 * The record stage: RECORD_SCRATCH bytes in the thread's exec buffer's
 * pack, or, for a message longer than that, frames taken for the call.
 * A gathered writev is a call of its own, so no read's frame is in the
 * pack then (that is valid only while stage_serial is the current
 * call, and a read in a later call takes a new one), and select and
 * execve use the pack in calls of their own. sys_fd_record takes the
 * stage and answers its room; the dispatcher appends each chunk it
 * copied in at the offset its proof bounds (tot + i + k <= rec <=
 * RECORD_MSG_MAX, k <= SYS_WRITE_MAX: record_put_inside), which
 * record_put checks again against the room and panics on a violation;
 * sys_write_record hands it over; record_done gives the frames back,
 * on every path out of the gather once the stage was taken (the
 * dispatcher's record_done_once). No lock is taken here but the
 * frame allocator's, before and after every user copy, and the file's
 * own in its write, after every copy. */
struct record_stage {
    uint64_t committed;                 /* batched file: actual count, or first error */
    uint64_t used;                      /* plain write: bytes gathered, or the allocation error */
    uint64_t room;                      /* the call's limit: the bytes the stage holds */
    uint64_t toolong;                   /* the device's answer to a message over it */
    uint64_t nfr;                       /* frames taken for the call; 0: the bytes are in `scratch` */
    struct frame *fr[RECORD_PARTS];
    uint8_t scratch[RECORD_SCRATCH];
};
_Static_assert(sizeof(struct record_stage) <= sizeof ((struct exec_buf *)0)->pack,
               "the record stage fits the exec buffer's pack");
_Static_assert(sizeof(struct record_stage) <= SOCK_CALL_OFF,
               "the record stage ends before a socket call's state (files/sock.h)");
_Static_assert(RECORD_PART == FRAME_SIZE, "a message's part is a frame");
_Static_assert(NET_FRAME_MAX <= RECORD_SCRATCH, "a frame is gathered in the scratch stage, no frame taken");
_Static_assert(16 * WRITEV_IOV_MAX <= SYS_WRITE_MAX, "writev's iovecs fit one chunk");

static struct record_stage *rstage(void)
{
    return (struct record_stage *)thread_self()->exec->pack;
}

/* The sum of the calling writev's or sendmsg's iovec lengths (the
 * latter from the saved msghdr, the former from the saved frame's
 * rsi and rdx, which the dispatcher checked: at most WRITEV_IOV_MAX
 * iovecs inside the user half), saturated; UINT64_MAX when they
 * cannot be read. Only a hint for the stage's size: the dispatcher
 * reads them again and checks what it reads against the room. */
static uint64_t iov_sum(void)
{
    struct thread *t = thread_self();
    struct trap_frame *fr = user_frame(t);
    uint64_t p = fr->rsi, cnt = fr->rdx, sum = 0;
    if (t->sys_nr == SYS_sendmsg + 1) {
        p = sock_iov();
        cnt = sock_iovlen();
    }
    if (cnt > WRITEV_IOV_MAX || p >= USER_TOP || 16 * cnt > USER_TOP - p)
        return UINT64_MAX;
    if (cnt == 0)
        return 0;
    if (vfs_copy_in_chunk(p, 16 * cnt) != 0)
        return UINT64_MAX;
    for (uint64_t j = 0; j < cnt; j++) {
        uint64_t len;
        memcpy(&len, t->exec->chunk + 16 * j + 8, sizeof len);
        sum = len > UINT64_MAX / 2 - sum ? UINT64_MAX / 2 : sum + len;
    }
    return sum;
}

static void stage_free(struct record_stage *st)
{
    for (uint64_t i = 0; i < st->nfr; i++)
        frame_free(st->fr[i]);
    st->nfr = 0;
}

static uint64_t stage_frames(struct record_stage *st, uint64_t n)
{
    if (n > RECORD_MSG_MAX)
        panic("stage_frames: %lu bytes", n);
    st->nfr = 0;
    while (st->nfr * RECORD_PART < n) {
        struct frame *fr = frame_alloc(FRAME_OWNER_STAGE);
        if (fr == FRAME_NONE) {
            stage_free(st);
            return ERR(ENOMEM);
        }
        st->fr[st->nfr++] = fr;
    }
    return 0;
}

static uint64_t stage_write(struct file *f, struct record_stage *st, uint64_t n)
{
    struct record_msg m = { .n = n };
    for (uint64_t i = 0; i < st->nfr; i++)
        m.part[i] = frame_virt(st->fr[i]);
    return f->ops->write_msg(f, &m);
}

/* The plain write loop hands over aligned PIPE_BUF pieces.
 * Records commit only after all copies succeed. Batched writes
 * keep the copied prefix and can span multiple messages. */
void record_begin(struct file *f, uint64_t n)
{
    struct record_stage *st = rstage();
    st->nfr = 0;
    if (f->ops->batch_write) {
        st->room = f->ops->msg_max;
        if (!st->room || st->room > RECORD_MSG_MAX || st->room % RECORD_PART)
            panic("record_begin: bad batch size");
        st->committed = st->used = 0;
        return;
    }
    st->room = n;
    st->used = n > f->ops->msg_max ? f->ops->msg_toolong : stage_frames(st, n);
}

/* A regular file commits each batch independently. A daemon can
 * still be draining the frames after replying, so never reuse them. */
static bool batch_flush(struct file *f, struct record_stage *st)
{
    uint64_t n = st->used;
    uint64_t r = stage_write(f, st, n);
    while (st->nfr)
        frame_drop(st->fr[--st->nfr]);
    st->used = 0;
    if (IS_ERR(r)) {
        if (!st->committed)
            st->committed = r;
    } else {
        if (r > n)
            panic("batch_flush: oversized write");
        st->committed += r;
    }
    return r == n;
}

uint64_t record_append(struct file *f, const void *buf, uint64_t k)
{
    struct record_stage *st = rstage();
    if (IS_ERR(st->used))
        return st->used;
    if (st->used % RECORD_PART || k > RECORD_PART || k > st->room - st->used)
        panic("record_append: bad piece");
    if (f->ops->batch_write) {
        struct frame *fr = frame_alloc(FRAME_OWNER_STAGE);
        if (fr == FRAME_NONE) {
            if (!st->used && !st->committed)
                st->committed = ERR(ENOMEM);
            return ERR(ENOMEM);
        }
        st->fr[st->nfr++] = fr;
    }
    memcpy(frame_virt(st->fr[st->used / RECORD_PART]), buf, k);
    st->used += k;
    if (f->ops->batch_write && st->used == st->room && !batch_flush(f, st))
        return 0;                     /* stop rw.c, record_end has the exact result */
    return k;
}

uint64_t record_end(struct file *f, uint64_t n, uint64_t ret)
{
    struct record_stage *st = rstage();
    if (f->ops->batch_write) {
        if (st->used)
            (void)batch_flush(f, st);
        return st->committed || !IS_ERR(ret) ? st->committed : ret;
    }
    if (IS_ERR(st->used))
        ret = st->used;
    else if (!IS_ERR(ret))
        ret = ret == n && st->used == n ? stage_write(f, st, n) : ERR(EFAULT);
    stage_free(st);
    return ret;
}

/* Whether fd names a record file (FILE_RECORD) open for writing: 0
 * if not; else the stage taken and its room, 1..RECORD_MSG_MAX (the
 * iovec sum, or RECORD_SCRATCH or less when the call's iovecs
 * sum to no more or to more than msg_max, a message to be refused
 * either way); ERR(ENOMEM) when its frames cannot be had, none then
 * held. The reference fd_file takes is put before the answer. */
uint64_t sys_fd_record(uint32_t fd)
{
    struct record_stage *st = rstage();
    st->nfr = 0;
    struct file *f = fd_file(fd);
    if (f == NULL)
        return 0;
    uint64_t r = 0;
    if ((f->flags & FILE_RECORD) != 0 && !file_is_path(f) && file_writable(f)) {
        uint64_t max = f->ops->msg_max;
        if (max == 0 || max > RECORD_MSG_MAX || (max > RECORD_SCRATCH && f->ops->write_msg == NULL))
            panic("sys_fd_record: a record file's message size %lu", max);
        st->toolong = f->ops->msg_toolong;
        uint64_t want = max > RECORD_SCRATCH ? iov_sum() : 0;
        if (want <= RECORD_SCRATCH || want > max) {
            r = max < RECORD_SCRATCH ? max : RECORD_SCRATCH;
        } else {
            r = stage_frames(st, want);
            if (!IS_ERR(r))
                r = want;
        }
    }
    st->room = IS_ERR(r) ? 0 : r;
    file_put(f);
    return r;
}

/* k bytes of the thread's chunk buffer, just copied in from user
 * memory by vfs_copy_in_chunk, to the stage at off. */
void record_put(uint64_t off, uint64_t k)
{
    struct record_stage *st = rstage();
    if (k > SYS_WRITE_MAX || off > st->room || k > st->room - off)
        panic("record_put: %lu bytes at %lu, room %lu", k, off, st->room);
    const uint8_t *src = thread_self()->exec->chunk;
    if (st->nfr == 0) {
        memcpy(st->scratch + off, src, k);
        return;
    }
    while (k != 0) {
        uint64_t m = RECORD_PART - off % RECORD_PART;
        if (m > k)
            m = k;
        memcpy((uint8_t *)frame_virt(st->fr[off / RECORD_PART]) + off % RECORD_PART, src, m);
        src += m;
        off += m;
        k -= m;
    }
}

/* The answer to a message longer than the room: the device's
 * (EMSGSIZE for a frame, EINVAL for a FUSE reply). */
uint64_t record_too_long(void)
{
    return rstage()->toolong;
}

/* The stage's frames given back, if the call took any. */
void record_done(void)
{
    stage_free(rstage());
}

/* The stage's first tot bytes (1..room) to fd's write, once: its
 * answer. The descriptor is looked up again; if another thread closed
 * it or put another file in its place since sys_fd_record, and it no
 * longer names a record file open for writing, nothing is written and
 * the answer is EBADF, as if the close had come first; if it names
 * one whose messages are shorter than tot, that file's refusal. */
uint64_t sys_write_record(uint32_t fd, uint64_t tot)
{
    struct record_stage *st = rstage();
    if (tot == 0 || tot > st->room)
        panic("sys_write_record: %lu bytes, room %lu", tot, st->room);
    struct file *f = fd_file(fd);
    if (f == NULL)
        return ERR(EBADF);
    uint64_t r;
    if ((f->flags & FILE_RECORD) == 0 || file_is_path(f) || !file_writable(f) || f->ops->write == NULL) {
        r = ERR(EBADF);
    } else if (tot > f->ops->msg_max) {
        r = f->ops->msg_toolong;
    } else {
        file_pos_lock(f);
        if (st->nfr == 0) {
            r = f->ops->write(f, st->scratch, tot);
        } else {
            r = tot <= RECORD_SCRATCH ? f->ops->write(f, frame_virt(st->fr[0]), tot)
                                      : stage_write(f, st, tot);
        }
        file_pos_unlock(f);
        if (!IS_ERR(r) && r > tot)
            panic("sys_write_record: the file accepted %lu of %lu bytes", r, tot);
    }
    file_put(f);
    return r;
}

void netdev_init(void)
{
    cdev_register(NETDEV_MAJOR, &net_major_ops);
}
