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
 * files/vfs.c's file_is_pipe), at most SYS_WRITE_MAX as one chunk; so
 * write(2) sends one frame. writev sends one frame an iovec, the
 * dispatcher's writev being a write an iovec (a difference from
 * Linux, syscall/ABI.md). */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "files/vfs.h"
#include "files/netdev.h"
#include "files/netdev_prims.h"
#include "devices/virtio/virtq.h"
#include "threads/thread.h"
#include "threads/thread_prims.h"
#include "syscall/syscall.h"
#include "lib/string.h"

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
};

/* The major's open: a device that is up, the one open (EBUSY while
 * another is live), then the open file's own table. A refused open
 * keeps this table, whose release is none, so its put frees nothing
 * of the device's. */
static uint64_t net_open(struct file *f)
{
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
    default: return 0;
    }
}

void netdev_init(void)
{
    cdev_register(NETDEV_MAJOR, &net_major_ops);
}
