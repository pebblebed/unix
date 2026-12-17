/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The filesystem type "fuse" (PLAN.md, u1d and u1e; files/
 * fuse_mount.h; files/INVARIANTS.md, "fs_ops"): a mount over a
 * /dev/fuse connection, its making and its end. The operations are
 * files/fuse_vnops.c's. Trusted C (arch/x86_64/INVARIANTS.md has its
 * line).
 *
 * The mount. An instance is its root (node 1, a directory with the
 * mode rootmode gave), a node table for every other vnode, and one
 * reference to the connection. mount(2) must not wait for the daemon
 * (the daemon is its caller), so INIT is sent by a kernel thread the
 * mount starts: protocol 7.31, max_readahead one page, no flag. Every
 * other request waits for INIT's answer (fusefs_ready), as on the
 * reference kernel; an answer that is not 64 bytes of major 7 and a
 * minor of 23 or more (files/fuse_reply.c, fuse_reply_init), or an
 * error, ends the connection, and every operation is ECONNREFUSED
 * from then, as on the reference kernel after an INIT it refuses; a
 * connection that ends before any answer is ENOTCONN.
 *
 * The references. The root's count is the filesystem's own one, the
 * mount's one and one for each vnode looked up in it (a child holds
 * its parent). busy is exact against the node table under its lock
 * (fusefs_held): a vnode of the mount is held beyond those and the
 * unmounter's one exactly when the root's count is past 3 and its
 * children, or a vnode in the table has more than the table's one
 * and its children's. The unmount sends DESTROY (u1e2; the reference
 * kernel sends it for fuseblk only) when INIT was taken and busy has
 * said 0, and waits for its answer as for any request: until the
 * daemon answers, its last close ends the connection, or the
 * unmounter dies (files/fuse_fs.h, fusefs_destroy). The mount is
 * unpublished by then and no lock is held, so a daemon that never
 * answers holds its unmounter, killable, and nothing else. Then it
 * aborts the connection (every waiter ENOTCONN, every read of the
 * daemon's ENODEV, as the reference kernel's unmount of a fuse mount
 * does, with no FORGET sent, as there), waits for the INIT thread to
 * have left, frees the table's vnodes and puts the instance's
 * reference. statfs is STATFS (fusefs_statfs), with the mount's
 * flags as mount(2) gave them. */
#include <stdbool.h>
#include <stdint.h>
#include "files/vfs.h"
#include "files/fuse.h"
#include "files/fuse_fs.h"
#include "files/fuse_mount.h"
#include "files/fuse_opts.h"
#include "files/fdcall_prims.h"
#include "files/vnode_prims.h"
#include "lib/panic.h"
#include "lib/string.h"
#include "memory_management/page_alloc/frame.h"
#include "memory_management/slab_alloc/slab.h"
#include "scheduler/sched.h"
#include "scheduler/sleepq.h"
#include "time/callout.h"
#include "threads/thread.h"

static struct wchan init_chan(struct fusefs *f)
{
    return (struct wchan){ .a = (uint64_t)f, .b = 0xf5e1 };
}

/* The INIT exchange, on a kernel thread of its own. The instance
 * outlives it: the unmount waits for init_gone. */
static void init_thread(void *arg)
{
    struct fusefs *f = arg;
    struct { uint32_t major, minor, max_readahead, flags; } in = {
        .major = FUSE_KERNEL_VERSION, .minor = FUSE_MINOR_OFFERED, .max_readahead = FRAME_SIZE, .flags = 0,
    };
    uint8_t out[FUSE_INIT_OUT_SIZE];
    struct fuse_req q = { .opcode = FUSE_INIT, .nodeid = 0, .arg = &in, .arglen = sizeof in,
                          .reply = out, .cap = sizeof out };
    struct fuse_rinit ri;
    uint64_t s = FF_INIT_DEAD;
    uint64_t r = fuse_request(f->conn, &q);
    if (r == 0 && fuse_reply_init(out, q.rlen, &ri) == 0) {
        f->minor = ri.minor;
        f->max_write = ri.max_write != 0 && ri.max_write < FUSE_IO_MAX ? ri.max_write : FUSE_IO_MAX;
        s = FF_INIT_OK;
    } else {
        if (r != ERR(ENOTCONN))
            s = FF_INIT_REFUSED;        /* answered, and not as a filesystem answers */
        fuse_abort(f->conn);            /* the connection is no filesystem's: its daemon reads ENODEV */
    }
    __atomic_store_n(&f->init, s, __ATOMIC_RELEASE);
    (void)sleepq_wake(init_chan(f), UINT64_MAX);
    __atomic_store_n(&f->init_gone, 1, __ATOMIC_RELEASE);
}

extern uint64_t fuse_fatal(void);       /* files/fuse_glue.c: the calling thread is dying */
#define FF_SIG_TICKS 10                 /* a wait looks at its thread's death this often (fuse_prims.h's
                                           FUSE_SIG_TICKS, the connection's own) */

uint64_t fusefs_ready(struct fusefs *f)
{
    for (;;) {
        uint64_t s = __atomic_load_n(&f->init, __ATOMIC_ACQUIRE);
        if (s == FF_INIT_OK)
            return 0;
        if (s == FF_INIT_DEAD)
            return ERR(ENOTCONN);
        if (s == FF_INIT_REFUSED)
            return ERR(ECONNREFUSED);
        if (fuse_fatal())
            return ERR(EINTR);
        (void)sleepq_wait(init_chan(f), &f->init, FF_INIT_WAIT, FF_SIG_TICKS, SLEEPQ_UNINTERRUPTIBLE);
    }
}

_Static_assert(FUSE_NODES_MAX % FUSE_NODE_BLK == 0 &&
               FUSE_NODE_BLK * sizeof(struct fuse_node_slot) <= KMALLOC_MAX &&
               sizeof(struct fuse_nodes) <= KMALLOC_MAX, "whole node blocks fit the allocator");

static void nodes_free(struct fuse_nodes *t)
{
    for (uint64_t b = 0; b < FUSE_NODE_BLOCKS; b++)
        if (t->blk[b] != NULL)
            kfree(t->blk[b]);
    kfree(t);
}

static struct fuse_nodes *nodes_new(void)
{
    struct fuse_nodes *t = kmalloc(sizeof *t);
    if (t == NULL)
        return NULL;
    memset(t, 0, sizeof *t);
    t->lock = (struct adaptive)ADAPTIVE_INIT(ADAPTIVE_FUSE);
    for (uint64_t b = 0; b < FUSE_NODE_BLOCKS; b++) {
        size_t bytes = FUSE_NODE_BLK * sizeof(struct fuse_node_slot);
        t->blk[b] = kmalloc(bytes);
        if (t->blk[b] == NULL) {
            nodes_free(t);
            return NULL;
        }
        memset(t->blk[b], 0, bytes);
    }
    return t;
}

/* vfs_mount's source for "fuse": the connection (the caller's
 * reference; the filesystem takes one of its own when the mount is
 * made) and the options its root is made with. */
struct fuse_mount_args {
    struct fuse_conn *conn;
    uint32_t rootmode;                  /* S_IFDIR and the permission bits */
    uint32_t uid, gid;
    uint64_t max_read;                  /* 0: not given */
    uint64_t flags;                     /* bit 0 default_permissions, bit 1 allow_other */
    uint64_t stflags;                   /* statfs's f_flags (files/vfs.h's ST_*) of mount(2)'s flags */
};

static uint64_t ff_mount(struct mount *m, const void *source, uint64_t len, struct vnode **root)
{
    const struct fuse_mount_args *a = source;
    if (len != sizeof *a || a->conn == NULL || !S_ISDIR(a->rootmode))
        panic("fusefs: a mount with %lu bytes of arguments", len);   /* checked by ff_user_mount */
    struct fusefs *f = kmalloc(sizeof *f);
    if (f == NULL)
        return ERR(ENOMEM);
    memset(f, 0, sizeof *f);
    f->nodes = nodes_new();
    if (f->nodes == NULL) {
        kfree(f);
        return ERR(ENOMEM);
    }
    f->conn = fuse_conn_get(a->conn);
    f->uid = a->uid;
    f->gid = a->gid;
    /* As on Linux, max_read cannot cut a page fault short. */
    f->max_read = a->max_read == 0 || a->max_read > FUSE_IO_MAX ? FUSE_IO_MAX : a->max_read;
    if (f->max_read < FRAME_SIZE)
        f->max_read = FRAME_SIZE;
    f->flags = a->flags;
    f->stflags = a->stflags;
    m->rdonly = (a->stflags & ST_RDONLY) != 0;
    f->root.fs = f;
    f->root.nodeid = FUSE_ROOT_ID;
    f->root.v.ops = &fusefs_vops;
    f->root.v.mnt = m;
    f->root.v.mode = S_IFDIR | (a->rootmode & 07777);
    f->root.v.ino = FUSE_ROOT_ID;
    f->root.v.nlink = 1;
    f->root.v.priv = &f->root;
    f->root.v.refs = 2;                  /* the filesystem's own and the mount's */
    if (thread_create_try("fuseinit", init_thread, f, 1) == THREAD_NONE) {
        fuse_conn_put(f->conn);
        nodes_free(f->nodes);
        kfree(f);
        return ERR(ENOMEM);
    }
    m->rdonly = (a->stflags & ST_RDONLY) != 0;
    m->priv = f;
    *root = &f->root.v;
    return 0;
}

/* Asked only by mount_remove, under the mount lock: an answer of 0
 * is the unmount's, final (files/mtabd.c), so DESTROY is owed. The
 * word is the unmounter's alone from then: ff_unmount reads it on the
 * same thread. */
static uint64_t ff_busy(struct mount *m)
{
    struct fusefs *f = m->priv;
    uint64_t held = fusefs_held(f, 3);
    if (held == 0)
        f->destroy = 1;
    return held;
}

static void ff_unmount(struct mount *m)
{
    struct fusefs *f = m->priv;
    if (f->destroy)
        fusefs_destroy(f);
    fuse_abort(f->conn);
    while (__atomic_load_n(&f->init_gone, __ATOMIC_ACQUIRE) == 0)
        sleep_ticks(1);                  /* its request is answered ENOTCONN by the abort */
    fusefs_drain(f);
    if (__atomic_load_n(&f->root.v.refs, __ATOMIC_ACQUIRE) != 1)
        panic("fusefs: an instance torn down with %lu references", f->root.v.refs);
    fuse_conn_put(f->conn);
    m->priv = NULL;
    nodes_free(f->nodes);
    kfree(f);
}

static uint64_t ff_user_mount(struct vnode *at, const struct mount_options *opts)
{
    struct fuse_opts o = {0};
    if (fuse_opts_parse(opts->data, opts->len, opts->have_src, opts->subtype, &o) ||
        !o.fd_set || !o.rmode_set || !o.uid_set || !o.gid_set)
        return ERR(EINVAL);

    uint64_t r;
    struct file *f = fd_file(o.fd);
    struct fuse_conn *c = NULL;
    if (f != NULL) {
        if (!file_is_path(f))
            c = fuse_file_conn(f);
        file_put(f);
    }
    if (c == NULL)
        return ERR(EINVAL);
    bool dirs = S_ISDIR(at->mode) && S_ISDIR(o.rmode);
    if (dirs && (mount_rooted_at(at) != NULL || __atomic_load_n(&at->mounted, __ATOMIC_ACQUIRE) != 0))
        r = ERR(EBUSY);                  /* a hint, before the connection is spent: vfs_mount asks again */
    else if (fuse_mount(c) != 0)
        r = fuse_conn_dead(c) ? ERR(ENOTCONN) : ERR(EINVAL);   /* mounted already: ended, or live */
    else if (!dirs) {
        fuse_abort(c);                   /* the reference kernel makes the filesystem, then finds the
                                            types differ and ends it with the connection */
        r = ERR(ENOTDIR);
    } else {
        struct fuse_mount_args a = {
            .conn = c, .rootmode = (uint32_t)o.rmode, .uid = (uint32_t)o.uid, .gid = (uint32_t)o.gid,
            .max_read = o.mread, .flags = (o.dperm ? 1 : 0) | (o.aother ? 2 : 0),
            .stflags = opts->stflags,
        };
        r = vfs_mount("fuse", &a, sizeof a, at);
        if (r != 0)
            fuse_abort(c);               /* mounted and then refused: the connection is spent, as a
                                            refused mount's is on the reference kernel */
    }
    fuse_conn_put(c);
    return r;
}

/* Abort even if the following busy check refuses removal. */
static void fusefs_force(struct mount *m)
{
    struct fusefs *f = m->priv;
    fuse_abort(f->conn);
}

static uint64_t fusefs_expire(struct mount *m)
{
    struct fusefs *f = m->priv;
    if (fusefs_held(f, 3))
        return ERR(EBUSY);
    return __atomic_exchange_n(&m->expire, 1, __ATOMIC_ACQ_REL) != 0 ? 0 : ERR(EAGAIN);
}

static const struct fs_ops fusefs_ops = {
    .user_mount = ff_user_mount, .expire = fusefs_expire, .force_unmount = fusefs_force,
    .mount = ff_mount, .busy = ff_busy, .unmount = ff_unmount, .statfs = fusefs_statfs,
};
static struct fs_type fusefs_type = { .name = "fuse", .ops = &fusefs_ops, .subtype = true };

void fusefs_register(void)
{
    fs_register(&fusefs_type);
}
