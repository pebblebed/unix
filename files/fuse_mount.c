/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The filesystem type "fuse" (PLAN.md, u1d; files/fuse_mount.h;
 * files/INVARIANTS.md, "fs_ops"): a mount over a /dev/fuse
 * connection. Trusted C (arch/x86_64/INVARIANTS.md has its line).
 *
 * What it is before u1e. A mount has one vnode, its root, made from
 * the mount's options and never from the daemon: ino 1 (FUSE_ROOT_ID),
 * the mode rootmode gave (a directory), user_id and group_id, one
 * link, size 0. The operations that would ask the daemon (lookup of a
 * name, readdir) answer ENOSYS while the connection lives, the
 * opcodes being u1e's, and ENOTCONN once it has ended (the daemon's
 * last close, MNT_FORCE), as the reference kernel answers every
 * operation of a mount whose daemon is gone; a stat of the root
 * answers from the options while it lives and ENOTCONN after. No
 * request is sent, INIT included (u1e's): a daemon's read of the
 * descriptor waits. The reference kernel sends INIT at the mount and
 * makes every operation wait for its answer; the difference shows
 * only to a program that stats the mount's root or opens it before
 * its daemon answers, which on that kernel blocks (syscall/ABI.md).
 *
 * The references. The instance holds one reference to the connection
 * from fs_ops.mount to fs_ops.unmount. The root's count is the
 * filesystem's own one and the mount's one (2 at the mount); busy is
 * exact: the instance has no other vnode, so a vnode of the mount is
 * held beyond those two and the unmounter's exactly when the root's
 * count is past 3 (start.c's mount selftest has the same shape). The
 * unmount aborts the connection (every waiter ENOTCONN, every read of
 * the daemon's ENODEV, as the reference kernel's unmount of a fuse
 * mount does) and puts the instance's reference. */
#include <stdbool.h>
#include <stdint.h>
#include "files/vfs.h"
#include "files/fuse.h"
#include "files/fuse_mount.h"
#include "lib/panic.h"
#include "lib/string.h"
#include "memory_management/slab_alloc/slab.h"

#define FUSE_ROOT_ID 1

struct fusefs {
    struct vnode root;
    struct fuse_conn *conn;             /* one reference, the instance's */
    uint32_t uid, gid;
    uint64_t max_read, flags;
    uint64_t expire;                    /* MNT_EXPIRE's mark: 0, then 1; exchanged */
};

static struct fusefs *inst(const struct vnode *v) { return v->priv; }

static uint64_t ff_lookup(struct vnode *dir, const char *name, uint64_t len, struct vnode **out)
{
    if (len == 2 && name[0] == '.' && name[1] == '.') {     /* a root is its own "..": the walk asks it only
                                                               where no mount is over it any more */
        *out = vnode_get(dir);
        return 0;
    }
    return fuse_conn_dead(inst(dir)->conn) ? ERR(ENOTCONN) : ERR(ENOSYS);
}

static uint64_t ff_getattr(struct vnode *v, struct kstat *st)
{
    struct fusefs *f = inst(v);
    if (fuse_conn_dead(f->conn))
        return ERR(ENOTCONN);
    st->uid = f->uid;
    st->gid = f->gid;
    return 0;
}

static uint64_t ff_readdir(struct vnode *dir, uint64_t *pos, struct kdirent *out)
{
    (void)pos; (void)out;
    return fuse_conn_dead(inst(dir)->conn) ? ERR(ENOTCONN) : ERR(ENOSYS);
}

static void ff_release(struct vnode *v) { (void)v; }     /* the root's count reaches 0 only at the unmount,
                                                            which frees it */

static const struct vnode_ops fusefs_vops = {
    .lookup = ff_lookup, .getattr = ff_getattr, .readdir = ff_readdir, .release = ff_release,
};

static uint64_t ff_mount(struct mount *m, const void *source, uint64_t len, struct vnode **root)
{
    const struct fuse_mount_args *a = source;
    if (len != sizeof *a || a->conn == NULL || !S_ISDIR(a->rootmode))
        panic("fusefs: a mount with %lu bytes of arguments", len);   /* mountcall.c's, checked there */
    struct fusefs *f = kmalloc(sizeof *f);
    if (f == NULL)
        return ERR(ENOMEM);
    memset(f, 0, sizeof *f);
    f->conn = fuse_conn_get(a->conn);
    f->uid = a->uid;
    f->gid = a->gid;
    f->max_read = a->max_read;
    f->flags = a->flags;
    f->root.ops = &fusefs_vops;
    f->root.mnt = m;
    f->root.mode = S_IFDIR | (a->rootmode & 07777);
    f->root.ino = FUSE_ROOT_ID;
    f->root.nlink = 1;
    f->root.priv = f;
    f->root.refs = 2;                    /* the filesystem's own and the mount's */
    m->priv = f;
    *root = &f->root;
    return 0;
}

static uint64_t ff_busy(struct mount *m)
{
    struct fusefs *f = m->priv;
    return __atomic_load_n(&f->root.refs, __ATOMIC_ACQUIRE) != 3;
}

static void ff_unmount(struct mount *m)
{
    struct fusefs *f = m->priv;
    if (__atomic_load_n(&f->root.refs, __ATOMIC_ACQUIRE) != 1)
        panic("fusefs: an instance torn down with %lu references", f->root.refs);
    fuse_abort(f->conn);
    fuse_conn_put(f->conn);
    m->priv = NULL;
    kfree(f);
}

static const struct fs_ops fusefs_ops = { .mount = ff_mount, .busy = ff_busy, .unmount = ff_unmount };
static struct fs_type fusefs_type = { .name = "fuse", .ops = &fusefs_ops };

void fusefs_register(void)
{
    fs_register(&fusefs_type);
}

bool fusefs_owns(const struct mount *m)
{
    return m->fs == &fusefs_type;
}

void fusefs_force(struct mount *m)
{
    struct fusefs *f = m->priv;
    fuse_abort(f->conn);
}

uint64_t fusefs_expire(struct mount *m)
{
    struct fusefs *f = m->priv;
    if (__atomic_load_n(&f->root.refs, __ATOMIC_ACQUIRE) > 3)
        return ERR(EBUSY);
    return __atomic_exchange_n(&f->expire, 1, __ATOMIC_ACQ_REL) != 0 ? 0 : ERR(EAGAIN);
}
