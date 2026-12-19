/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The VFS core (files/vfs.h, files/INVARIANTS.md): the filesystem
 * registry and the mount table, the storage of files and mounts, the
 * operations of regular files and directories over a filesystem's
 * vnode_ops, the character-device table, path resolution, and the
 * chunk primitives behind the emitted copies (rw.c) with a pipe
 * write's stage beside them. Trusted C.
 *
 * References. A vnode's count is held by every open file over it,
 * by every filesystem context's root and cwd, by every mount, and
 * transiently by a path walk; a file's by every descriptor naming
 * it (files/fd.c) and transiently by a caller inside an operation.
 * Both are moved by read-modify-writes and released at zero, by
 * whoever dropped the last one, with no lock held (root
 * INVARIANTS.md, "Memory safety"). The moves are not here: vnode_get
 * and vnode_put, file_get and file_put, the open's reference
 * (file_open_vnode) and the root mount's (mount_make, mount_root_get)
 * are files/vnode.c, generated from files/vnode.lean with the proof
 * that a vnode's count is its references, and a later mount's
 * (mount_add, mount_remove, and a walk's crossings mount_up and
 * mount_down) files/mtabd.c, generated from files/mtabd.lean with
 * its own; this file makes and frees the records (file_new,
 * file_for_vnode, file_free, mount_alloc, mount_free, with the
 * contracts files/vnode_prims.h states) and reads a path's text for
 * the walk, which is vnode.c's too (vfs_step, vfs_walk), and keeps
 * the frames of the symbolic links a walk is following. A
 * filesystem's vnodes live as long as the
 * filesystem's own structures say (the initramfs's for the kernel's
 * life: its release is a no-op), so the count's zero is the
 * filesystem's to act on.
 *
 * Locks. The registry is written at boot, by one CPU, before any
 * thread opens a file, and read without a lock afterwards. The mount
 * table's list is the pool of records, linked at boot likewise and
 * never written again; a record's root and covered words are written
 * after boot under the mount lock by vfs_pivot and files/mtabd.c,
 * generated from files/mtabd.lean with the proof, and read without a
 * lock by files/mtab.c's two readers (files/INVARIANTS.md, "The mount
 * table after boot"); this file makes a mount and unmakes one around
 * those (vfs_mount, vfs_umount) and holds the records (mount_alloc,
 * mount_free). A positioned file's position is under its pos_lock (class
 * file), held by the caller around one whole read, write, readdir or
 * lseek (files/calls.c), so two threads sharing a file see each
 * other's operations whole, as on Linux. Take process credential
 * snapshots outside file locks (concurrency/LOCKORDER). */
#include <stddef.h>
#include "files/vfs.h"
#include "files/blkdev.h"
#include "files/flock.h"
#include "files/rw_prims.h"
#include "files/vnode_prims.h"
#include "files/pack_prims.h"
#include "files/mtab_prims.h"
#include "syscall/syscall.h"
#include "threads/thread.h"
#include "arch/x86_64/hal/uaccess_wrap_prims.h"
#include "threads/thread_prims.h"
#include "scheduler/ccb.h"
#include "proc/proc.h"
#include "proc/proc_table_prims.h"
#include "files/fd.h"
#include "files/procfs.h"
#include "files/devpts.h"
#include "files/fuse_mount.h"
#include "memory_management/slab_alloc/slab.h"
#include "arch/x86_64/hal/user.h"
#include "arch/x86_64/hal/intr.h"
#include "lib/string.h"
#include "lib/panic.h"
#include "memory_management/page_alloc/frame.h"
#include "files/pipe_prims.h"
#include "files/fifo.h"

#include "scheduler/sleepq.h"

void cache_init(struct vnode *v, struct page_cache *c, struct adaptive *lock)
{
    static uint64_t next = 1;
    uint64_t id = __atomic_load_n(&next, __ATOMIC_RELAXED);
    do {
        if (id >= UINT64_MAX - 1)
            panic("file object ID overflow");
    } while (!__atomic_compare_exchange_n(&next, &id, id + 2, false, __ATOMIC_RELAXED, __ATOMIC_RELAXED));
    v->obj_id = id;
    v->cache = c;
    c->lock = lock;
}

static struct wchan cache_chan(struct page_cache *c)
{
    return (struct wchan){ (uintptr_t)&c->seq, 0 };
}

void cache_changed(struct page_cache *c)
{
    if (c->seq == UINT64_MAX)
        panic("page cache sequence overflow");
    __atomic_store_n(&c->seq, c->seq + 1, __ATOMIC_RELEASE);
}

void cache_wait(struct page_cache *c, uint64_t seq)
{
    sleepq_wait(cache_chan(c), &c->seq, seq, 0, SLEEPQ_UNINTERRUPTIBLE);
}

void cache_wake(struct page_cache *c)
{
    while (sleepq_wake(cache_chan(c), FUTEX_BATCH) == FUTEX_BATCH)
        ;
}

/* A positioned caller already holds pos. No waiter can impede
 * reacquiring it to finish a size change. */
void cache_enter(struct page_cache *c, struct adaptive *pos)
{
    for (;;) {
        adaptive_acquire(c->lock);
        if (!c->intent)
            return;
        uint64_t seq = c->seq;
        adaptive_release(c->lock);
        if (pos)
            adaptive_release(pos);
        cache_wait(c, seq);
        if (pos)
            adaptive_acquire(pos);
    }
}

static struct fs_type *fs_types;
struct mount *mounts;                                /* the pool's list, linked by vfs_init; files/mtab.c reads it */
static struct mount mount_pool[MOUNT_MAX];           /* the records: never freed, so a record's address is one */
struct adaptive mount_lock = ADAPTIVE_INIT(ADAPTIVE_MOUNT);   /* the records' words after boot (files/mtabd.c) */
static struct mount *root_mount;
static uint64_t next_dev = 1;                        /* RMW */
static const struct file_ops *cdevs[CDEV_MAJOR_MAX];

static struct thread *me(void) { return thread_self(); }

/* --- The storage of files (files/vnode_prims.h) ---------------------- */

/* A file no one else names: one reference, the caller's, no vnode.
 * The count's store is an exchange and the last, so every word of
 * the file is in memory when this returns, whatever the caller does
 * next (files/vnode.lean's model of the allocator; a pipe's ends are
 * installed under a descriptor table's lock). */
static uint64_t file_serials;           /* the serials handed out: struct file::serial */

struct file *file_new(const struct file_ops *ops, uint64_t flags, void *priv)
{
    struct file *f = kmalloc(sizeof *f);
    if (f == NULL)
        return NULL;
    memset(f, 0, sizeof *f);
    f->ops = ops;
    f->flags = flags;
    f->pos_lock = (struct adaptive)ADAPTIVE_INIT(ADAPTIVE_FILE);
    f->priv = priv;
    f->serial = __atomic_add_fetch(&file_serials, 1, __ATOMIC_ACQ_REL);
    (void)__atomic_exchange_n(&f->refs, 1, __ATOMIC_SEQ_CST);
    return f;
}

void file_free(struct file *f)
{
    if (f->flock_v != NULL)
        flock_release(f);
    kfree(f);
}

/* --- Regular files and directories over the vnode's operations ------ */

/* The word a regular file's read or write moves through: the
 * calling thread's pread64 or pwrite64 offset while it has one
 * (threads/thread.h, exec_buf::pio_on; files/calls.c), else the open
 * file's position, which the caller then holds the position lock of. */
uint64_t *file_pos_word(struct file *f)
{
    struct exec_buf *e = me()->exec;
    return e != NULL && e->pio_on ? &e->pio_off : &f->pos;
}

/* The three are exported (files/vfs.h) for a filesystem that fills
 * reg_fops to add a release of its own (the tmpfs's, files/tmpfs.c:
 * the writer open's count): the same bodies, over the vnode's
 * operations at the file's position. */
uint64_t vfs_regfile_read(struct file *f, void *buf, uint64_t n)
{
    struct vnode *v = f->v;
    if (v->ops->read == NULL)
        return ERR(EINVAL);
    uint64_t *pos = file_pos_word(f);
    uint64_t got = v->ops->read(v, *pos, buf, n, (f->flags & O_NOATIME) != 0);
    if (IS_ERR(got))
        return got;
    if (got > n)
        panic("vfs: %s read %lu of %lu bytes", v->mnt->fs->name, got, n);   /* the vnode_ops contract */
    *pos += got;
    return got;
}

/* A write through the filesystem's operation, at the position or,
 * for an O_APPEND file, at the end: the position follows the bytes
 * taken. The caller holds the position lock and, under it, the
 * vnode's data lock (files/calls.c, pos_lock), so the chunks of one
 * write call land one after the other with no other write between,
 * and an O_APPEND write's first chunk finds the end and its later
 * ones the end it made. A pwrite64 holds the data lock alone and
 * writes at its own offset (file_pos_word). */
uint64_t vfs_regfile_write(struct file *f, const void *buf, uint64_t n)
{
    struct vnode *v = f->v;
    if (v->ops->write == NULL)
        return ERR(EBADF);                           /* a read-only filesystem: the open refused writing,
                                                        so this is unreachable: the default */
    uint64_t *pos = file_pos_word(f);
    /* The emitted loop has already staged these bytes. While the
     * gate is closed, every other position user backs out. */
    if (v->ops->prepare_growth && file_growth(v->size, *pos, n, f->flags & O_APPEND))
        v->ops->prepare_growth(v, pos == &f->pos ? &f->pos_lock : NULL);
    uint64_t np = *pos;
    uint64_t got = v->ops->write(v, *pos, buf, n, (f->flags & O_APPEND) != 0, &np);
    if (IS_ERR(got))
        return got;
    if (got > n)
        panic("vfs: %s wrote %lu of %lu bytes", v->mnt->fs->name, got, n);   /* the vnode_ops contract */
    *pos = np;
    return got;
}

uint64_t vfs_regfile_lseek(struct file *f, uint64_t off, uint64_t whence)
{
    uint64_t base;
    switch (whence) {
    case 0: base = 0; break;                         /* SEEK_SET */
    case 1: base = f->pos; break;                    /* SEEK_CUR */
    case 2: base = f->v->size; break;                /* SEEK_END */
    default: return ERR(EINVAL);
    }
    uint64_t np = seek_pos(base, off);               /* files/pack.c: base moved by the signed off */
    if (np == UINT64_MAX)
        return ERR(EINVAL);                          /* a negative result, or one past INT64_MAX */
    f->pos = np;
    return np;
}

static const struct file_ops regfile_ops = {
    .read = vfs_regfile_read, .write = vfs_regfile_write, .lseek = vfs_regfile_lseek,
};

/* A directory's readdir: pack whole linux_dirent64 records from the
 * entry index f->pos. The record is written by files/pack.c's
 * dirent_pack, generated from files/pack.lean with the proof that it
 * stays inside buf's n bytes. */

static uint64_t dir_readdir(struct file *f, void *buf, uint64_t n)
{
    struct vnode *v = f->v;
    if (v->ops->readdir == NULL)
        return ERR(ENOTDIR);
    uint64_t done = 0;
    for (;;) {
        struct kdirent de;
        uint64_t pos = f->pos;
        uint64_t r = v->ops->readdir(v, &pos, &de);
        if (IS_ERR(r))
            return done != 0 ? done : r;
        if (r == 0)
            return done;                             /* the end */
        uint64_t reclen = dirent_pack(buf, done, n, de.ino, pos, de.type, de.name, de.namelen);
        if (reclen == 0)
            return done != 0 ? done : ERR(EINVAL);   /* Linux: the first record must fit */
        done += reclen;
        f->pos = pos;
    }
}

static uint64_t dir_lseek(struct file *f, uint64_t off, uint64_t whence)
{
    if (whence == 0) {
        f->pos = off;
        return off;
    }
    if (whence == 1) {
        uint64_t np = seek_pos(f->pos, off);         /* files/pack.c: f->pos moved by the signed off */
        if (np == UINT64_MAX)
            return ERR(EINVAL);                      /* a negative result, or one past INT64_MAX */
        f->pos = np;
        return np;
    }
    return ERR(EINVAL);
}

static uint64_t dir_read(struct file *f, void *buf, uint64_t n)
{
    (void)f; (void)buf; (void)n;
    return ERR(EISDIR);
}

static const struct file_ops dir_ops = {
    .read = dir_read, .readdir = dir_readdir, .lseek = dir_lseek,
};

/* --- Character devices ---------------------------------------------- */

void cdev_register(uint64_t major, const struct file_ops *ops)
{
    if (major >= CDEV_MAJOR_MAX)
        panic("cdev_register: major %lu", major);
    if (cdevs[major] != NULL)
        panic("cdev_register: major %lu registered twice", major);
    cdevs[major] = ops;
}

/* --- Opening a vnode ------------------------------------------------ */

/* O_PATH: a handle on the vnode and nothing else. */
static const struct file_ops path_ops = { 0 };

/* The file for an open of v: its operations by the vnode's type, a
 * directory's and a regular file's forwarding to the vnode's, a
 * character device's from the cdev table, a block device's from
 * blkdev_ops. No reference to v is taken here:
 * file_open_vnode (files/vnode.c) takes it, stores it and runs the
 * file's open. A regular file's filesystem is asked (vnode_ops.open)
 * once the file is made, with the open's flags, O_TRUNC among them
 * where the caller passed it (files/opencall.lean does, having
 * refused it for a filesystem with no open): the truncation is
 * after every refusal but a full descriptor table's, which Linux
 * finds before it truncates and this kernel after (syscall/ABI.md). */
struct file *file_for_vnode(struct vnode *v, uint64_t flags, uint64_t *err)
{
    const struct file_ops *ops;
    flags |= FILE_MODES(flags);
    bool writes = (flags & FILE_WRITE) != 0;
    bool access = false;
    bool asks = false;                               /* a regular file whose filesystem has an open */
    if (flags & O_PATH) {
        flags &= ~(FILE_READ | FILE_WRITE | O_NOATIME);
        ops = &path_ops;
    } else if (S_ISDIR(v->mode)) {
        if (writes) {
            *err = ERR(EISDIR);
            return NULL;
        }
        ops = v->ops->dir_fops != NULL ? v->ops->dir_fops : &dir_ops;
    } else if (S_ISREG(v->mode)) {
        if (writes && (!vnode_can_write(v) || vnode_rdonly(v))) {
            *err = ERR(EROFS);                       /* a filesystem with no write is read-only
                                                        (syscall/ABI.md): the initramfs; and a
                                                        read-only mount (vfs.h, vnode_rdonly) */
            return NULL;
        }
        ops = v->ops->reg_fops != NULL ? v->ops->reg_fops : &regfile_ops;
        asks = v->ops->open != NULL;
        access = writes || (flags & O_TRUNC);
    } else if (S_ISFIFO(v->mode) && v->ops->mkfifo != NULL) {
        ops = &fifo_ops;
        flags |= FILE_STREAM;
    } else if (S_ISBLK(v->mode)) {
        if (v->ops->nodev) {
            *err = ERR(EACCES);
            return NULL;
        }
        ops = &blkdev_ops;
    } else if (S_ISCHR(v->mode)) {
        uint64_t major = vnode_major(v);
        if (v->ops->nodev) {
            *err = ERR(EACCES);                      /* a daemon's device node names no device of ours */
            return NULL;
        }
        if (major >= CDEV_MAJOR_MAX || cdevs[major] == NULL) {
            *err = ERR(ENXIO);
            return NULL;
        }
        ops = cdevs[major];
        flags |= FILE_STREAM;
    } else if (S_ISLNK(v->mode)) {
        *err = ERR(ELOOP);                           /* a link resolved itself (O_NOFOLLOW): may_open */
        return NULL;
    } else {
        *err = ERR(ENXIO);                           /* socket nodes and unsupported kinds */
        return NULL;
    }
    struct file *f = file_new(ops, flags & ~(uint64_t)O_TRUNC, NULL);
    if (f == NULL) {
        *err = ERR(ENOMEM);
        return NULL;
    }
    /* Cover the filesystem's truncation, including FUSE SETATTR.
     * Only a writer transfers its unit to file_release, which also
     * runs on a later file_ops.open or descriptor install failure. */
    if (access && !vnode_access_try(v, true)) {
        *err = ERR(ETXTBSY);
        file_free(f);
        return NULL;
    }
    *err = asks ? v->ops->open(v, flags) : 0;
    if (access && (!writes || IS_ERR(*err)))
        vnode_access_put(v, true);
    if (IS_ERR(*err)) {
        file_free(f);
        return NULL;
    }
    return f;
}

/* --- Filesystems and mounts ----------------------------------------- */

void fs_register(struct fs_type *fs)
{
    fs->next = fs_types;
    fs_types = fs;
}

static struct fs_type *fs_find(const char *name)
{
    for (struct fs_type *t = fs_types; t != NULL; t = t->next)
        if (strncmp(t->name, name, 32) == 0)
            return t;
    return NULL;
}

uint64_t fs_find_user(const char *name, const struct fs_type **out, bool *subtype)
{
    if (name == NULL || !*name)
        return ERR(EINVAL);
    for (const struct fs_type *t = fs_types; t != NULL; t = t->next) {
        if (!t->ops->user_mount)
            continue;
        size_t n = strlen(t->name);
        if (strncmp(name, t->name, n) != 0)
            continue;
        if (name[n] != 0) {
            if (!t->subtype || name[n] != '.')
                continue;
            if (!name[n + 1])
                return ERR(EINVAL);
        }
        *out = t;
        *subtype = name[n] != 0;
        return 0;
    }
    return ERR(ENODEV);
}

/* A mount record for fs from the pool, claimed, its root and covered
 * words NULL (files/vnode_prims.h): the claim is a compare-and-swap
 * of its state, so two mounters never get one record. mount_make
 * (files/vnode.c, the root mount) or mount_add (files/mtabd.c) fills
 * the words. A record is used again after mount_free: its address
 * names whatever mount it is now, which is why mount_up, mount_down
 * and mount_remove look at its words again under the lock. */
struct mount *mount_alloc(const struct fs_type *fs, uint64_t *err)
{
    for (uint64_t i = 0; i < MOUNT_MAX; i++) {
        struct mount *m = &mount_pool[i];
        uint64_t free = 0;
        if (__atomic_compare_exchange_n(&m->state, &free, 1, false, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE)) {
            m->root_name[0] = 0;
            m->fs = fs;
            m->priv = NULL;
            m->expire = 0;
            m->rdonly = 0;                           /* the filesystem's mount may set it */
            m->dev = __atomic_fetch_add(&next_dev, 1, __ATOMIC_ACQ_REL);
            return m;
        }
    }
    *err = ERR(ENOSPC);                              /* MOUNT_MAX mounts: Linux's answer past fs.mount-max */
    return NULL;
}

/* The record back to the pool: its two words are NULL (mount_make's
 * refusal, mount_add's, or mount_remove's 0). */
void mount_free(struct mount *m)
{
    (void)__atomic_exchange_n(&m->state, 0, __ATOMIC_ACQ_REL);
}

/* The filesystem's answer to an unmount, under the mount lock
 * (files/mtabd.c's mount_remove; files/vfs.h, fs_ops). */
uint64_t mount_busy(struct mount *m)
{
    return m->fs->ops->busy == NULL ? 1 : m->fs->ops->busy(m);
}

uint64_t vfs_mount(const char *fsname, const void *source, uint64_t source_len, struct vnode *at)
{
    struct fs_type *fs = fs_find(fsname);
    if (fs == NULL)
        return ERR(ENODEV);
    if ((at == NULL) != (__atomic_load_n(&root_mount, __ATOMIC_ACQUIRE) == NULL))
        return ERR(EINVAL);                          /* the first mount is the root; later ones cover a vnode */
    uint64_t r = 0;
    if (at == NULL) {                                /* boot, one CPU: the record's words written once, for good */
        struct mount *m = mount_make(fs, source, source_len, NULL, &r);
        if (m == NULL)
            return r;
        __atomic_store_n(&root_mount, m, __ATOMIC_RELEASE);                              /* in the table's list since vfs_init */
        return 0;
    }
    struct mount *m = mount_alloc(fs, &r);
    if (m == NULL)
        return r;
    struct vnode *root = NULL;
    r = mount_fs(m, source, source_len, &root);      /* no lock held: a filesystem's mount may block */
    if (r != 0) {
        mount_free(m);
        return r;
    }
    r = mount_add(m, at, root);                      /* published, or refused with nothing changed (files/mtabd.c) */
    if (r != 0) {
        vnode_put(root);                             /* the reference the filesystem gave the mount */
        if (fs->ops->unmount != NULL)
            fs->ops->unmount(m);
        mount_free(m);
    }
    return r;
}

uint64_t vfs_umount(struct vnode *root)
{
    struct mount *m = mount_rooted_at(root);         /* a hint: mount_remove looks again under the lock */
    uint64_t r = m == NULL ? ERR(EINVAL) : mount_remove(m, root);
    vnode_put(root);                                 /* the caller's */
    if (r != 0)
        return r;
    /* The record is this thread's: unpublished, its two references
     * put. Nothing references a vnode of the mount but the filesystem
     * (its busy said so under the lock, and nothing has entered
     * since). */
    if (m->fs->ops->unmount != NULL)
        m->fs->ops->unmount(m);
    mount_free(m);
    return 0;
}

/* A FUSE daemon can ask procfs for the groups of its caller.
 * Looking up the covered name on that same daemon would deadlock.
 * Remember only a verified direct child of the filesystem root.
 * The mount pins the covered node, and its name cannot be moved
 * while covered. A pivot invalidates both changed bindings. */
void mount_remember(struct vnode *at, const char *path)
{
    if (!at->ops->page_handle || path[0] != '/')
        return;
    const char *name = path + 1;
    size_t len = strlen(name);
    if (!len || len > NAME_MAX || name[0] == '.')
        return;
    for (size_t i = 0; i < len; i++)
        if (name[i] == '/')
            return;
    struct vnode *root = at->mnt->root, *child;
    if (root->ops->lookup(root, name, len, &child))
        return;
    if (child == at) {
        adaptive_acquire(&mount_lock);
        struct mount *m = mount_covering(at);
        if (m)
            memcpy(m->root_name, name, len + 1);
        adaptive_release(&mount_lock);
    }
    vnode_put(child);
}

struct vnode *mount_child(struct vnode *dir, const char *name, uint64_t len)
{
    if (dir != dir->mnt->root || !len || len > NAME_MAX)
        return NULL;
    struct vnode *child = NULL;
    adaptive_acquire(&mount_lock);
    for (struct mount *m = mounts; m; m = m->next) {
        struct vnode *at = m->covered;
        if (at && at->mnt == dir->mnt && m->root_name[0] &&
            !memcmp(m->root_name, name, len) && !m->root_name[len]) {
            child = vnode_get(at);
            break;
        }
    }
    adaptive_release(&mount_lock);
    return child;
}

struct vnode *vfs_root(void)
{
    adaptive_acquire(&mount_lock);
    struct mount *m = __atomic_load_n(&root_mount, __ATOMIC_ACQUIRE);
    if (m == NULL)
        panic("vfs: nothing is mounted");
    struct vnode *v = mount_root_get(m);
    adaptive_release(&mount_lock);
    return v;
}

/* Under mount_lock each covered vnode pins the next mount up. */
static bool below_mount(struct mount *m, struct mount *ancestor)
{
    while (m != NULL && m != ancestor) {
        struct vnode *at = __atomic_load_n(&m->covered, __ATOMIC_ACQUIRE);
        m = at ? at->mnt : NULL;
    }
    return m == ancestor;
}

/* proc_lock keeps the group's share live. A shared context may be
 * visited more than once. Compare and replace under its own lock so
 * a concurrent chdir or chroot cannot be overwritten by a stale test. */
static void pivot_context(struct fscontext *fc, struct vnode *old, struct vnode *next)
{
    adaptive_acquire(&fc->lock);
    bool root = __atomic_load_n(&fc->root, __ATOMIC_ACQUIRE) == old;
    bool cwd = __atomic_load_n(&fc->cwd, __ATOMIC_ACQUIRE) == old;
    if (root)
        __atomic_store_n(&fc->root, vnode_get(next), __ATOMIC_RELEASE);
    if (cwd)
        __atomic_store_n(&fc->cwd, vnode_get(next), __ATOMIC_RELEASE);
    adaptive_release(&fc->lock);
    if (root)
        vnode_put(old);
    if (cwd)
        vnode_put(old);
}

/* All arguments pinned by the caller. Transfer the old mount's covered
 * reference (NULL at the namespace root) to the new mount. */
uint64_t vfs_pivot(struct vnode *old, struct vnode *next, struct vnode *put)
{
    struct mount *a = old->mnt, *b = next->mnt;
    if (!a || !b)
        return ERR(EINVAL);
    adaptive_acquire(&proc_lock);
    adaptive_acquire(&mount_lock);
    struct vnode *at = __atomic_load_n(&b->covered, __ATOMIC_ACQUIRE);
    struct vnode *parent = __atomic_load_n(&a->covered, __ATOMIC_ACQUIRE);
    uint64_t r = 0;
    if (a == b || put->mnt == a)
        r = ERR(EBUSY);
    else if (old != a->root || next != b->root || !at ||
             !below_mount(b, a) || !below_mount(put->mnt, b) ||
             put == put->mnt->root)
        r = ERR(EINVAL);
    else if (__atomic_exchange_n(&put->mounted, 1, __ATOMIC_ACQ_REL))
        r = ERR(EBUSY);
    else {
        a->root_name[0] = b->root_name[0] = 0;
        __atomic_store_n(&b->covered, parent, __ATOMIC_RELEASE);
        __atomic_store_n(&at->mounted, 0, __ATOMIC_RELEASE);
        __atomic_store_n(&a->covered, vnode_get(put), __ATOMIC_RELEASE);
        if (!parent)
            __atomic_store_n(&root_mount, b, __ATOMIC_RELEASE);
    }
    adaptive_release(&mount_lock);
    if (!r)
        for (struct proc *p = all_procs; p; p = p->next_all)
            if (p->fs)
                pivot_context(p->fs, old, next);
    adaptive_release(&proc_lock);
    if (!r)
        vnode_put(at);
    return r;
}

/* The mount that covers v and the mount v is the root of are
 * files/mtab.c's mount_covering and mount_rooted_at, generated from
 * files/mtab.lean (files/vnode_prims.h). */

/* --- Path resolution ------------------------------------------------ */

/* The walk itself is files/vnode.c's, generated from files/vnode.lean
 * with every reference it takes and drops: vfs_walk_step, one
 * component down from a directory with mounts crossed (".." at a
 * mount's root goes to the covered vnode's parent; a vnode a mount
 * covers is replaced by that mount's root; vfs_step is vfs_path_of's,
 * the same but for the crossing down), and vfs_walk, a path from a
 * vnode to a vnode, following symbolic links (vfs_walk_run, its loop).
 * What they read of the path's text is files/path.c's, generated
 * from files/path.lean (files/vnode_prims.h); the frames of the
 * links being followed are below. */

/* The walk's frames (files/vnode_prims.h has each contract; vnode.c's
 * vfs_walk makes them on its stack and vfs_walk_run pushes and pops).
 * Trusted: the model has the links as a list and not the texts. */
void walk_init(struct walk_frames *wf, bool umount)
{
    wf->umount = umount;
    wf->depth = 0;
    wf->dir = 0;
}

bool walk_last(const struct walk_frames *wf, bool want_last)
{
    return want_last || wf->depth != 0;
}

uint64_t walk_link(struct walk_frames *wf, const struct path_walk *ws, struct vnode *w, uint64_t wk, bool follow)
{
    /* vfs_walk_step has crossed any covering mount and holds w. Clear
     * before the next component, even if that lookup will fail. */
    struct mount *m = w->mnt;
    if (!wf->umount && m != NULL && __atomic_load_n(&m->expire, __ATOMIC_ACQUIRE))
        (void)__atomic_exchange_n(&m->expire, 0, __ATOMIC_ACQ_REL);

    bool slash = wk == PATH_LAST && *ws->end == '/';
    /* A component of a text below the one whose last component asked
     * for a directory: that text is read out, and with it the asking. */
    if (wf->dir != 0 && wf->depth + 1 < wf->dir)
        wf->dir = 0;
    if (slash && wf->dir == 0)
        wf->dir = wf->depth + 1;
    if (!S_ISLNK(w->mode))
        return 0;
    if (wk != PATH_LAST)
        return 1;
    return follow || slash || wf->depth != 0;
}

uint64_t walk_push(struct walk_frames *wf, struct path_walk *ws, struct vnode *w)
{
    if (wf->depth >= SYMLINK_MAX)
        panic("vfs: a walk with %lu frames open", wf->depth);   /* vfs_walk_run's count of links */
    if (w->link == NULL)
        panic("vfs: a link with no text");                      /* the vnode's link (files/vfs.h) */
    /* Account for the access only once we commit to following.
     * A zero-byte readlink touches atime without copying the text. */
    if (w->ops->readlink != NULL) {
        char unused;
        w->ops->readlink(w, &unused, 0);
    }
    wf->fr[wf->depth].rest = ws->p;
    wf->fr[wf->depth].link = w;
    wf->depth++;
    return path_begin(ws, w->link);
}

struct vnode *walk_drop(struct walk_frames *wf)
{
    if (wf->depth == 0)
        return NULL;
    wf->depth--;
    return wf->fr[wf->depth].link;
}

struct vnode *walk_pop(struct walk_frames *wf, struct path_walk *ws)
{
    struct vnode *lw = walk_drop(wf);
    if (lw != NULL)
        ws->p = wf->fr[wf->depth].rest;
    return lw;
}

uint64_t walk_wants_dir(const struct walk_frames *wf, struct vnode *cur)
{
    return wf->dir != 0 && !S_ISDIR(cur->mode);
}

/* The lookups. vfs_lookup and vfs_lookup_root pass vfs_walk their
 * caller's `follow`: whether a symbolic link that is the path's last
 * component is followed (PLAN.md, F4f: stat, faccessat, chdir, exec
 * and ordinary opens follow. lstat, newfstatat with
 * AT_SYMLINK_NOFOLLOW, readlinkat, O_NOFOLLOW and exclusive
 * creates leave the last link itself).
 * vfs_lookup_parent passes false: its caller acts on the name. A link
 * anywhere else in a path, and a last one before a slash, is
 * followed whatever is passed. */
/* A path is resolved by a thread, unmasked: never by a stub and never
 * in a masked stretch (concurrency/INVARIANTS.md, "No lock above the
 * core is touched masked"; files/INVARIANTS.md, "No file is resolved
 * in interrupt context"). Asserted at each entry, in every build: a
 * walk on the initramfs alone takes no lock, so the lock order's
 * check of an acquire (concurrency/lockorder.c) would not see it. */
static void resolves_unmasked(const char *what)
{
    if (!intr_enabled())
        panic("vfs: %s with interrupts masked", what);
}

bool cred_in_group(const struct credentials *c, uint32_t gid)
{
    if (gid == c->egid)
        return true;
    for (unsigned i = 0; i < c->ngroups; i++)
        if (gid == c->groups[i])
            return true;
    return false;
}

uint64_t vfs_dac(const struct credentials *c, const struct kstat *st, unsigned want)
{
    if (!c->euid)
        return (want & X_OK) && S_ISREG(st->mode) && !(st->mode & 0111) ? ERR(EACCES) : 0;
    unsigned shift = c->euid == st->uid ? 6 : cred_in_group(c, st->gid) ? 3 : 0;
    return ((st->mode >> shift) & want) == want ? 0 : ERR(EACCES);
}

/* Do not add remote GETATTR requests to privileged path walks.
 * Only access(2) and its relatives select the real IDs. */
uint64_t vfs_may(struct vnode *v, unsigned want, bool real)
{
    if (!want)
        return 0;
    if (!real && !(uint32_t)cred_effective() && (!(want & X_OK) || !S_ISREG(v->mode)))
        return 0;
    struct credentials c = cred_current();
    if (real) {
        c.euid = c.ruid;
        c.egid = c.rgid;
    }
    if (!c.euid)
        return (want & X_OK) && S_ISREG(v->mode) && !(v->mode & 0111) ? ERR(EACCES) : 0;
    struct kstat st;
    uint64_t r = vfs_getattr(v, &st);
    return r ? r : vfs_dac(&c, &st, want);
}

/* Same consuming contract as vfs_walk_step, including on denial.
 * Check the starting directory even for "." and "..". */
uint64_t vfs_search_step(struct vnode *dir, const char *name, uint64_t len,
                         struct vnode *root, struct vnode **out)
{
    if (S_ISDIR(dir->mode)) {
        uint64_t r = vfs_may(dir, X_OK, me()->access_real);
        if (r) {
            vnode_put(dir);
            return r;
        }
    }
    return vfs_walk_step(dir, name, len, root, out);
}

static uint64_t lookup_path(struct vnode *start, const char *path, bool follow, struct vnode **out, bool umount)
{
    resolves_unmasked("vfs_lookup");
    struct proc *pr = me()->proc;
    if (pr == NULL || pr->fs == NULL)
        return ERR(EPERM);
    struct vnode *root = fscontext_root(pr->fs);
    struct vnode *cur = start != NULL ? vnode_get(start) : fscontext_cwd(pr->fs);
    uint64_t r = vfs_walk(cur, root, path, true, follow, out, NULL, NULL, umount);
    vnode_put(root);
    return r;
}

uint64_t vfs_lookup(struct vnode *start, const char *path, bool follow, struct vnode **out)
{
    return lookup_path(start, path, follow, out, false);
}

uint64_t vfs_lookup_umount(const char *path, bool follow, struct vnode **out)
{
    return lookup_path(NULL, path, follow, out, true);
}

/* The kernel's own lookup, from the namespace's root, for a caller
 * with no group (boot). */
uint64_t vfs_lookup_root(const char *path, bool follow, struct vnode **out)
{
    resolves_unmasked("vfs_lookup_root");
    struct vnode *root = vfs_root();
    uint64_t r = vfs_walk(vnode_get(root), root, path, true, follow, out, NULL, NULL, false);
    vnode_put(root);
    return r;
}

uint64_t vfs_lookup_parent(struct vnode *start, const char *path, struct vnode **dir,
                           const char **name, uint64_t *namelen)
{
    resolves_unmasked("vfs_lookup_parent");
    struct proc *pr = me()->proc;
    if (pr == NULL || pr->fs == NULL)
        return ERR(EPERM);
    struct vnode *root = fscontext_root(pr->fs);
    struct vnode *cur = start != NULL ? vnode_get(start) : fscontext_cwd(pr->fs);
    uint64_t r = vfs_walk(cur, root, path, false, false, dir, name, namelen, false);
    vnode_put(root);
    return r;
}

/* The inode number dir's listing has for child. Where child is a
 * mount's root, vfs_step's ".." crossed up from it to the vnode the
 * mount covers before it looked up the parent, so the parent lists
 * the covered vnode, not the root: the number is the covered
 * vnode's, through every mount stacked there. Read under the mount
 * lock, where a covered word that is not NULL names a vnode the
 * mount still holds a reference to (mount_remove clears the word
 * under the lock and puts the vnode after it). No reference is
 * taken; a mount made or undone beside the call changes only which
 * number is answered, and a mount undone before the step answers
 * child's own. Bounded by MOUNT_MAX crossings. */
static uint64_t listed_ino(struct vnode *child)
{
    struct vnode *c = child;
    adaptive_acquire(&mount_lock);
    for (int k = 0; k < MOUNT_MAX; k++) {
        struct mount *m = c->mnt;
        if (m == NULL || __atomic_load_n(&m->root, __ATOMIC_ACQUIRE) != c)
            break;
        struct vnode *x = __atomic_load_n(&m->covered, __ATOMIC_ACQUIRE);
        if (x == NULL)
            break;
        c = x;
    }
    uint64_t ino = c->ino;
    adaptive_release(&mount_lock);
    return ino;
}

/* The name of child in dir, by reading the directory: the only way
 * back from a vnode to its name without a name cache. */
static uint64_t name_in(struct vnode *dir, struct vnode *child, struct kdirent *de)
{
    if (dir == child)                              /* reached a root outside the process root */
        return ERR(ENOENT);
    if (!dir->ops->readdir)                         /* no reverse lookup without an open handle */
        return ERR(ENOENT);
    uint64_t ino = listed_ino(child);
    uint64_t pos = 0;
    for (;;) {
        uint64_t r = dir->ops->readdir(dir, &pos, de);
        if (IS_ERR(r))
            return r;
        if (r == 0)
            return ERR(ENOENT);
        if (de->ino == ino && !(de->namelen == 1 && de->name[0] == '.') &&
            !(de->namelen == 2 && de->name[0] == '.' && de->name[1] == '.'))
            return 0;
    }
}

uint64_t vfs_path_of(struct vnode *v, char *buf, uint64_t n)
{
    resolves_unmasked("vfs_path_of");
    struct proc *pr = me()->proc;
    if (pr == NULL || pr->fs == NULL)
        return ERR(EPERM);
    struct vnode *root = fscontext_root(pr->fs);
    char tmp[PATH_MAX_KERNEL];
    uint64_t end = sizeof tmp;                       /* the path is built from the end */
    tmp[--end] = 0;
    struct vnode *cur = vnode_get(v);
    uint64_t r = 0;
    while (cur != root) {
        struct vnode *parent = NULL;
        r = vfs_step(vnode_get(cur), "..", 2, root, &parent);
        if (IS_ERR(r))
            break;
        struct kdirent de;
        r = name_in(parent, cur, &de);
        if (IS_ERR(r)) {
            vnode_put(parent);
            break;
        }
        uint64_t ne = path_prepend(tmp, end, de.name, de.namelen);
        if (ne == UINT64_MAX) {
            vnode_put(parent);
            r = ERR(ERANGE);
            break;
        }
        end = ne;
        vnode_put(cur);
        cur = parent;
    }
    vnode_put(cur);
    vnode_put(root);
    if (IS_ERR(r))
        return r;
    end = path_root(tmp, end);                       /* the root itself is "/" */
    uint64_t len = path_out(buf, n, tmp, end);       /* with the NUL */
    if (len == 0)
        return ERR(ERANGE);
    return len;
}

uint64_t vfs_getattr(struct vnode *v, struct kstat *st)
{
    memset(st, 0, sizeof *st);
    st->dev = v->mnt != NULL ? v->mnt->dev : 0;
    st->ino = v->ino;
    st->nlink = v->nlink;
    st->mode = v->mode;
    st->rdev = v->rdev;
    st->size = v->size;
    st->blksize = 4096;
    st->blocks = (v->size + 511) / 512;
    if (v->ops->getattr != NULL)
        return v->ops->getattr(v, st);
    return 0;
}

uint64_t vfs_statfs(struct vnode *v, struct kstatfs *st)
{
    memset(st, 0, sizeof *st);
    struct mount *m = v->mnt;
    if (m == NULL || m->fs->ops->statfs == NULL)
        return ERR(ENOSYS);
    uint64_t r = m->fs->ops->statfs(v, st);
    if (IS_ERR(r))
        return r;
    if (st->frsize == 0)
        st->frsize = st->bsize;
    st->flags |= ST_VALID;
    return 0;
}

/* --- The chunk primitives behind rw.c (files/rw_prims.h) ----------- */

static uint8_t *chunk(void) { return me()->exec->chunk; }

/* The file's read into the chunk buffer: at most k bytes, or an error
 * in *err. */
static uint64_t read_chunk(struct file *f, uint64_t k, uint64_t *err)
{
    if (k > SYS_WRITE_MAX)
        panic("file_read_peek: %lu bytes", k);
    if (f->ops->read == NULL) {
        *err = ERR(EBADF);
        return 0;
    }
    uint64_t got = f->ops->read(f, chunk(), k);
    if (IS_ERR(got)) {
        *err = got;
        return 0;
    }
    if (got > k)
        panic("file_read_peek: an implementation delivered %lu of %lu bytes", got, k);
    *err = 0;
    return got;
}

/* Whether a read of f would find something now, or end: a file with
 * no poll operation never waits. A record or staged read continues
 * from this call's bytes, returning zero when exhausted. Poll only
 * describes what a new call could take. */
static bool read_ready(struct file *f)
{
    if ((f->flags & FILE_RECORD) || f->ops->staged_read || f->ops->poll == NULL)
        return true;
    return (f->ops->poll(f) & (POLLIN | POLLHUP | POLLERR)) != 0;
}

/* rw.lean's peek (PLAN.md, p3): the next chunk of the current piece
 * into the chunk buffer, `off` bytes into the piece, at most k bytes,
 * with `want` bytes still wanted by the call; *end when the bytes end
 * the piece, *fin when the call should stop after them. A file with a
 * peek of its own (a pipe's read end: its pieces are its buffers', the
 * rest of the oldest record or of `want`, files/pipe2.lean) answers
 * itself, and waits only for the call's first byte (`first`), as the
 * reference kernel's pipe_read; an error (EAGAIN, a signal) is the
 * call's. Any other file: its pieces are one chunk, consumed by its
 * read as delivered (so `off` is 0 and *end is 1), and a short chunk
 * stops the call; past the call's first byte a file that could wait is
 * read only when its poll says it would not, and otherwise the call
 * stops with what it has. TCP defers consumption through the last
 * copy. Record files and staged streams can always finish the
 * current reply without waiting (read_ready above). */
uint64_t file_read_peek(struct file *f, uint64_t off, uint64_t k, uint64_t want, uint64_t first,
                        uint64_t *end, uint64_t *fin, uint64_t *err)
{
    if (k > SYS_WRITE_MAX || k > want)
        panic("file_read_peek: %lu into a piece, %lu of %lu bytes", off, k, want);
    if (f->ops->peek != NULL) {
        uint64_t got = f->ops->peek(f, chunk(), off, k, want, first, end);
        *fin = 0;
        if (IS_ERR(got)) {
            *err = got;
            return 0;
        }
        if (got > k || *end > 1)
            panic("file_read_peek: a peek delivered %lu of %lu bytes, end %lu", got, k, *end);
        *err = 0;
        return got;
    }
    if (off != 0)
        panic("file_read_peek: %lu into a piece of one chunk", off);
    *end = 1;
    if (!first && !read_ready(f)) {
        *fin = 1;
        *err = 0;
        return 0;
    }
    uint64_t got = read_chunk(f, k, err);
    *fin = got < k;
    return got;
}

/* The piece just copied out is the program's: `n` bytes, taken from a
 * file with a peek of its own (a pipe's commit: the ring's bytes, the
 * record's, the record once empty; the writers woken). TCP counts
 * copied chunks toward one reply. Other reads consume on delivery. */
void file_read_commit(struct file *f, uint64_t n)
{
    if (n > SYS_WRITE_MAX && f->ops->peek == NULL)
        panic("file_read_commit: a piece of %lu bytes", n);
    if (f->ops->commit != NULL)
        f->ops->commit(f, n);
}

/* After a copy out of the chunk that left `left` of its `got` bytes
 * uncopied (files/rw.lean, `faulted`): what of the open piece (`pend`
 * bytes copied before this chunk, and this chunk) the read counts. A
 * file with a peek of its own: none, the piece stays in it whole (a
 * pipe's buffer, as the reference kernel leaves it). Every other
 * file's piece is one chunk (`pend` is 0): the bytes copied, the
 * reference kernel's count for a regular file, a terminal and
 * /dev/zero; a positioned file is given the rest back, its position
 * moved back over the bytes not copied, under the position lock
 * sys_read holds across vfs_read_user, so the next read starts at the
 * first byte the program did not get. None for a file whose read is
 * whole or not at all (FILE_RECORD, FILE_WHOLE: a record, an
 * eventfd's count), whose partial copy is EFAULT there. TCP replaces
 * a partial count with EFAULT at call end and retains the reply. */
uint64_t file_read_keep(struct file *f, uint64_t pend, uint64_t got, uint64_t left)
{
    if (left == 0 || left > got)
        panic("file_read_keep: %lu of %lu bytes left, %lu before", left, got, pend);
    if (f->ops->peek != NULL)
        return 0;
    if (pend != 0)
        panic("file_read_keep: %lu bytes before a piece of one chunk", pend);
    if ((f->flags & (FILE_RECORD | FILE_WHOLE)) != 0)
        return 0;
    if ((f->flags & FILE_STREAM) == 0)
        *file_pos_word(f) -= left;
    return got - left;
}

/* A call's bracket (files/rw.lean): a file's call_begin and call_end
 * around the whole read or write (a pipe's call mutex, both ends',
 * as the reference kernel's pipe mutex), and a large record's gather. */
void file_read_begin(struct file *f)
{
    if (f->ops->call_begin != NULL)
        f->ops->call_begin(f);
}

void file_read_end(struct file *f)
{
    if (f->ops->call_end != NULL)
        f->ops->call_end(f);
}

static bool gather_pieces(struct file *f, uint64_t n)
{
    return (f->ops->gather_write && n > PIPE_BUF) || (f->ops->batch_write && n > SYS_WRITE_MAX);
}

void file_write_begin(struct file *f, uint64_t n)
{
    if (gather_pieces(f, n))
        record_begin(f, n);
    if (f->ops->call_begin != NULL)
        f->ops->call_begin(f);
}

uint64_t file_write_end(struct file *f, uint64_t n, uint64_t ret)
{
    if (gather_pieces(f, n))
        ret = record_end(f, n, ret);
    if (f->ops->call_end != NULL)
        f->ops->call_end(f);
    return ret;
}

/* A write's copy in faulted, `n` bytes of the call not yet written: the
 * file's answer (a pipe's pipe_write_fault: EPIPE with no reader,
 * EFAULT where the bytes would have merged, else, once a slot is free,
 * an empty record and EFAULT). Batched files can accept the copied
 * prefix. Other files return EFAULT. */
uint64_t file_write_fault(struct file *f, uint64_t n, uint64_t done, struct frame *fr, uint64_t copied)
{
    struct copy_attempt *a = me()->copy_attempt;
    if (!done && !f->ops->batch_write && a && a->retry && a->len)
        return ERR(EFAULT); /* defer pipe effects until the final attempt */
    if (f->ops->batch_write && copied) {
        if (fr != FRAME_NONE)
            return record_append(f, frame_virt(fr), copied);
        uint64_t err;
        uint64_t got = file_write_chunk(f, copied, &err);
        return err ? err : got;
    }
    if (f->ops->write_fault != NULL) {
        uint64_t r = f->ops->write_fault(f, n);
        if (!IS_ERR(r))
            panic("file_write_fault: an implementation answered %lu", r);
        return r;
    }
    return ERR(EFAULT);
}

/* getdents64's: none. A directory's position counts records, not
 * bytes, and the chunk's records were packed from it: the call ends
 * at the fault as before (EFAULT, or the count copied before the
 * chunk). */
uint64_t file_getdents_keep(struct file *f, uint64_t pend, uint64_t got, uint64_t left)
{
    f->pos = me()->copy_attempt->cookie;
    if (pend != 0 || left == 0 || left > got)
        panic("file_getdents_keep: %lu of %lu bytes left, %lu before", left, got, pend);
    return 0;
}

void file_save_cookie(struct file *f)
{
    if (me()->copy_attempt)
        me()->copy_attempt->cookie = f->pos;
}

/* getdents64's chunk: whole records, at most k bytes. Each chunk is a
 * piece of its own (*end) and a short one stops the call (*fin). */
uint64_t file_getdents_chunk(struct file *f, uint64_t k, uint64_t *end, uint64_t *fin,
                             uint64_t *err)
{
    if (k > SYS_WRITE_MAX)
        panic("file_getdents_chunk: %lu bytes", k);
    *end = 1;
    *fin = 1;
    if (f->ops->readdir == NULL) {
        *err = ERR(ENOTDIR);
        return 0;
    }
    file_save_cookie(f);
    uint64_t got = f->ops->readdir(f, chunk(), k);
    if (IS_ERR(got)) {
        *err = got;
        return 0;
    }
    if (got > k)
        panic("file_getdents_chunk: an implementation packed %lu of %lu bytes", got, k);
    *err = 0;
    *fin = got < k;
    return got;
}

uint64_t file_write_chunk(struct file *f, uint64_t k, uint64_t *err)
{
    if (k > SYS_WRITE_MAX)
        panic("file_write_chunk: %lu bytes", k);
    if (f->ops->write == NULL) {
        *err = ERR(EBADF);
        return 0;
    }
    uint64_t got = f->ops->write(f, chunk(), k);
    if (IS_ERR(got)) {
        *err = got;
        return 0;
    }
    if (got > k)
        panic("file_write_chunk: an implementation accepted %lu of %lu bytes", got, k);
    *err = 0;
    return got;
}

/* The chunk's copies to and from user memory, vfs_copy_out_chunk and
 * vfs_copy_in_chunk, are emitted (syscall/ucopy.c, from
 * syscall/ucopy.lean). */

/* --- A write's stage      (files/vfs.h; files/rw.lean) -------------- */

_Static_assert(PIPE_BUF == RECORD_PART && PIPE_BUF <= FRAME_SIZE, "each full piece fills one record part");

uint64_t file_stages_write(struct file *f)
{
    return f->ops->batch_write || f->ops == &fifo_ops || (f->flags & FILE_RECORD) != 0 ||
           ((f->flags & FILE_STREAM) != 0 && __atomic_load_n(&f->v, __ATOMIC_ACQUIRE) == NULL);
}

uint64_t file_write_stage(struct file *f, struct frame *fr, uint64_t k, uint64_t n, uint64_t *err)
{
    if (k > PIPE_BUF)
        panic("file_write_stage: %lu bytes", k);
    if (fr == FRAME_NONE)
        panic("file_write_stage: no frame");
    if (f->ops->write == NULL) {
        *err = ERR(EBADF);
        return 0;
    }
    uint64_t got = gather_pieces(f, n)
                 ? record_append(f, frame_virt(fr), k) : f->ops->write(f, frame_virt(fr), k);
    if (IS_ERR(got)) {
        *err = got;
        return 0;
    }
    if (got > k)
        panic("file_write_stage: an implementation accepted %lu of %lu bytes", got, k);
    *err = 0;
    return got;
}

/* The stage's copy from user memory, vfs_copy_in_stage, is emitted
 * (syscall/ucopy.c, from syscall/ucopy.lean). */

void vfs_init(void)
{
    extern void initramfs_register(void);
    extern void memdev_init(void);
    extern void consdev_init(void);
    extern void netdev_init(void);
    extern void tmpfs_register(void);
    for (uint64_t i = 0; i < MOUNT_MAX; i++)         /* the table's list, for good: one CPU, nothing reads it yet */
        mount_link(&mount_pool[i]);
    initramfs_register();
    fusefs_register();                               /* "fuse": files/fuse_mount.c */
    tmpfs_register();                                /* "tmpfs": files/tmpfs.c */
    procfs_register();
    devpts_register();
    memdev_init();
    consdev_init();
    netdev_init();
}
