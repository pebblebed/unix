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
 * after boot under the mount lock (class mount) by files/mtabd.c,
 * generated from files/mtabd.lean with the proof, and read without a
 * lock by files/mtab.c's two readers (files/INVARIANTS.md, "The mount
 * table after boot"); this file makes a mount and unmakes one around
 * those (vfs_mount, vfs_umount) and holds the records (mount_alloc,
 * mount_free). A positioned file's position is under its pos_lock (class
 * file), held by the caller around one whole read, write, readdir or
 * lseek (files/calls.c), so two threads sharing a file see each
 * other's operations whole, as on Linux. No operation of this file
 * takes a lock of a layer above files (concurrency/LOCKORDER). */
#include <stddef.h>
#include "files/vfs.h"
#include "files/rw_prims.h"
#include "files/vnode_prims.h"
#include "files/pack_prims.h"
#include "files/mtab_prims.h"
#include "syscall/syscall.h"
#include "threads/thread.h"
#include "threads/thread_prims.h"
#include "scheduler/ccb.h"
#include "proc/proc.h"
#include "files/fd.h"
#include "memory_management/slab_alloc/slab.h"
#include "arch/x86_64/hal/user.h"
#include "lib/string.h"
#include "lib/panic.h"
#include "memory_management/page_alloc/frame.h"
#include "files/pipe_prims.h"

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
    kfree(f);
}

/* --- Regular files and directories over the vnode's operations ------ */

/* The word a regular file's read or write moves through: the
 * calling thread's pread64 or pwrite64 offset while it has one
 * (threads/thread.h, exec_buf::pio_on; files/calls.c), else the open
 * file's position, which the caller then holds the position lock of. */
static uint64_t *pos_word(struct file *f)
{
    struct exec_buf *e = me()->exec;
    return e != NULL && e->pio_on ? &e->pio_off : &f->pos;
}

static uint64_t regfile_read(struct file *f, void *buf, uint64_t n)
{
    struct vnode *v = f->v;
    if (v->ops->read == NULL)
        return ERR(EINVAL);
    uint64_t *pos = pos_word(f);
    uint64_t got = v->ops->read(v, *pos, buf, n);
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
 * writes at its own offset (pos_word). */
static uint64_t regfile_write(struct file *f, const void *buf, uint64_t n)
{
    struct vnode *v = f->v;
    if (v->ops->write == NULL)
        return ERR(EBADF);                           /* a read-only filesystem: the open refused writing,
                                                        so this is unreachable: the default */
    uint64_t *pos = pos_word(f);
    uint64_t np = *pos;
    uint64_t got = v->ops->write(v, *pos, buf, n, (f->flags & O_APPEND) != 0, &np);
    if (IS_ERR(got))
        return got;
    if (got > n)
        panic("vfs: %s wrote %lu of %lu bytes", v->mnt->fs->name, got, n);   /* the vnode_ops contract */
    *pos = np;
    return got;
}

static uint64_t regfile_lseek(struct file *f, uint64_t off, uint64_t whence)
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
    .read = regfile_read, .write = regfile_write, .lseek = regfile_lseek,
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
 * device's from the cdev table. No reference to v is taken here:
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
    bool asks = false;                               /* a regular file whose filesystem has an open */
    if (flags & O_PATH) {
        flags &= ~(FILE_READ | FILE_WRITE);
        ops = &path_ops;
    } else if (S_ISDIR(v->mode)) {
        if (writes) {
            *err = ERR(EISDIR);
            return NULL;
        }
        ops = v->ops->dir_fops != NULL ? v->ops->dir_fops : &dir_ops;
    } else if (S_ISREG(v->mode)) {
        if (writes && v->ops->write == NULL) {
            *err = ERR(EROFS);                       /* a filesystem with no write is read-only
                                                        (syscall/ABI.md): the initramfs */
            return NULL;
        }
        ops = v->ops->reg_fops != NULL ? v->ops->reg_fops : &regfile_ops;
        asks = v->ops->open != NULL;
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
        *err = ERR(ENXIO);                           /* a fifo: not openable here */
        return NULL;
    }
    struct file *f = file_new(ops, flags & ~(uint64_t)O_TRUNC, NULL);
    *err = f != NULL ? 0 : ERR(ENOMEM);
    if (f != NULL && asks) {                         /* vnode_ops.open: O_TRUNC is the filesystem's to do */
        *err = v->ops->open(v, flags);
        if (IS_ERR(*err)) {
            file_free(f);
            return NULL;
        }
        *err = 0;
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
            m->fs = fs;
            m->priv = NULL;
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
    if ((at == NULL) != (root_mount == NULL))
        return ERR(EINVAL);                          /* the first mount is the root; later ones cover a vnode */
    uint64_t r = 0;
    if (at == NULL) {                                /* boot, one CPU: the record's words written once, for good */
        struct mount *m = mount_make(fs, source, source_len, NULL, &r);
        if (m == NULL)
            return r;
        root_mount = m;                              /* in the table's list since vfs_init */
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

struct vnode *vfs_root(void)
{
    if (root_mount == NULL)
        panic("vfs: nothing is mounted");
    return mount_root_get(root_mount);
}

/* The mount that covers v and the mount v is the root of are
 * files/mtab.c's mount_covering and mount_rooted_at, generated from
 * files/mtab.lean (files/vnode_prims.h). */

/* --- Path resolution ------------------------------------------------ */

/* The walk itself is files/vnode.c's, generated from files/vnode.lean
 * with every reference it takes and drops: vfs_step, one component
 * down from a directory with mounts crossed (".." at a mount's root
 * goes to the covered vnode's parent; a vnode a mount covers is
 * replaced by that mount's root), and vfs_walk, a path from a vnode
 * to a vnode, following symbolic links (vfs_walk_run, its loop).
 * What they read of the path's text is files/path.c's, generated
 * from files/path.lean (files/vnode_prims.h); the frames of the
 * links being followed are below. */

/* The walk's frames (files/vnode_prims.h has each contract; vnode.c's
 * vfs_walk makes them on its stack and vfs_walk_run pushes and pops).
 * Trusted: the model has the links as a list and not the texts. */
void walk_init(struct walk_frames *wf)
{
    wf->depth = 0;
    wf->dir = 0;
}

bool walk_last(const struct walk_frames *wf, bool want_last)
{
    return want_last || wf->depth != 0;
}

uint64_t walk_link(struct walk_frames *wf, const struct path_walk *ws, struct vnode *w, uint64_t wk, bool follow)
{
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
 * and open without O_NOFOLLOW follow; lstat, newfstatat with
 * AT_SYMLINK_NOFOLLOW, readlinkat and open with O_NOFOLLOW do not).
 * vfs_lookup_parent passes false: its caller acts on the name. A link
 * anywhere else in a path, and a last one before a slash, is
 * followed whatever is passed. */
uint64_t vfs_lookup(struct vnode *start, const char *path, bool follow, struct vnode **out)
{
    struct proc *pr = me()->proc;
    if (pr == NULL || pr->fs == NULL)
        return ERR(EPERM);
    struct vnode *root = fscontext_root(pr->fs);
    struct vnode *cur = start != NULL ? vnode_get(start) : fscontext_cwd(pr->fs);
    uint64_t r = vfs_walk(cur, root, path, true, follow, out, NULL, NULL);
    vnode_put(root);
    return r;
}

/* The kernel's own lookup, from the namespace's root, for a caller
 * with no group (boot). */
uint64_t vfs_lookup_root(const char *path, bool follow, struct vnode **out)
{
    struct vnode *root = vfs_root();
    uint64_t r = vfs_walk(vnode_get(root), root, path, true, follow, out, NULL, NULL);
    vnode_put(root);
    return r;
}

uint64_t vfs_lookup_parent(struct vnode *start, const char *path, struct vnode **dir,
                           const char **name, uint64_t *namelen)
{
    struct proc *pr = me()->proc;
    if (pr == NULL || pr->fs == NULL)
        return ERR(EPERM);
    struct vnode *root = fscontext_root(pr->fs);
    struct vnode *cur = start != NULL ? vnode_get(start) : fscontext_cwd(pr->fs);
    uint64_t r = vfs_walk(cur, root, path, false, false, dir, name, namelen);
    vnode_put(root);
    return r;
}

/* The name of child in dir, by reading the directory: the only way
 * back from a vnode to its name without a name cache. */
static uint64_t name_in(struct vnode *dir, struct vnode *child, struct kdirent *de)
{
    uint64_t pos = 0;
    for (;;) {
        uint64_t r = dir->ops->readdir(dir, &pos, de);
        if (IS_ERR(r))
            return r;
        if (r == 0)
            return ERR(ENOENT);
        if (de->ino == child->ino && !(de->namelen == 1 && de->name[0] == '.') &&
            !(de->namelen == 2 && de->name[0] == '.' && de->name[1] == '.'))
            return 0;
    }
}

uint64_t vfs_path_of(struct vnode *v, char *buf, uint64_t n)
{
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

uint64_t file_read_chunk(struct file *f, uint64_t k, uint64_t *err)
{
    if (k > SYS_WRITE_MAX)
        panic("file_read_chunk: %lu bytes", k);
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
        panic("file_read_chunk: an implementation delivered %lu of %lu bytes", got, k);
    *err = 0;
    return got;
}

/* After a copy out of the chunk that left `left` of its `got` bytes
 * uncopied (files/rw.lean, `faulted`): what of the chunk the read
 * counts. The bytes copied, the reference kernel's count for a
 * regular file, a terminal and /dev/zero; a positioned file is given
 * the rest back, its position moved back over the bytes not copied,
 * under the position lock sys_read holds across vfs_read_user, so the
 * next read starts at the first byte the program did not get. None
 * for a file whose read is whole or not at all (FILE_RECORD,
 * FILE_WHOLE: a record, an eventfd's count), whose partial copy is
 * EFAULT there. A stream's bytes not copied are gone, as the
 * reference kernel's terminal and eventfd lose them; a pipe's too,
 * for now (PLAN.md, p2). */
uint64_t file_read_keep(struct file *f, uint64_t got, uint64_t left)
{
    if (left == 0 || left > got)
        panic("file_read_keep: %lu of %lu bytes left", left, got);
    if ((f->flags & (FILE_RECORD | FILE_WHOLE)) != 0)
        return 0;
    if ((f->flags & FILE_STREAM) == 0)
        f->pos -= left;
    return got - left;
}

/* getdents64's: none. A directory's position counts records, not
 * bytes, and the chunk's records were packed from it: the call ends
 * at the fault as before (EFAULT, or the count copied before the
 * chunk). */
uint64_t file_getdents_keep(struct file *f, uint64_t got, uint64_t left)
{
    (void)f;
    if (left == 0 || left > got)
        panic("file_getdents_keep: %lu of %lu bytes left", left, got);
    return 0;
}

uint64_t file_getdents_chunk(struct file *f, uint64_t k, uint64_t *err)
{
    if (k > SYS_WRITE_MAX)
        panic("file_getdents_chunk: %lu bytes", k);
    if (f->ops->readdir == NULL) {
        *err = ERR(ENOTDIR);
        return 0;
    }
    uint64_t got = f->ops->readdir(f, chunk(), k);
    if (IS_ERR(got)) {
        *err = got;
        return 0;
    }
    if (got > k)
        panic("file_getdents_chunk: an implementation packed %lu of %lu bytes", got, k);
    *err = 0;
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

/* --- A pipe write's stage (files/vfs.h; files/rw.lean) -------------- */

_Static_assert(PIPE_BUF <= FRAME_SIZE, "a stage frame holds a piece of PIPE_BUF");

bool file_is_regfile(struct file *f)
{
    return f->ops == &regfile_ops;
}

uint64_t file_is_pipe(struct file *f)
{
    return ((f->flags & FILE_STREAM) != 0 && __atomic_load_n(&f->v, __ATOMIC_ACQUIRE) == NULL) ||
           (f->flags & FILE_RECORD) != 0;
}

uint64_t file_write_stage(struct file *f, struct frame *fr, uint64_t k, uint64_t *err)
{
    if (k > PIPE_BUF)
        panic("file_write_stage: %lu bytes", k);
    if (fr == FRAME_NONE)
        panic("file_write_stage: no frame");
    if (f->ops->write == NULL) {
        *err = ERR(EBADF);
        return 0;
    }
    uint64_t got = f->ops->write(f, frame_virt(fr), k);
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
    extern void fusefs_register(void);
    extern void tmpfs_register(void);
    for (uint64_t i = 0; i < MOUNT_MAX; i++)         /* the table's list, for good: one CPU, nothing reads it yet */
        mount_link(&mount_pool[i]);
    initramfs_register();
    fusefs_register();                               /* "fuse": files/fuse_mount.c */
    tmpfs_register();                                /* "tmpfs": files/tmpfs.c */
    memdev_init();
    consdev_init();
    netdev_init();
}
