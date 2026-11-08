/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The VFS core (files/vfs.h, files/INVARIANTS.md): the filesystem
 * registry and the mount table, vnode and file references, the
 * operations of regular files and directories over a filesystem's
 * vnode_ops, the character-device table, path resolution, and the
 * chunk primitives behind the emitted copies (rw.c). Trusted C.
 *
 * References. A vnode's count is held by every open file over it,
 * by every filesystem context's root and cwd, by every mount, and
 * transiently by a path walk; a file's by every descriptor naming
 * it (files/fd.c) and transiently by a caller inside an operation.
 * Both are moved by read-modify-writes and released at zero, by
 * whoever dropped the last one, with no lock held (root
 * INVARIANTS.md, "Memory safety"). A filesystem's vnodes live as
 * long as the filesystem's own structures say (the initramfs's for
 * the kernel's life: its release is a no-op), so the count's zero
 * is the filesystem's to act on.
 *
 * Locks. The mount table and the registry are written at boot, by
 * one CPU, before any thread opens a file, and read without a lock
 * afterwards (a mount after boot is a later item and brings its
 * lock). A positioned file's position is under its pos_lock (class
 * file), held by the caller around one whole read, write, readdir or
 * lseek (files/calls.c), so two threads sharing a file see each
 * other's operations whole, as on Linux. No operation of this file
 * takes a lock of a layer above files (concurrency/LOCKORDER). */
#include <stddef.h>
#include "files/vfs.h"
#include "files/rw_prims.h"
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

static struct fs_type *fs_types;
static struct mount *mounts;                         /* the root mount first */
static struct mount *root_mount;
static uint64_t next_dev = 1;
static const struct file_ops *cdevs[CDEV_MAJOR_MAX];

static struct thread *me(void) { return this_ccb()->current; }

/* --- References ----------------------------------------------------- */

struct vnode *vnode_get(struct vnode *v)
{
    __atomic_fetch_add(&v->refs, 1, __ATOMIC_ACQ_REL);
    return v;
}

void vnode_put(struct vnode *v)
{
    if (__atomic_fetch_sub(&v->refs, 1, __ATOMIC_ACQ_REL) != 1)
        return;
    if (v->ops->release != NULL)
        v->ops->release(v);
}

struct file *file_get(struct file *f)
{
    __atomic_fetch_add(&f->refs, 1, __ATOMIC_ACQ_REL);
    return f;
}

void file_put(struct file *f)
{
    if (__atomic_fetch_sub(&f->refs, 1, __ATOMIC_ACQ_REL) != 1)
        return;
    if (f->ops->release != NULL)
        f->ops->release(f);
    if (f->v != NULL)
        vnode_put(f->v);
    kfree(f);
}

struct file *file_new(const struct file_ops *ops, uint64_t flags, void *priv)
{
    struct file *f = kmalloc(sizeof *f);
    if (f == NULL)
        return NULL;
    memset(f, 0, sizeof *f);
    f->ops = ops;
    f->flags = flags;
    f->refs = 1;
    f->pos_lock = (struct adaptive)ADAPTIVE_INIT;
    f->priv = priv;
    return f;
}

/* --- Regular files and directories over the vnode's operations ------ */

static uint64_t regfile_read(struct file *f, void *buf, uint64_t n)
{
    struct vnode *v = f->v;
    if (v->ops->read == NULL)
        return ERR(EINVAL);
    uint64_t got = v->ops->read(v, f->pos, buf, n);
    if (IS_ERR(got))
        return got;
    if (got > n)
        panic("vfs: %s read %lu of %lu bytes", v->mnt->fs->name, got, n);   /* the vnode_ops contract */
    f->pos += got;
    return got;
}

static uint64_t regfile_write(struct file *f, const void *buf, uint64_t n)
{
    (void)f; (void)buf; (void)n;
    return ERR(EBADF);                               /* every filesystem is read-only; the open refused
                                                        writing, so this is unreachable: the default */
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
    uint64_t np = base + off;
    if ((int64_t)np < 0 || ((int64_t)off < 0 && np > base) || ((int64_t)off >= 0 && np < base))
        return ERR(EINVAL);                          /* a negative result, or a wrap */
    f->pos = np;
    return np;
}

static const struct file_ops regfile_ops = {
    .read = regfile_read, .write = regfile_write, .lseek = regfile_lseek,
};

/* A directory's readdir: pack whole linux_dirent64 records from the
 * entry index f->pos. */
struct linux_dirent64 {
    uint64_t ino;
    int64_t off;
    uint16_t reclen;
    uint8_t type;
    char name[];
} __attribute__((packed));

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
        uint64_t reclen = (offsetof(struct linux_dirent64, name) + de.namelen + 1 + 7) & ~(uint64_t)7;
        if (done + reclen > n)
            return done != 0 ? done : ERR(EINVAL);   /* Linux: the first record must fit */
        struct linux_dirent64 *d = (struct linux_dirent64 *)((uint8_t *)buf + done);
        memset(d, 0, reclen);
        d->ino = de.ino;
        d->off = (int64_t)pos;
        d->reclen = (uint16_t)reclen;
        d->type = de.type;
        memcpy(d->name, de.name, de.namelen);
        d->name[de.namelen] = 0;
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
        f->pos += off;
        return f->pos;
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

uint64_t file_open_vnode(struct vnode *v, uint64_t flags, struct file **out)
{
    const struct file_ops *ops;
    flags |= FILE_MODES(flags);
    bool writes = (flags & FILE_WRITE) != 0;
    if (flags & O_PATH) {
        flags &= ~(FILE_READ | FILE_WRITE);
        ops = &path_ops;
    } else if (S_ISDIR(v->mode)) {
        if (writes)
            return ERR(EISDIR);
        ops = &dir_ops;
    } else if (S_ISREG(v->mode)) {
        if (writes)
            return ERR(EROFS);                       /* every filesystem is read-only (syscall/ABI.md) */
        ops = &regfile_ops;
    } else if (S_ISCHR(v->mode)) {
        uint64_t major = vnode_major(v);
        if (major >= CDEV_MAJOR_MAX || cdevs[major] == NULL)
            return ERR(ENXIO);
        ops = cdevs[major];
        flags |= FILE_STREAM;
    } else {
        return ERR(ENXIO);                           /* a link or a fifo: not openable here */
    }
    struct file *f = file_new(ops, flags, NULL);
    if (f == NULL)
        return ERR(ENOMEM);
    f->v = vnode_get(v);
    if (f->ops->open != NULL) {
        uint64_t r = f->ops->open(f);                /* a device may refuse, or pick its minor's ops */
        if (IS_ERR(r)) {
            file_put(f);
            return r;
        }
    }
    *out = f;
    return 0;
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

uint64_t vfs_mount(const char *fsname, const void *source, uint64_t source_len, struct vnode *at)
{
    struct fs_type *fs = fs_find(fsname);
    if (fs == NULL)
        return ERR(ENODEV);
    if ((at == NULL) != (root_mount == NULL))
        return ERR(EINVAL);                          /* the first mount is the root; later ones cover a vnode */
    struct mount *m = kmalloc(sizeof *m);
    if (m == NULL)
        return ERR(ENOMEM);
    memset(m, 0, sizeof *m);
    m->fs = fs;
    m->dev = next_dev++;
    m->covered = at != NULL ? vnode_get(at) : NULL;
    struct vnode *root = NULL;
    uint64_t r = fs->ops->mount(m, source, source_len, &root);
    if (IS_ERR(r)) {
        if (m->covered != NULL)
            vnode_put(m->covered);
        kfree(m);
        return r;
    }
    m->root = root;                                  /* the mount's reference, the filesystem's gift */
    m->next = mounts;
    mounts = m;
    if (root_mount == NULL)
        root_mount = m;
    return 0;
}

struct vnode *vfs_root(void)
{
    if (root_mount == NULL)
        panic("vfs: nothing is mounted");
    return vnode_get(root_mount->root);
}

/* The mount whose root covers v, if any. */
static struct mount *mount_covering(struct vnode *v)
{
    for (struct mount *m = mounts; m != NULL; m = m->next)
        if (m->covered == v)
            return m;
    return NULL;
}

/* --- Path resolution ------------------------------------------------ */

/* One component down from dir, with mounts crossed: ".." at a
 * mount's root goes to the covered vnode's parent; a vnode a mount
 * covers is replaced by that mount's root. The result carries one
 * reference; dir's is consumed. */
static uint64_t step(struct vnode *dir, const char *name, uint64_t len, struct vnode *root, struct vnode **out)
{
    if (!S_ISDIR(dir->mode)) {
        vnode_put(dir);
        return ERR(ENOTDIR);
    }
    if (len == 1 && name[0] == '.') {
        *out = dir;
        return 0;
    }
    if (len == 2 && name[0] == '.' && name[1] == '.') {
        if (dir == root) {                           /* the namespace's root is its own parent */
            *out = dir;
            return 0;
        }
        while (dir->mnt != NULL && dir == dir->mnt->root && dir->mnt->covered != NULL) {
            struct vnode *c = vnode_get(dir->mnt->covered);
            vnode_put(dir);
            dir = c;                                 /* up through the mount point */
        }
    }
    if (dir->ops->lookup == NULL) {
        vnode_put(dir);
        return ERR(ENOTDIR);
    }
    struct vnode *v = NULL;
    uint64_t r = dir->ops->lookup(dir, name, len, &v);
    vnode_put(dir);
    if (IS_ERR(r))
        return r;
    struct mount *m = mount_covering(v);
    if (m != NULL) {
        vnode_put(v);
        v = vnode_get(m->root);
    }
    *out = v;
    return 0;
}

/* Resolve path from start (consumed) to its last component's
 * parent, leaving the last component in *name; with want_last, to
 * the named vnode itself. */
static uint64_t walk(struct vnode *start, struct vnode *root, const char *path, bool want_last,
                     struct vnode **out, const char **name, uint64_t *namelen)
{
    struct vnode *cur = start;
    const char *p = path;
    if (*p == '/') {
        vnode_put(cur);
        cur = vnode_get(root);
        while (*p == '/')
            p++;
    }
    if (*p == 0) {                                   /* "/" or "" */
        if (!want_last && name != NULL) {
            *name = p;
            *namelen = 0;
        }
        *out = cur;
        return 0;
    }
    for (;;) {
        const char *q = p;
        while (*q != 0 && *q != '/')
            q++;
        uint64_t len = (uint64_t)(q - p);
        if (len > NAME_MAX) {
            vnode_put(cur);
            return ERR(ENAMETOOLONG);
        }
        const char *next = q;
        while (*next == '/')
            next++;
        bool last = *next == 0;
        if (last && !want_last) {
            if (!S_ISDIR(cur->mode)) {
                vnode_put(cur);
                return ERR(ENOTDIR);
            }
            *name = p;
            *namelen = len;
            *out = cur;
            return 0;
        }
        struct vnode *v = NULL;
        uint64_t r = step(cur, p, len, root, &v);
        if (IS_ERR(r))
            return r;
        if (last) {
            if (*q == '/' && !S_ISDIR(v->mode)) {    /* "file/" names a directory that is not */
                vnode_put(v);
                return ERR(ENOTDIR);
            }
            *out = v;
            return 0;
        }
        cur = v;
        p = next;
    }
}

uint64_t vfs_lookup(struct vnode *start, const char *path, struct vnode **out)
{
    struct proc *pr = me()->proc;
    if (pr == NULL || pr->fs == NULL)
        return ERR(EPERM);
    struct vnode *root = fscontext_root(pr->fs);
    struct vnode *cur = start != NULL ? vnode_get(start) : fscontext_cwd(pr->fs);
    uint64_t r = walk(cur, root, path, true, out, NULL, NULL);
    vnode_put(root);
    return r;
}

/* The kernel's own lookup, from the namespace's root, for a caller
 * with no group (boot). */
uint64_t vfs_lookup_root(const char *path, struct vnode **out)
{
    struct vnode *root = vfs_root();
    uint64_t r = walk(vnode_get(root), root, path, true, out, NULL, NULL);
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
    uint64_t r = walk(cur, root, path, false, dir, name, namelen);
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
        r = step(vnode_get(cur), "..", 2, root, &parent);
        if (IS_ERR(r))
            break;
        struct kdirent de;
        r = name_in(parent, cur, &de);
        if (IS_ERR(r)) {
            vnode_put(parent);
            break;
        }
        if (end < (uint64_t)de.namelen + 1) {
            vnode_put(parent);
            r = ERR(ERANGE);
            break;
        }
        end -= de.namelen;
        memcpy(&tmp[end], de.name, de.namelen);
        tmp[--end] = '/';
        vnode_put(cur);
        cur = parent;
    }
    vnode_put(cur);
    vnode_put(root);
    if (IS_ERR(r))
        return r;
    if (tmp[end] == 0)                               /* the root itself */
        tmp[--end] = '/';
    uint64_t len = sizeof tmp - end;                 /* with the NUL */
    if (len > n)
        return ERR(ERANGE);
    memcpy(buf, &tmp[end], len);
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

uint64_t vfs_copy_out_chunk(uint64_t p, uint64_t n)
{
    if (n > SYS_WRITE_MAX)
        panic("vfs_copy_out_chunk: %lu bytes", n);
    return uaccess_copy_out((void *)p, chunk(), n);
}

uint64_t vfs_copy_in_chunk(uint64_t p, uint64_t n)
{
    if (n > SYS_WRITE_MAX)
        panic("vfs_copy_in_chunk: %lu bytes", n);
    return uaccess_copy_in(chunk(), (const void *)p, n);
}

void vfs_init(void)
{
    extern void initramfs_register(void);
    extern void memdev_init(void);
    extern void consdev_init(void);
    initramfs_register();
    memdev_init();
    consdev_init();
}
