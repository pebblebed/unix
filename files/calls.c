/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The file calls' primitives the proved dispatcher calls
 * (syscall/dispatch_prims.h, syscall/ABI.md): each takes a
 * descriptor, a path the dispatcher copied into the thread's path
 * buffer, or a structure in the thread's scratch area, never a user
 * pointer it would follow itself. The three that move bytes hand
 * the checked range to the emitted copies (files/rw.c) with the
 * file's position lock held for a positioned file, so a whole call
 * is one operation on the position. Trusted C. */
#include <stddef.h>
#include "files/vfs.h"
#include "files/tmpfs.h"
#include "arch/x86_64/boot/layout.h"
#include "arch/x86_64/hal/uaccess_wrap_prims.h"
#include "vm/space.h"
#include "files/sock_glue.h"
#include "files/sock.h"
#include "files/fd.h"
#include "files/rw_prims.h"
#include "files/fdcall_prims.h"
#include "files/vncall_prims.h"
#include "files/resolve_prims.h"
#include "files/fdtab_prims.h"
#include "files/cwdcall_prims.h"
#include "files/fcntl_prims.h"
#include "files/opencall_prims.h"
#include "files/vnode_prims.h"
#include "files/pipe2call_prims.h"
#include "files/pollscan_prims.h"
#include "files/pack_prims.h"
#include "files/epoll.h"
#include "files/epoll_prims.h"
#include "files/pipe.h"
#include "files/netdev.h"
#include "files/mem.h"
#include "devices/tty/tty.h"
#include "scheduler/sleepq.h"
#include "scheduler/pollwait.h"
#include "time/tick.h"
#include "arch/x86_64/hal/apic.h"
#include "syscall/syscall.h"
#include "syscall/dispatch_prims.h"
#include "syscall/ucopy_prims.h"
#include "proc/proc.h"
#include "threads/thread.h"
#include "threads/thread_prims.h"
#include "scheduler/ccb.h"
#include "lib/string.h"
#include "lib/panic.h"

static struct thread *me(void) { return thread_self(); }
static uint8_t *scratch(void) { return me()->exec->scratch; }
static char *path(void) { return me()->exec->path; }

/* The table of the boot exercise's bare user threads, which have no
 * group (arch/x86_64/boot/start.c, ring3_selftest): the console on
 * 0, 1 and 2, made once after the root mount. */
static struct fdtable *bare_files;

void vfs_bare_init(void)
{
    bare_files = fdtable_new();
    struct vnode *cons = NULL;
    if (bare_files == NULL || IS_ERR(vfs_lookup_root("/dev/console", true, &cons)))
        panic("vfs: no /dev/console for the kernel's bare threads");
    for (unsigned fd = 0; fd < 3; fd++) {
        struct file *f = NULL;
        if (IS_ERR(file_open_vnode(cons, fd == 0 ? O_RDONLY : O_WRONLY, &f)) ||
            fd_install(bare_files, f, false, fd) != fd)
            panic("vfs: could not open the console as descriptor %u", fd);
    }
    vnode_put(cons);
}

static struct fdtable *files(void)
{
    struct proc *p = me()->proc;
    return p != NULL ? p->files : bare_files;
}

/* The file a descriptor names, with a reference: NULL for EBADF. */
static struct file *get(uint64_t fd)
{
    struct fdtable *t = files();
    return t != NULL ? fd_lookup(t, fd) : NULL;
}

/* The modes derived at open (files/vfs.h, FILE_MODES): an access
 * mode of 3 and O_PATH give neither. */
static bool readable(struct file *f) { return (f->flags & FILE_READ) != 0; }
static bool writable(struct file *f) { return (f->flags & FILE_WRITE) != 0; }

/* A positioned file's position lock and, under it, a regular file's
 * data lock where its filesystem has one (vnode_ops.lock: the
 * tmpfs's), both held across one whole read, write or lseek. A
 * directory's is not taken: its readdir takes its filesystem's own. */
static struct vnode *data_locked(struct file *f)
{
    struct vnode *v = f->v;
    return v != NULL && S_ISREG(v->mode) && v->ops->lock != NULL ? v : NULL;
}

static void pos_lock(struct file *f)
{
    if (!(f->flags & FILE_STREAM)) {
        adaptive_acquire(&f->pos_lock);
        struct vnode *v = data_locked(f);
        if (v && v->cache)
            cache_enter(v->cache, &f->pos_lock);
        else if (v)
            v->ops->lock(v);
    }
}

static void pos_unlock(struct file *f)
{
    if (!(f->flags & FILE_STREAM)) {
        struct vnode *v = data_locked(f);
        if (v != NULL)
            v->ops->unlock(v);
        adaptive_release(&f->pos_lock);
    }
}

/* --- read, write, getdents64 ---------------------------------------- */

/* sys_read, sys_write and sys_getdents64 are emitted (files/fdcall.c,
 * from files/fdcall.lean: get, use, put). Here are the primitives they
 * call, with their contracts in files/fdcall_prims.h. */

static bool locked_io(struct file *f)
{
    return !(f->flags & FILE_STREAM) || f->ops->call_begin != NULL;
}

void file_prepare_lock(struct file *f, uint64_t p, uint64_t n, bool wr)
{
    if (locked_io(f))
        (void)proc_fault_in(p, n, wr ? 0 : SPACE_FAULT_WRITE);
    pos_lock(f);
}

/* op is read, write, getdents or a readv element (0 through 3).
 * The caller keeps the descriptor pin. A positioned call enters
 * and leaves with its lock held.
 * Explicit offsets use only the data lock. A failed prefault is
 * advisory, since EOF or a short transfer may precede the miss. */
static uint64_t transfer(struct file *f, uint64_t p, uint64_t n, unsigned op,
                         bool explicit, uint64_t off)
{
    struct thread *t = me();
    struct vnode *dl = explicit ? data_locked(f) : NULL;
    bool locked = explicit ? dl != NULL : locked_io(f);
    uint64_t kind = op == 1 ? 0 : SPACE_FAULT_WRITE;
    if (dl)
        (void)proc_fault_in(p, n, kind);
    for (unsigned i = 0; ; i++) {
        struct copy_attempt a = { .retry = file_retry(i, t->io_progress, 1) };
        if (explicit) {
            if (dl)
                dl->ops->lock(dl);
            t->exec->pio_off = off;
            t->exec->pio_on = 1;
        }
        if (locked)
            t->copy_attempt = &a;
        uint64_t r;
        /* The chunk loop does nothing for zero bytes. A scalar
         * read still enters the filesystem, unlike an empty iovec. */
        if (!op && !n && f->v && S_ISDIR(f->v->mode))
            r = ERR(EISDIR);
        else if (!op && !n && f->v && S_ISREG(f->v->mode) && f->v->ops->read)
            r = vfs_regfile_read(f, NULL, 0);
        else
            r = op == 1 ? vfs_write_user(f, p, n) :
                op == 2 ? vfs_getdents_user(f, p, n) : vfs_read_user(f, p, n);
        t->copy_attempt = NULL;
        if (explicit) {
            t->exec->pio_on = 0;
            if (dl)
                dl->ops->unlock(dl);
        }
        if (r != ERR(EFAULT) || !file_retry(i, t->io_progress, a.len)) {
            if (!IS_ERR(r) && r)
                t->io_progress = 1;
            return r;
        }
        if (!explicit)
            pos_unlock(f);
        (void)proc_fault_in(a.addr, a.len, kind);
        bool dying = t->proc && proc_leaving(t->proc);
        if (!explicit)
            pos_lock(f);
        if (dying)
            return ERR(EINTR);
    }
}

uint64_t file_transfer(struct file *f, uint64_t p, uint64_t n, unsigned op)
{
    /* A socket substituted between readv elements would reuse
     * the pack while it still holds a FUSE request. */
    struct thread *t = me();
    if (op == 3 && t->stage_serial == t->sys_serial && t->fuse_stage && sock_ops_of(f))
        return 0;
    return transfer(f, p, n, op, false, 0);
}

struct file *fd_file(uint64_t fd) { return get(fd); }
bool file_readable(struct file *f) { return readable(f); }
bool file_writable(struct file *f) { return writable(f); }
bool file_has_readdir(struct file *f) { return f->ops->readdir != NULL; }
void file_pos_lock(struct file *f) { pos_lock(f); }
void file_pos_unlock(struct file *f) { pos_unlock(f); }
bool file_is_path(struct file *f) { return (f->flags & O_PATH) != 0; }

/* --- Paths and open ------------------------------------------------- */

/* The path the dispatcher checked, into the thread's path buffer:
 * exec's copy (proc/exec.c), with a path too long for the buffer
 * reported as Linux names it. */
uint64_t vfs_path_in(uint64_t p)
{
    uint64_t r = exec_path(p);
    return r == ERR(E2BIG) ? ERR(ENAMETOOLONG) : r;
}

/* start_dir and resolve are emitted (files/resolve.c, from
 * files/resolve.lean). Here are the primitives they call, with their
 * contracts in files/resolve_prims.h (the directory test is
 * cwdcall_prims.h's cwd_is_dir, below). */

bool resolve_path_empty(void) { return path()[0] == 0; }
const char *resolve_path(void) { return path(); }
bool resolve_path_absolute(void) { return path()[0] == '/'; }
bool resolve_at_empty(uint64_t atflags) { return (atflags & AT_EMPTY_PATH) != 0; }
bool resolve_follows(uint64_t atflags) { return (atflags & AT_SYMLINK_NOFOLLOW) == 0; }

/* sys_openat is emitted (files/opencall.c, from files/opencall.lean:
 * the vnode put once, the file the slot's or put). Here are the
 * primitives it calls, with their contracts in files/opencall_prims.h. */

/* O_CREAT as Linux's build_open_flags leaves it: O_PATH drops it. */
static bool creating(uint64_t flags) { return (flags & O_CREAT) && !(flags & O_PATH); }

uint64_t open_atflags(uint64_t flags)
{
    bool exclusive = creating(flags) && (flags & O_EXCL);
    return (flags & O_NOFOLLOW) || exclusive ? AT_SYMLINK_NOFOLLOW : 0;
}

/* The parent directory of the path in the thread's buffer and the
 * path's last name (vfs_lookup_parent, from dirfd as resolve's
 * relative lookup is): 0 with *dir a directory and a reference, the
 * caller's, and the name in the buffer; an error and no reference. */
static uint64_t parent_at(uint64_t dirfd, const char *p, struct vnode **dir, const char **name, uint64_t *namelen)
{
    struct vnode *start = NULL;
    if (p[0] == 0)
        return ERR(ENOENT);
    if (p[0] != '/') {
        uint64_t r = start_dir(dirfd, &start);
        if (r != 0)
            return r;
    }
    uint64_t r = vfs_lookup_parent(start, p, dir, name, namelen);
    if (start != NULL)
        vnode_put(start);
    if (r == 0 && *namelen != 0 && !S_ISDIR((*dir)->mode)) {
        vnode_put(*dir);
        r = ERR(ENOTDIR);
    }
    if (!r && (r = vfs_may(*dir, W_OK | X_OK, false)) != 0)
        vnode_put(*dir);
    return r;
}

static uint64_t parent_of(uint64_t dirfd, struct vnode **dir, const char **name, uint64_t *namelen)
{
    return parent_at(dirfd, path(), dir, name, namelen);
}

static bool dots(const char *name, uint64_t len)
{
    return (len == 1 && name[0] == '.') || (len == 2 && name[0] == '.' && name[1] == '.');
}

/* The calling process's umask (its filesystem context's word, read
 * with no lock: one load of a word only an exchange writes,
 * fscontext_umask); 022 for a bare thread, which has none. A create
 * masks its mode with it. */
static uint64_t umask_now(void)
{
    struct proc *p = me()->proc;
    return p != NULL && p->fs != NULL ? __atomic_load_n(&p->fs->umask, __ATOMIC_ACQUIRE) : 022;
}

/* What open_resolve leaves for open_creates, in the thread's scratch
 * area, which nothing else of an open uses: whether a create found
 * the directory and no operation to make the name with. */
static void refused_set(uint64_t x) { memcpy(scratch(), &x, sizeof x); }
static uint64_t refused_get(void) { uint64_t x; memcpy(&x, scratch(), sizeof x); return x; }

static uint64_t check_owner(struct vnode *v)
{
    uint32_t uid = sys_geteuid();
    if (!uid)
        return 0;
    struct kstat st;
    uint64_t r = vfs_getattr(v, &st);
    return r ? r : uid == st.uid ? 0 : ERR(EPERM);
}

static uint64_t open_access(struct vnode *v, uint64_t flags)
{
    if ((flags & O_PATH) || (creating(flags) && (flags & O_EXCL)))
        return 0;
    unsigned mode = flags & O_ACCMODE;
    unsigned want = mode == O_WRONLY ? W_OK : mode == O_RDONLY ? R_OK : R_OK | W_OK;
    if (flags & O_TRUNC)
        want |= W_OK;
    uint64_t r = vfs_may(v, want, false);
    return r || !(flags & O_NOATIME) ? r : check_owner(v);
}

/* A nonexclusive create can race a new entry. For unprivileged
 * opens, distinguish creation (no mode check) from opening that
 * existing file. A dangling link still goes to create_through. */
static uint64_t create_file(struct vnode *dir, const char *name, uint64_t len,
                            uint32_t mode, uint64_t flags, struct vnode **out)
{
    bool excl = flags & O_EXCL;
    bool check = !excl && sys_geteuid();
    uint64_t r = dir->ops->create(dir, name, len, mode, excl || check, out);
    if (!check || r != ERR(EEXIST))
        return r;
    r = dir->ops->lookup(dir, name, len, out);
    if (!r && !S_ISLNK((*out)->mode)) {
        r = open_access(*out, flags);
        if (r) {
            vnode_put(*out);
            *out = NULL;
        }
    }
    return r;
}

/* O_CREAT through a link the create found where the walk found
 * nothing (a dangling link, PLAN.md w2f): the link's text is walked
 * to its parent from the link's directory, and the file is made
 * there under its last name, as Linux's open follows a trailing link
 * and creates its target (measured: user/t_tmplink.c); a link found
 * again is followed again, at most SYMLINK_MAX in all (ELOOP). A
 * missing parent is the walk's error; a slash after the name EISDIR;
 * a filesystem that makes nothing ENOENT with open_creates' EROFS.
 * *dir and *lnk are the caller's references, put here; the answer is
 * the file with a reference and *r OPEN_MADE, or NULL and an error. */
static struct vnode *create_through(struct vnode *dir, struct vnode *lnk, uint64_t mode, uint64_t flags, uint64_t *r)
{
    for (unsigned k = 0;; k++) {
        struct vnode *d2 = NULL, *v = NULL;
        const char *name = NULL;
        uint64_t namelen = 0;
        *r = k >= SYMLINK_MAX ? ERR(ELOOP) : vfs_lookup_parent(dir, lnk->link, &d2, &name, &namelen);
        bool held = *r == 0;                         /* d2 is ours */
        if (held && namelen != 0 && !S_ISDIR(d2->mode))
            *r = ERR(ENOTDIR);
        else if (held) {
            if (namelen == 0 || dots(name, namelen) || name[namelen] == '/')
                *r = ERR(EISDIR);                    /* a directory, or a name before a slash */
            else if (d2->ops->create == NULL || vnode_rdonly(d2)) {
                refused_set(1);                      /* ENOENT, and EROFS by open_creates */
                *r = ERR(ENOENT);
            } else if (!(*r = vfs_may(d2, W_OK | X_OK, false)))
                *r = create_file(d2, name, namelen, (uint32_t)mode, flags, &v);
        }
        vnode_put(lnk);                              /* the text (name points into it) is done with */
        vnode_put(dir);
        if (*r != 0) {
            if (held)
                vnode_put(d2);
            return NULL;
        }
        if (!S_ISLNK(v->mode)) {
            vnode_put(d2);
            *r = OPEN_MADE;
            return v;
        }
        dir = d2;
        lnk = v;
    }
}

/* An open's vnode (files/opencall_prims.h): what the path names, as
 * vn_resolve answers it; or, for O_CREAT where the path names
 * nothing, the file made by the directory's filesystem under the
 * path's last name (vnode_ops.create, which finds the name too where
 * another made it first), its mode masked by the process's umask.
 * The parent is found by a second walk, to the last name's directory
 * (vfs_lookup_parent), and the name's search and making are the
 * filesystem's one step, so nothing between the two walks is relied
 * on. Linux's answers, in its order
 * (open_last_lookups, do_open): O_CREAT with O_DIRECTORY is EINVAL
 * before lookup. For O_CREAT a slash after an ordinary name gives
 * EISDIR as soon as the parent is found. A full walk would follow
 * a link before the slash even with AT_SYMLINK_NOFOLLOW, touching
 * its atime. Slashes alone and the dots name existing directories,
 * so O_EXCL gets EEXIST there. */
struct vnode *open_resolve(uint64_t dirfd, uint64_t flags, uint64_t mode, uint64_t *r)
{
    refused_set(0);
    if (creating(flags)) {
        if (flags & O_DIRECTORY) {
            *r = ERR(EINVAL);
            return NULL;
        }
        size_t len = strlen(path());
        if (len && path()[len - 1] == '/') {
            struct vnode *dir;
            const char *name;
            uint64_t namelen;
            *r = parent_of(dirfd, &dir, &name, &namelen);
            if (*r == 0) {
                bool existing = namelen == 0 || dots(name, namelen);
                *r = existing && (flags & O_EXCL) ? ERR(EEXIST) : ERR(EISDIR);
                vnode_put(dir);
            }
            return NULL;
        }
    }
    struct vnode *v = vn_resolve(dirfd, open_atflags(flags), r);
    if (v != NULL) {
        *r = open_access(v, flags);
        if (*r) {
            vnode_put(v);
            return NULL;
        }
        return v;
    }
    if (!creating(flags) || (*r != ERR(ENOENT) && *r != ERR(ENOTDIR)))
        return NULL;
    uint64_t was = *r;
    struct vnode *dir = NULL;
    const char *name = NULL;
    uint64_t namelen = 0;
    *r = parent_of(dirfd, &dir, &name, &namelen);
    if (*r != 0)
        return NULL;
    if (namelen == 0 || dots(name, namelen)) {       /* a path of slashes or dots names a directory:
                                                        it changed between the walks */
        *r = was;
    } else if (was != ERR(ENOENT)) {
        *r = was;
    } else if (dir->ops->create == NULL || vnode_rdonly(dir)) {
        refused_set(1);                              /* ENOENT, and EROFS by open_creates */
        *r = ERR(ENOENT);
    } else {
        *r = create_file(dir, name, namelen, (uint32_t)(mode & ~umask_now() & 07777), flags, &v);
        if (*r == 0) {
            if (v == NULL)
                panic("vfs: a create succeeded with no vnode");   /* the vnode_ops contract */
            *r = OPEN_MADE;
            if (S_ISLNK(v->mode) && !(flags & (O_EXCL | O_NOFOLLOW)))
                return create_through(dir, v, mode & ~umask_now() & 07777, flags, r);
        } else {
            v = NULL;
        }
    }
    vnode_put(dir);
    return v;
}

bool open_creates(uint64_t flags) { return creating(flags) && refused_get() != 0; }
bool open_excl(uint64_t flags, uint64_t r) { return creating(flags) && (flags & O_EXCL) && r != OPEN_MADE; }
bool open_not_dir(uint64_t flags, struct vnode *v) { return (flags & O_DIRECTORY) && !S_ISDIR(v->mode); }
bool open_truncates(uint64_t flags, struct vnode *v)
{
    return (flags & O_TRUNC) && S_ISREG(v->mode) && !(flags & O_PATH) &&
           (v->ops->open == NULL || vnode_rdonly(v));
}
bool open_truncates_dir(uint64_t flags, struct vnode *v)
{
    return ((flags & O_TRUNC) || (flags & O_CREAT)) && S_ISDIR(v->mode) && !(flags & O_PATH);
}

/* --- unlink --------------------------------------------------------- */

static uint64_t sticky(struct vnode *dir, struct vnode *v)
{
    uint32_t uid = sys_geteuid();
    if (!uid)
        return 0;
    struct kstat st;
    uint64_t r = vfs_getattr(dir, &st);
    if (r || !(st.mode & 01000) || uid == st.uid)
        return r;
    return check_owner(v);
}

static uint64_t rename_allowed(struct vnode *dir, const char *name, uint64_t len, bool dest)
{
    if (!sys_geteuid())
        return 0;
    struct vnode *v;
    uint64_t r = dir->ops->lookup(dir, name, len, &v);
    if (r)
        return dest && r == ERR(ENOENT) ? 0 : r;
    r = sticky(dir, v);
    vnode_put(v);
    return r;
}

/* unlink(path) and unlinkat(dirfd, path, flags) of the path in the
 * thread's buffer: a name that is not a directory's, out of its
 * directory (vnode_ops.unlink). Linux's answers as measured
 * (doc/tmpfs-survey.md, 1.2; user/t_tmpfs.c): a path of slashes, or
 * whose last name is "." or "..", is EISDIR; a name that is not
 * there ENOENT; a directory's EISDIR; a file's name before a slash
 * ENOTDIR; then EROFS where the
 * directory's filesystem removes nothing, which Linux answers before
 * it looks the name up and the reference kernel's root, writable,
 * never answers (syscall/ABI.md). On a read-only mount (vfs.h,
 * vnode_rdonly) EROFS comes before the lookup, after the path's dots,
 * as the reference kernel's mnt_want_write in do_rmdir and do_unlinkat
 * (user/t_tmpmount.c). The name is looked up here only
 * for those answers: the removal is the filesystem's own search and
 * one step, and answers ENOENT itself where the name went between. */
static uint64_t remove_at(uint64_t dirfd, bool directory)
{
    struct vnode *dir = NULL, *v = NULL;
    const char *name = NULL;
    uint64_t namelen = 0;
    uint64_t r = parent_of(dirfd, &dir, &name, &namelen);
    if (r != 0)
        return r;
    if (namelen == 0 || dots(name, namelen)) {
        vnode_put(dir);
        return !directory ? ERR(EISDIR) : namelen == 0 ? ERR(EBUSY) :
               namelen == 1 ? ERR(EINVAL) : ERR(ENOTEMPTY);
    }
    if (vnode_rdonly(dir)) {
        vnode_put(dir);
        return ERR(EROFS);
    }
    r = dir->ops->lookup != NULL ? dir->ops->lookup(dir, name, namelen, &v) : ERR(ENOTDIR);
    if (r == 0) {
        if (directory)
            r = !S_ISDIR(v->mode) ? ERR(ENOTDIR) :
                __atomic_load_n(&v->mounted, __ATOMIC_ACQUIRE) != 0 ? ERR(EBUSY) : 0;
        else
            r = S_ISDIR(v->mode) ? ERR(EISDIR) : name[namelen] == '/' ? ERR(ENOTDIR) : 0;
        if (!r)
            r = sticky(dir, v);
        vnode_put(v);
    }
    if (r == 0) {
        if (directory)
            r = dir->ops->rmdir != NULL ? dir->ops->rmdir(dir, name, namelen) : ERR(EROFS);
        else
            r = dir->ops->unlink != NULL ? dir->ops->unlink(dir, name, namelen) : ERR(EROFS);
    }
    vnode_put(dir);
    return r;
}

uint64_t sys_unlinkat(uint64_t dirfd, uint64_t flags)
{
    if (flags & ~(uint64_t)AT_REMOVEDIR)
        return ERR(EINVAL);
    return remove_at(dirfd, (flags & AT_REMOVEDIR) != 0);
}

uint64_t sys_unlink(void) { return sys_unlinkat(AT_FDCWD, 0); }
uint64_t sys_rmdir(void) { return remove_at(AT_FDCWD, true); }

/* mkdir and mkdirat of the path already copied by the dispatcher.
 * The filesystem's mkdir performs its own atomic test and insert;
 * this lookup is only for EEXIST before the read-only default. */
static uint64_t make_node(uint64_t dirfd, uint64_t mode, bool fifo)
{
    struct vnode *dir = NULL, *v = NULL;
    const char *name = NULL;
    uint64_t namelen = 0;
    uint64_t r = parent_of(dirfd, &dir, &name, &namelen);
    if (r != 0)
        return r;
    if (namelen == 0 || dots(name, namelen)) {
        r = ERR(EEXIST);
    } else {
        r = dir->ops->lookup != NULL ? dir->ops->lookup(dir, name, namelen, &v) : ERR(ENOTDIR);
        if (r == 0) {
            vnode_put(v);
            r = ERR(EEXIST);
        } else if (r == ERR(ENOENT)) {
            uint32_t bits = (uint32_t)(mode & ~umask_now() & 07777);
            if (fifo && name[namelen] == '/')
                r = ERR(ENOENT);
            else if (vnode_rdonly(dir))
                r = ERR(EROFS);
            else if (fifo)
                r = dir->ops->mkfifo ? dir->ops->mkfifo(dir, name, namelen, bits, &v) : ERR(EROFS);
            else
                r = dir->ops->mkdir ? dir->ops->mkdir(dir, name, namelen, bits, &v) : ERR(EROFS);
            if (r == 0)
                vnode_put(v);                       /* the mkdir caller's reference, not the name's */
        }
    }
    vnode_put(dir);
    return r;
}

uint64_t sys_mknodat(uint64_t dirfd, uint64_t mode)
{
    if (!S_ISFIFO(mode))
        return ERR(EINVAL);
    return make_node(dirfd, mode, true);
}

uint64_t sys_mkdirat(uint64_t dirfd, uint64_t mode) { return make_node(dirfd, mode, false); }
uint64_t sys_mkdir(uint64_t mode) { return sys_mkdirat(AT_FDCWD, mode); }

/* --- Rename and links (PLAN.md, w2e and w2f) ------------------------ */

/* The first path of rename or link, and symlink's target: into the
 * thread's chunk buffer, as mount's type (files/mountcall.c), by the
 * emitted copy_in_str with EXEC_STR_MAX; the second path follows it
 * into the path buffer, so the two are copied before either is read.
 * 0, EFAULT, or ENAMETOOLONG for no NUL within EXEC_STR_MAX (the
 * reference kernel's limit is PATH_MAX, 4096: syscall/ABI.md). */
uint64_t vfs_path2_in(uint64_t p)
{
    uint64_t r = copy_in_str((char *)ucopy_chunk(), p, EXEC_STR_MAX);
    return r == ERR(E2BIG) ? ERR(ENAMETOOLONG) : r;
}

static const char *path2(void) { return (const char *)ucopy_chunk(); }

uint64_t sys_pivot_root(void)
{
    if (sys_geteuid())
        return ERR(EPERM);
    struct vnode *next, *put;
    uint64_t r = vfs_lookup(NULL, path2(), true, &next);
    if (r)
        return r;
    r = S_ISDIR(next->mode) ? vfs_lookup(NULL, path(), true, &put) : ERR(ENOTDIR);
    if (!r) {
        struct vnode *old = fscontext_root(cwd_fs());
        r = S_ISDIR(put->mode) ? vfs_pivot(old, next, put) : ERR(ENOTDIR);
        vnode_put(old);
        vnode_put(put);
    }
    vnode_put(next);
    return r;
}

/* The dispatcher checks flags before either path copy. */
uint64_t sys_rename_flags(uint64_t flags)
{
    return ((uint32_t)flags & ~RENAME_NOREPLACE) ? ERR(EINVAL) : 0;
}

/* do_renameat2's order, measured by t_tmprename. Walk both parents
 * before comparing mounts. The filesystem gets the two final names
 * unfollowed, still in their separate buffers, slash suffixes intact. */
uint64_t sys_renameat2(uint64_t olddirfd, uint64_t newdirfd, uint64_t flags)
{
    struct vnode *sd, *dd;
    const char *sn, *dn;
    uint64_t sl, dl;
    flags = (uint32_t)flags;
    uint64_t r = parent_at(olddirfd, path2(), &sd, &sn, &sl);
    if (r != 0)
        return r;
    r = parent_of(newdirfd, &dd, &dn, &dl);
    if (r == 0) {
        if (sd->mnt != dd->mnt)
            r = ERR(EXDEV);
        else if (sl == 0 || dots(sn, sl))
            r = ERR(EBUSY);
        else if (dl == 0 || dots(dn, dl))
            r = flags & RENAME_NOREPLACE ? ERR(EEXIST) : ERR(EBUSY);
        else if (vnode_rdonly(sd) || sd->ops->rename == NULL)
            r = ERR(EROFS);
        else if (!(r = rename_allowed(sd, sn, sl, false)) &&
                 !(r = rename_allowed(dd, dn, dl, true)))
            r = sd->ops->rename(sd, sn, sl, dd, dn, dl, flags);
        vnode_put(dd);
    }
    vnode_put(sd);
    return r;
}

/* The vnode a path names from dirfd,
 * its last link followed or not: an empty path ENOENT. */
static uint64_t lookup_at(uint64_t dirfd, const char *p, bool follow, struct vnode **out)
{
    if (p[0] == 0)
        return ERR(ENOENT);
    struct vnode *start = NULL;
    if (p[0] != '/') {
        uint64_t r = start_dir(dirfd, &start);
        if (r != 0)
            return r;
    }
    uint64_t r = vfs_lookup(start, p, follow, out);
    if (start != NULL)
        vnode_put(start);
    return IS_ERR(r) ? r : 0;
}

/* The new name of a link or a symlink, as Linux's filename_create
 * answers for it (measured: user/t_tmplink.c): the parent's walk and
 * its errors; a path of slashes, "." or ".." EEXIST; a name that is
 * there EEXIST, with a slash after it too; a missing one with a slash
 * ENOENT; then EROFS where the directory's filesystem makes no such
 * name (`can` false), as Linux's mnt_want_write answers it after the
 * lookup. 0 with *dir held and the name in the path buffer. The
 * search is only for these answers: the filesystem's insert is its
 * own search and one step, and answers EEXIST itself where the name
 * came between. */
static uint64_t new_name(uint64_t dirfd, bool (*can)(struct vnode *), struct vnode **dir, const char **name,
                         uint64_t *namelen)
{
    uint64_t r = parent_of(dirfd, dir, name, namelen);
    if (r != 0)
        return r;
    struct vnode *v = NULL;
    if (*namelen == 0 || dots(*name, *namelen))
        r = ERR(EEXIST);
    else {
        r = (*dir)->ops->lookup != NULL ? (*dir)->ops->lookup(*dir, *name, *namelen, &v) : ERR(ENOTDIR);
        if (r == 0) {
            vnode_put(v);
            r = ERR(EEXIST);
        } else if (r == ERR(ENOENT))
            r = (*name)[*namelen] == '/' ? ERR(ENOENT) : !can(*dir) ? ERR(EROFS) : 0;
    }
    if (r != 0)
        vnode_put(*dir);
    return r;
}

/* A read-only mount makes no name either (vfs.h, vnode_rdonly). */
static bool can_link(struct vnode *d) { return d->ops->link != NULL && !vnode_rdonly(d); }
static bool can_symlink(struct vnode *d) { return d->ops->symlink != NULL && !vnode_rdonly(d); }

/* linkat's flags, before its paths are copied (Linux's order): a flag
 * but AT_SYMLINK_FOLLOW and AT_EMPTY_PATH is EINVAL. */
uint64_t sys_linkat_flags(uint64_t flags)
{
    return (flags & ~(uint64_t)(AT_SYMLINK_FOLLOW | AT_EMPTY_PATH)) != 0 ? ERR(EINVAL) : 0;
}

/* linkat(olddirfd, old, newdirfd, new, flags) and link(old, new), the
 * old path in the chunk buffer and the new in the path buffer, in
 * Linux's do_linkat's order: the old path's walk (its last link
 * followed with AT_SYMLINK_FOLLOW; with AT_EMPTY_PATH and an empty
 * path, the file olddirfd names, any kind, as root may); the new
 * name's (new_name); EXDEV for two mounts; EPERM for a directory;
 * then the filesystem's link, which answers ENOENT for a node with
 * no name and for a removed directory, and ENOSPC at nr_inodes. */
uint64_t sys_linkat(uint64_t olddirfd, uint64_t newdirfd, uint64_t flags)
{
    struct vnode *v = NULL, *dir = NULL;
    const char *name = NULL;
    uint64_t namelen = 0, r;
    if ((flags & AT_EMPTY_PATH) && path2()[0] == 0) {
        struct file *f = get(olddirfd);
        if (f == NULL)
            return ERR(EBADF);
        v = file_vnode_get(f);
        file_put(f);
        r = v == NULL ? ERR(EXDEV) : 0;              /* a pipe's or a socket's: no filesystem of ours */
    } else
        r = lookup_at(olddirfd, path2(), (flags & AT_SYMLINK_FOLLOW) != 0, &v);
    if (r != 0)
        return r;
    r = new_name(newdirfd, can_link, &dir, &name, &namelen);
    if (r == 0) {
        if (v->mnt != dir->mnt)
            r = ERR(EXDEV);
        else if (S_ISDIR(v->mode))
            r = ERR(EPERM);
        else
            r = dir->ops->link(v, dir, name, namelen);
        vnode_put(dir);
    }
    vnode_put(v);
    return r;
}

uint64_t sys_link(void) { return sys_linkat(AT_FDCWD, AT_FDCWD, 0); }

/* symlinkat(target, newdirfd, new) and symlink(target, new): the
 * target in the chunk buffer, never read as a path here (an empty one
 * is ENOENT, Linux's getname's), the new name in the path buffer
 * (new_name), then the filesystem's symlink. */
uint64_t sys_symlinkat(uint64_t newdirfd)
{
    uint64_t tlen = strlen(path2());
    if (tlen == 0)
        return ERR(ENOENT);
    struct vnode *dir = NULL, *v = NULL;
    const char *name = NULL;
    uint64_t namelen = 0;
    uint64_t r = new_name(newdirfd, can_symlink, &dir, &name, &namelen);
    if (r != 0)
        return r;
    r = dir->ops->symlink(dir, name, namelen, path2(), tlen, &v);
    if (r == 0)
        vnode_put(v);                                /* the maker's reference, not the name's */
    vnode_put(dir);
    return r;
}

uint64_t sys_symlink(void) { return sys_symlinkat(AT_FDCWD); }

/* --- Attributes: chmod, chown, utimensat, truncate (PLAN.md, w2c) --- */

/* The calls that change a node's attributes ask its filesystem's
 * setattr (files/vfs.h, struct kattr and the KATTR_* mask, FUSE's
 * SETATTR's layout), holding a reference to the vnode and no lock;
 * a filesystem with none is read-only: EROFS (the initramfs, whose
 * root the reference kernel's rootfs has writable: syscall/ABI.md),
 * and so is a read-only mount (vfs.h, vnode_rdonly).
 * File ownership checks precede the filesystem operation. */
static uint64_t setattr(struct vnode *v, uint64_t valid, const struct kattr *a)
{
    return v->ops->setattr != NULL && !vnode_rdonly(v) ? v->ops->setattr(v, valid, a) : ERR(EROFS);
}

/* The vnode of descriptor fd with a reference, for the f-calls:
 * EBADF for none and for an O_PATH file (Linux's fdget). */
static uint64_t fd_vnode(uint64_t fd, struct vnode **out)
{
    struct file *f = get(fd);
    if (f == NULL)
        return ERR(EBADF);
    struct vnode *v = (f->flags & O_PATH) ? NULL : file_vnode_get(f);
    bool path_only = (f->flags & O_PATH) != 0;
    file_put(f);
    if (path_only)
        return ERR(EBADF);
    if (v == NULL)
        return ERR(EINVAL);                          /* a pipe or a socket: no attributes to set */
    *out = v;
    return 0;
}

/* The path in the thread's buffer, from dirfd, the last link
 * followed unless AT_SYMLINK_NOFOLLOW (files/resolve.c). */
static uint64_t path_vnode(uint64_t dirfd, uint64_t atflags, struct vnode **out)
{
    uint64_t r = resolve(dirfd, atflags, out);
    return IS_ERR(r) ? r : 0;
}

static uint64_t chmod_of(struct vnode *v, uint64_t mode)
{
    struct kattr a = { .mode = (uint32_t)(mode & 07777) };
    uint64_t r = check_owner(v);
    if (!r && (a.mode & 02000) && sys_geteuid()) {
        struct credentials c = cred_current();
        struct kstat st;
        r = vfs_getattr(v, &st);
        if (!r && !cred_in_group(&c, st.gid))
            a.mode &= ~02000u;
    }
    if (!r)
        r = setattr(v, KATTR_MODE, &a);
    vnode_put(v);
    return r;
}

/* fchmodat(dirfd, path, mode) and chmod(path, mode): Linux's system
 * call has no flags (musl's AT_SYMLINK_NOFOLLOW is its own), so the
 * last link is followed; the type bits stay, 07777 of mode are set. */
uint64_t sys_fchmodat(uint64_t dirfd, uint64_t mode)
{
    struct vnode *v = NULL;
    uint64_t r = path_vnode(dirfd, 0, &v);
    return r != 0 ? r : chmod_of(v, mode);
}

uint64_t sys_fchmod(uint32_t fd, uint64_t mode)
{
    struct vnode *v = NULL;
    uint64_t r = fd_vnode(fd, &v);
    return r != 0 ? r : chmod_of(v, mode);
}

/* chown's ids as Linux's: (uid_t)-1 and (gid_t)-1 leave each as it
 * is; a non-directory loses S_ISUID, and S_ISGID where the group may
 * execute, whatever the ids (Linux's ATTR_KILL_SUID and
 * ATTR_KILL_SGID, as measured with -1 and -1); the ctime is set
 * either way. */
static uint64_t chown_of(struct vnode *v, uint64_t uid, uint64_t gid)
{
    struct kattr a = { .uid = (uint32_t)uid, .gid = (uint32_t)gid };
    uint64_t valid = (uint32_t)uid != UINT32_MAX ? KATTR_UID : 0;
    if ((uint32_t)gid != UINT32_MAX)
        valid |= KATTR_GID;
    if (!S_ISDIR(v->mode))
        valid |= KATTR_KILL_SUIDGID;
    struct credentials c = cred_current();
    uint64_t r = 0;
    if (c.euid && (valid & (KATTR_UID | KATTR_GID))) {
        struct kstat st;
        r = vfs_getattr(v, &st);
        if (!r && (c.euid != st.uid || ((valid & KATTR_UID) && a.uid != st.uid) ||
                   ((valid & KATTR_GID) && a.gid != st.gid && !cred_in_group(&c, a.gid))))
            r = ERR(EPERM);
    }
    if (!r)
        r = setattr(v, valid, &a);
    vnode_put(v);
    return r;
}

/* fchownat(dirfd, path, uid, gid, flags), chown (flags 0) and lchown
 * (AT_SYMLINK_NOFOLLOW): a flag beyond AT_SYMLINK_NOFOLLOW and
 * AT_EMPTY_PATH is EINVAL, after the path is copied in (the
 * dispatcher's order; Linux checks it first). */
uint64_t sys_fchownat(uint64_t dirfd, uint64_t uid, uint64_t gid, uint64_t flags)
{
    if (flags & ~(uint64_t)(AT_SYMLINK_NOFOLLOW | AT_EMPTY_PATH))
        return ERR(EINVAL);
    struct vnode *v = NULL;
    uint64_t r = path_vnode(dirfd, flags, &v);
    return r != 0 ? r : chown_of(v, uid, gid);
}

uint64_t sys_fchown(uint32_t fd, uint64_t uid, uint64_t gid)
{
    struct vnode *v = NULL;
    uint64_t r = fd_vnode(fd, &v);
    return r != 0 ? r : chown_of(v, uid, gid);
}

/* utimensat(dirfd, path, times, flags), Linux's do_utimes: with
 * `times` (the dispatcher copied its two timespecs, atime then
 * mtime, into the scratch area), both UTIME_OMIT is 0 and nothing
 * done; a nanosecond word that is neither below 10^9 nor UTIME_NOW
 * nor UTIME_OMIT is EINVAL (after the path is resolved, as Linux's);
 * UTIME_NOW is the clock's now and UTIME_OMIT leaves that time;
 * NULL `times` is both now. With no path (has_path 0) the times are
 * dirfd's own file's, any flag EINVAL, and AT_FDCWD with no path
 * EFAULT (Linux reads the NULL name then). The ctime is set either
 * way (the filesystem's setattr). */
#define UTIME_NOW  ((1ul << 30) - 1)
#define UTIME_OMIT ((1ul << 30) - 2)
static bool nsec_ok(uint64_t ns) { return ns < 1000000000ul || ns == UTIME_NOW || ns == UTIME_OMIT; }

uint64_t sys_utimensat(uint64_t dirfd, bool has_path, bool has_times, uint64_t flags)
{
    uint64_t t[4] = { 0, UTIME_NOW, 0, UTIME_NOW };
    if (has_times) {
        memcpy(t, scratch(), sizeof t);
        if (t[1] == UTIME_OMIT && t[3] == UTIME_OMIT)
            return 0;
    }
    struct vnode *v = NULL;
    uint64_t r;
    if (!has_path && dirfd != AT_FDCWD) {
        if (flags != 0)
            return ERR(EINVAL);
        r = fd_vnode(dirfd, &v);
    } else if (!has_path) {
        return ERR(EFAULT);
    } else {
        if (flags & ~(uint64_t)(AT_SYMLINK_NOFOLLOW | AT_EMPTY_PATH))
            return ERR(EINVAL);
        r = path_vnode(dirfd, flags, &v);
    }
    if (r != 0)
        return r;
    if (!nsec_ok(t[1]) || !nsec_ok(t[3])) {
        vnode_put(v);
        return ERR(EINVAL);
    }
    struct kattr a = { .atime = { t[0], t[1] }, .mtime = { t[2], t[3] } };
    uint64_t valid = t[1] == UTIME_NOW ? KATTR_ATIME_NOW : t[1] == UTIME_OMIT ? 0 : KATTR_ATIME;
    valid |= t[3] == UTIME_NOW ? KATTR_MTIME_NOW : t[3] == UTIME_OMIT ? 0 : KATTR_MTIME;
    r = check_owner(v);
    if (r == ERR(EPERM) && valid == (KATTR_ATIME_NOW | KATTR_MTIME_NOW))
        r = vfs_may(v, W_OK, false);
    if (!r)
        r = setattr(v, valid, &a);
    vnode_put(v);
    return r;
}

/* A size for truncate and ftruncate: Linux's loff_t, EINVAL below 0. */
static uint64_t truncate_of(struct vnode *v, uint64_t len)
{
    struct kattr a = { .size = len };
    return setattr(v, KATTR_SIZE, &a);
}

/* truncate(path, length): the last link followed; a directory
 * EISDIR, anything else not a regular file EINVAL (Linux's
 * vfs_truncate). */
uint64_t sys_truncate(uint64_t len)
{
    if ((int64_t)len < 0)
        return ERR(EINVAL);
    struct vnode *v = NULL;
    uint64_t r = path_vnode(AT_FDCWD, 0, &v);
    if (r != 0)
        return r;
    if (S_ISDIR(v->mode))
        r = ERR(EISDIR);
    else if (!S_ISREG(v->mode))
        r = ERR(EINVAL);
    else if (v->ops->setattr == NULL || vnode_rdonly(v))
        r = ERR(EROFS);
    else if ((r = vfs_may(v, W_OK, false)) != 0) { /* denied */ }
    else if (!vnode_access_try(v, true))
        r = ERR(ETXTBSY);
    else {
        r = truncate_of(v, len);
        vnode_access_put(v, true);
    }
    vnode_put(v);
    return r;
}

/* ftruncate(fd, length): EINVAL for a negative length, EBADF for no
 * descriptor or an O_PATH one, EINVAL for a file that is not a
 * regular file or not open for writing (Linux's do_ftruncate). The
 * size is set under the node's lock by the filesystem, beside any
 * read or write of the file through any descriptor; this
 * descriptor's position is not touched. Its file reference keeps
 * the writer unit until after the operation. */
uint64_t sys_ftruncate(uint32_t fd, uint64_t len)
{
    if ((int64_t)len < 0)
        return ERR(EINVAL);
    struct file *f = get(fd);
    if (f == NULL)
        return ERR(EBADF);
    uint64_t r;
    if (f->flags & O_PATH)
        r = ERR(EBADF);
    else if (f->v == NULL || !S_ISREG(f->v->mode) || !writable(f))
        r = ERR(EINVAL);
    else if (vnode_rdonly(f->v))
        r = ERR(EROFS);
    else if (f->ops->truncate != NULL)
        r = f->ops->truncate(f, len);
    else
        r = truncate_of(f->v, len);
    file_put(f);
    return r;
}

static uint64_t sync_file(struct file *f, bool datasync)
{
    struct vnode *v = f->v;
    if (f->ops->fsync)
        return f->ops->fsync(f, datasync);
    return v->ops->fsync ? v->ops->fsync(v) : 0;
}

/* fsync(fd) and fdatasync(fd): the filesystem's fsync for a regular
 * file or a directory (0 where it has none: memory backs it, as
 * Linux's noop_fsync), EINVAL for any other file (a pipe, a socket, a
 * character device). Block files have their own sync. EBADF for no
 * descriptor or an O_PATH one. */
uint64_t sys_fsync(uint32_t fd, bool datasync)
{
    struct file *f = get(fd);
    if (f == NULL)
        return ERR(EBADF);
    struct vnode *v = f->v;
    uint64_t r;
    if (f->flags & O_PATH)
        r = ERR(EBADF);
    else if (v == NULL || (!S_ISREG(v->mode) && !S_ISDIR(v->mode) && !S_ISBLK(v->mode)))
        r = ERR(EINVAL);
    else
        r = sync_file(f, datasync);
    file_put(f);
    return r;
}

uint64_t sys_fadvise64(uint32_t fd, uint64_t offset, uint64_t len, uint32_t advice)
{
    (void)offset;
    struct file *f = get(fd);
    if (!f)
        return ERR(EBADF);
    uint64_t r = 0;
    if (f->flags & O_PATH)
        r = ERR(EBADF);
    else if (pipe_serial(f) || (f->v && S_ISFIFO(f->v->mode)))
        r = ERR(ESPIPE);
    else if (len > INT64_MAX || advice > 5)
        r = ERR(EINVAL);
    file_put(f);
    return r;
}

/* Flush the whole file when writeback or completion is requested.
 * Memory files have no outstanding writes. */
uint64_t sys_sync_file_range(uint32_t fd, uint64_t offset, uint64_t len, uint32_t flags)
{
    struct file *f = get(fd);
    if (!f)
        return ERR(EBADF);
    struct vnode *v = f->v;
    uint64_t r = 0;
    if (f->flags & O_PATH)
        r = ERR(EBADF);
    else if ((flags & ~7U) || offset > INT64_MAX || len > INT64_MAX - offset)
        r = ERR(EINVAL);
    else if (!v || !(S_ISREG(v->mode) || S_ISBLK(v->mode) || S_ISDIR(v->mode)))
        r = ERR(ESPIPE);
    else if ((flags & 6) && !S_ISDIR(v->mode))
        r = sync_file(f, true);
    file_put(f);
    return r;
}

uint64_t range_begin(uint32_t in, uint32_t out, uint64_t *src, uint64_t *dst)
{
    struct file *a = get(in), *b = get(out);
    *src = (uint64_t)a;
    *dst = (uint64_t)b;
    return !a || !b || ((a->flags | b->flags) & O_PATH) ? ERR(EBADF) : 0;
}

void range_end(uint64_t src, uint64_t dst)
{
    if (dst)
        file_put((struct file *)dst);
    if (src)
        file_put((struct file *)src);
}

void range_offset(uint64_t start, uint64_t done)
{
    uint64_t end = start + done;
    memcpy(scratch(), &end, sizeof end);
}

/* Snapshot or publish a position separately, as Linux does for
 * copy_file_range. Never carry either position lock into I/O. */
static uint64_t range_pos(struct file *f, bool set, uint64_t value)
{
    adaptive_acquire(&f->pos_lock);
    if (set)
        f->pos = value;
    uint64_t pos = f->pos;
    adaptive_release(&f->pos_lock);
    return pos;
}

/* Same per-thread offset as pio. Only memory files take a data
 * lock. In particular no lock crosses a FUSE request. */
static uint64_t range_io(struct file *f, uint64_t off, uint64_t n, bool write)
{
    struct exec_buf *e = me()->exec;
    struct vnode *dl = data_locked(f);
    if (dl)
        dl->ops->lock(dl);
    e->pio_off = off;
    e->pio_on = 1;
    uint64_t r = write ? f->ops->write(f, e->chunk, n) : f->ops->read(f, e->chunk, n);
    e->pio_on = 0;
    if (dl)
        dl->ops->unlock(dl);
    if (!IS_ERR(r) && r > n)
        panic("copy_file_range: oversized transfer");
    return r;
}

uint64_t sys_copy_file_range(uint64_t src, bool has_in, uint64_t x, uint64_t dst,
                             bool has_out, uint64_t y, uint64_t len, uint32_t flags)
{
    struct file *a = (struct file *)src, *b = (struct file *)dst;
    struct vnode *v = a->v, *w = b->v;
    if (flags)
        return ERR(EINVAL);
    if ((v && S_ISDIR(v->mode)) || (w && S_ISDIR(w->mode)))
        return ERR(EISDIR);
    if (!v || !w || !S_ISREG(v->mode) || !S_ISREG(w->mode))
        return ERR(EINVAL);
    if (!readable(a) || !writable(b) || (b->flags & O_APPEND))
        return ERR(EBADF);
    if (v->mnt != w->mnt)
        return ERR(EXDEV);
    if (!a->ops->read || !b->ops->write)
        return ERR(EINVAL);
    if (!has_in)
        x = range_pos(a, false, 0);
    if (!has_out)
        y = range_pos(b, false, 0);
    if (x + len < x || y + len < y)
        return ERR(EOVERFLOW);
    if (x > INT64_MAX || y > INT64_MAX)
        return ERR(EINVAL);
    if (!len)
        return 0;
    struct kstat st;
    uint64_t r = vfs_getattr(v, &st);
    if (IS_ERR(r))
        return r;
    if (x >= st.size)
        return 0;
    if (len > st.size - x)
        len = st.size - x;
    if (y == INT64_MAX)
        return ERR(EFBIG);
    if (len > INT64_MAX - y)
        len = INT64_MAX - y;
    if ((v == w || v->ino == w->ino) && x < y + len && y < x + len)
        return ERR(EINVAL);
    if (len > 0x7ffff000)
        len = 0x7ffff000;
    struct thread *t = me();
    uint64_t done = 0;
    while (done < len) {
        if (t->proc && proc_leaving(t->proc)) {
            r = ERR(EINTR);
            break;
        }
        uint64_t n = len - done < SYS_WRITE_MAX ? len - done : SYS_WRITE_MAX;
        r = range_io(a, x + done, n, false);
        if (!r || IS_ERR(r))
            break;
        uint64_t got = r;
        r = range_io(b, y + done, got, true);
        if (IS_ERR(r))
            break;
        done += r;
        if (r < got || got < n)
            break;
    }
    if (done && !has_in)
        range_pos(a, true, x + done);
    if (done && !has_out)
        range_pos(b, true, y + done);
    return done ? done : r;
}

/* umask(mask): the mask of the calling process's filesystem context
 * set to mask & 0777, the old one answered (one exchange, the
 * emitted fscontext_umask). A create reads it (open_resolve). A
 * bare thread has no context: 022, nothing kept. */
uint64_t sys_umask(uint64_t mask)
{
    struct fscontext *fc = cwd_fs();
    return fc != NULL ? fscontext_umask(fc, mask & 0777) : 022;
}

/* --- pread64, pwrite64 ---------------------------------------------- */

/* pread64(fd, buf, n, off) and pwrite64: n bytes at off of a regular
 * file, through the same emitted loop as read and write (files/rw.c,
 * vfs_read_user and vfs_write_user, over the range the dispatcher
 * checked), with the file's position neither read nor moved: the
 * thread's own offset stands in for it while the call runs
 * (threads/thread.h, exec_buf::pio_on; files/vfs.c, file_pos_word).
 * The position lock is not taken, since the position is not used,
 * so another thread's read or lseek that holds it does not hold this
 * call up. The vnode's data lock (vnode_ops.lock, the tmpfs's node
 * lock) is taken alone across the whole call, so it is one step
 * against every read, write and truncation of the file through any
 * descriptor; the order everywhere else is the position lock, then
 * the data lock, and this call holds no other lock of files, so
 * there is no cycle. pwrite64 of an O_APPEND file writes at the end,
 * as Linux's does. Linux's answers in its order: a negative off
 * EINVAL; no descriptor EBADF; a pipe or a socket, which have no
 * position, ESPIPE; not open for the transfer's direction EBADF; a
 * directory EISDIR (pread) or EBADF (pwrite: never open for writing).
 * /dev/null and /dev/zero (major 1) have no position to keep: their
 * own read and write. Block files use the explicit offset too.
 * FUSE uses file_pos_word too and has no vnode data lock. */
static uint64_t pio(uint64_t fd, uint64_t p, uint64_t n, uint64_t off, bool wr)
{
    if ((int64_t)off < 0)
        return ERR(EINVAL);
    struct file *f = get(fd);
    if (f == NULL)
        return ERR(EBADF);
    struct vnode *v = f->v;
    uint64_t r;
    bool memdev = v != NULL && S_ISCHR(v->mode) && vnode_major(v) == 1;
    if (f->flags & O_PATH)
        r = ERR(EBADF);
    else if (v == NULL || ((f->flags & FILE_STREAM) && !memdev))
        r = ERR(ESPIPE);
    else if (wr ? !writable(f) : !readable(f))
        r = ERR(EBADF);
    else if (S_ISDIR(v->mode))
        r = ERR(EISDIR);
    else if (memdev)
        r = wr ? vfs_write_user(f, p, n) : vfs_read_user(f, p, n);
    else if (!S_ISREG(v->mode) && !S_ISBLK(v->mode))
        r = ERR(ESPIPE);
    else
        r = transfer(f, p, n, wr, true, off);
    file_put(f);
    return r;
}

uint64_t sys_pread64(uint32_t fd, uint64_t p, uint64_t n, uint64_t off) { return pio(fd, p, n, off, false); }
uint64_t sys_pwrite64(uint32_t fd, uint64_t p, uint64_t n, uint64_t off) { return pio(fd, p, n, off, true); }

/* sys_close is emitted (files/fdtab.c, from files/fdtab.lean). */

/* sys_lseek is emitted (files/fdcall.c, the first shape); its check
 * and use, with their contracts in files/fdcall_prims.h: */
bool file_has_lseek(struct file *f) { return f->ops->lseek != NULL; }
uint64_t file_lseek(struct file *f, uint64_t off, uint64_t whence) { return f->ops->lseek(f, off, whence); }

/* --- stat ----------------------------------------------------------- */

bool vn_stat_flags_ok(uint64_t flags)
{
    return !(flags & ~(uint64_t)(AT_SYMLINK_NOFOLLOW | AT_NO_AUTOMOUNT | AT_EMPTY_PATH));
}

/* Files without vnodes share device zero. Reserve inode one for
 * Linux's shared anonymous inode (epoll and eventfd). */
static void stream_stat(struct file *f, struct kstat *st)
{
    uint64_t pipe = pipe_serial(f);
    memset(st, 0, sizeof *st);
    if (sock_ops_of(f) != NULL) {
        st->mode = S_IFSOCK | 0777;
        st->ino = f->serial + 1;
    } else if (pipe != 0) {
        st->mode = S_IFIFO | 0600;
        st->ino = pipe + 1;
    } else {
        st->mode = 0600;
        st->ino = 1;
    }
    st->nlink = 1;
    st->blksize = 4096;
}

/* The stat calls copy only the kstat prefix. Save the additional
 * facts while sys_stat still holds its file or vnode reference. */
struct stat_record {
    struct kstat st;
    uint64_t btime[2];
    uint64_t mount_id;
    bool root, has_btime;
};
_Static_assert(sizeof(struct stat_record) <= SCRATCH_LEN, "stat record fits scratch");

static uint64_t stat_of(struct file *f, struct vnode *v)
{
    struct stat_record rec;
    memset(&rec, 0, sizeof rec);
    if (v != NULL) {
        uint64_t r = vfs_getattr(v, &rec.st);
        if (IS_ERR(r))
            return r;
        rec.mount_id = rec.st.dev + 3;
        rec.root = v->mnt && v == v->mnt->root;
        /* The read-only archive has the same zero epoch as stat. */
        rec.has_btime = tmpfs_btime(v, rec.btime) ||
            (v->mnt && !strncmp(v->mnt->fs->name, "initramfs", sizeof "initramfs"));
    } else {
        stream_stat(f, &rec.st);
        /* The three pseudo filesystems have no VFS mount record. */
        rec.mount_id = S_ISFIFO(rec.st.mode) ? 1 : S_ISSOCK(rec.st.mode) ? 2 : 3;
    }
    memcpy(scratch(), &rec, sizeof rec);
    return 0;
}

#define AT_STATX_SYNC_TYPE 0x6000u
#define STATX_BASIC_STATS 0x7ffu
#define STATX_BTIME 0x800u
#define STATX_MNT_ID 0x1000u
#define STATX_MNT_ID_UNIQUE 0x4000u
#define STATX_ATTR_MOUNT_ROOT 0x2000u

uint64_t statx_begin(int32_t fd, bool null_path, uint32_t flags, uint32_t mask)
{
    if ((mask & 0x80000000u) || (flags & AT_STATX_SYNC_TYPE) == AT_STATX_SYNC_TYPE ||
        !vn_stat_flags_ok(flags & ~AT_STATX_SYNC_TYPE))
        return ERR(EINVAL);
    if (null_path && fd >= 0 && (flags & AT_EMPTY_PATH)) {
        path()[0] = 0;
        return 1;
    }
    return 0;
}

struct statx_time {
    uint64_t sec;
    uint32_t nsec, reserved;
};

struct kstatx {
    uint32_t mask, blksize;
    uint64_t attributes;
    uint32_t nlink, uid, gid;
    uint16_t mode, pad;
    uint64_t ino, size, blocks, attributes_mask;
    struct statx_time atime, btime, ctime, mtime;
    uint32_t rdev_major, rdev_minor, dev_major, dev_minor;
    uint64_t mnt_id, reserved[13];
};
_Static_assert(sizeof(struct kstatx) == 256 && SCRATCH_LEN >= 256, "statx ABI");

static struct statx_time statx_time_of(const uint64_t ts[2])
{
    return (struct statx_time){ ts[0], ts[1], 0 };
}

uint64_t sys_statx(uint64_t dirfd, uint32_t flags, uint32_t mask)
{
    uint64_t r = sys_stat(dirfd, flags & ~AT_STATX_SYNC_TYPE);
    if (IS_ERR(r))
        return r;
    struct stat_record rec;
    memcpy(&rec, scratch(), sizeof rec);
    const struct kstat *st = &rec.st;
    struct kstatx x = {0};
    bool unique = (mask & STATX_MNT_ID_UNIQUE) != 0;
    x.mask = STATX_BASIC_STATS | (unique ? STATX_MNT_ID_UNIQUE : STATX_MNT_ID);
    x.blksize = st->blksize;
    x.attributes = rec.root ? STATX_ATTR_MOUNT_ROOT : 0;
    /* Linux 6.12 reports automount, mount root and DAX, plus the
     * immutable, append and nodump bits on its shmem files. */
    x.attributes_mask = rec.has_btime ? 0x203070 : 0x203000;
    x.nlink = st->nlink;
    x.uid = st->uid;
    x.gid = st->gid;
    x.mode = st->mode;
    x.ino = st->ino;
    x.size = st->size;
    x.blocks = st->blocks;
    x.atime = statx_time_of(st->atime);
    x.ctime = statx_time_of(st->ctime);
    x.mtime = statx_time_of(st->mtime);
    if (rec.has_btime && (mask & STATX_BTIME)) {
        x.mask |= STATX_BTIME;
        x.btime = statx_time_of(rec.btime);
    }
    x.rdev_major = (st->rdev >> 8) & 0xfff;
    x.rdev_minor = (st->rdev & 0xff) | ((st->rdev >> 12) & 0xfff00);
    x.dev_major = (st->dev >> 8) & 0xfff;
    x.dev_minor = (st->dev & 0xff) | ((st->dev >> 12) & 0xfff00);
    x.mnt_id = rec.mount_id + (unique ? 1ull << 32 : 0);
    memcpy(scratch(), &x, sizeof x);
    return 0;
}

/* sys_fstat is emitted (files/fdcall.c, the second shape); its use,
 * with its contract in files/fdcall_prims.h: */
uint64_t file_stat(struct file *f) { return stat_of(f, f->v); }

/* sys_stat, sys_faccessat and sys_readlinkat are emitted (files/vncall.c,
 * from files/vncall.lean: get, use, put). Here are the primitives they
 * call, with their contracts in files/vncall_prims.h. */

struct vnode *vn_resolve(uint64_t dirfd, uint64_t atflags, uint64_t *err)
{
    struct vnode *v = NULL;
    *err = resolve(dirfd, atflags, &v);
    return IS_ERR(*err) ? NULL : v;
}

uint64_t vn_stat(struct vnode *v) { return stat_of(NULL, v); }

/* --- statfs -------------------------------------------------------- */

/* The struct statfs of v's filesystem, or of a file with no vnode:
 * a pipe is pipefs's, any other (an eventfd, an epoll) anon_inodefs',
 * each with the numbers the reference kernel's simple_statfs gives
 * them (a page as the block, NAME_MAX, no counts). The fsid of these
 * is st_dev's, 0 here as fstat says (Linux numbers its pseudo
 * filesystems: syscall/ABI.md, statfs). Into the thread's scratch
 * area. */
_Static_assert(sizeof(struct kstatfs) == STATFS_LEN && STATFS_LEN <= SCRATCH_LEN,
               "a struct statfs fits the scratch area the dispatcher copies out of");

static uint64_t statfs_of(struct file *f, struct vnode *v)
{
    struct kstatfs st;
    uint64_t r;
    if (v != NULL) {
        r = vfs_statfs(v, &st);
    } else {
        memset(&st, 0, sizeof st);
        st.type = (f->flags & FILE_STREAM) != 0 ? PIPEFS_MAGIC : ANON_INODE_FS_MAGIC;
        st.bsize = 4096;
        st.frsize = 4096;
        st.namelen = NAME_MAX;
        st.flags = ST_VALID;
        r = 0;
    }
    if (!IS_ERR(r))
        memcpy(scratch(), &st, sizeof st);
    return r;
}

/* sys_statfs is emitted (files/vncall.c) and sys_fstatfs (files/
 * fdcall.c, the second shape); their uses, with their contracts in
 * files/vncall_prims.h and files/fdcall_prims.h: */
uint64_t vn_statfs(struct vnode *v) { return statfs_of(NULL, v); }
uint64_t file_statfs(struct file *f) { return statfs_of(f, f->v); }

/* --- dup, fcntl ----------------------------------------------------- */

/* sys_dup, sys_dup2 and sys_dup3 are emitted (files/fdtab.c, from
 * files/fdtab.lean). Here is the primitive they and sys_close call,
 * with its contract in files/fdtab_prims.h. */

struct fdtable *fd_table(void) { return files(); }

/* sys_fcntl is emitted (files/fcntl.c, from files/fcntl.lean). Here
 * are the status flags' read and store it calls for F_GETFL and
 * F_SETFL, with their contracts in files/fcntl_prims.h. */

uint64_t file_status_flags(struct file *f)
{
    return f->flags & (O_ACCMODE | O_APPEND | O_NONBLOCK | O_NOATIME | O_PATH);
}

uint64_t file_set_status_flags(struct file *f, uint64_t arg)
{
    if (f->v && (arg & O_NOATIME) && !(f->flags & O_NOATIME)) {
        uint64_t r = check_owner(f->v);
        if (r)
            return r;
    }
    const uint64_t mask = O_APPEND | O_NONBLOCK | O_NOATIME;
    __atomic_store_n(&f->flags, (f->flags & ~mask) | (arg & mask), __ATOMIC_RELEASE);
    return 0;
}

/* --- access, getcwd, chdir, readlinkat ------------------------------ */

struct vnode *access_resolve(uint64_t dirfd, uint64_t atflags, uint64_t *err)
{
    me()->access_real = !(atflags & AT_EACCESS);
    struct vnode *v = vn_resolve(dirfd, atflags, err);
    me()->access_real = false;
    return v;
}

bool vn_access_mode_ok(uint64_t mode) { return (mode & ~(uint64_t)(R_OK | W_OK | X_OK)) == 0; }

/* The dispatcher has narrowed both arguments to Linux ints. */
uint64_t faccessat2_args_ok(uint64_t mode, uint64_t flags)
{
    return vn_access_mode_ok(mode) &&
           !(flags & ~(uint64_t)(AT_SYMLINK_NOFOLLOW | AT_EACCESS | AT_EMPTY_PATH));
}

/* Whether nothing of v can be written: a regular file whose
 * filesystem has no write, a directory whose filesystem makes no
 * name, anything else that is no device (the initramfs's); and
 * anything but a device on a read-only mount (vfs.h, vnode_rdonly). */
static bool read_only(struct vnode *v)
{
    if (S_ISCHR(v->mode) || S_ISBLK(v->mode) || S_ISFIFO(v->mode))
        return false;
    if (vnode_rdonly(v))
        return true;
    if (S_ISDIR(v->mode))
        return v->ops->create == NULL;
    if (S_ISREG(v->mode))
        return !vnode_can_write(v);
    return v->ops->write == NULL;
}

uint64_t vn_access(struct vnode *v, uint64_t mode, uint64_t atflags)
{
    if ((mode & W_OK) && read_only(v))
        return ERR(EROFS);
    return vfs_may(v, mode, !(atflags & AT_EACCESS));
}

uint64_t file_access(struct file *f, uint64_t mode, uint64_t atflags)
{
    if (f->v != NULL)
        return vn_access(f->v, mode, atflags);
    struct kstat st;
    stream_stat(f, &st);
    return (mode & X_OK) && !(st.mode & 0111) ? ERR(EACCES) : 0;
}

/* sys_getcwd and sys_chdir are emitted (files/cwdcall.c, from
 * files/cwdcall.lean: get, use, put; get, then hand over or put).
 * Here are the primitives they call, with their contracts in
 * files/cwdcall_prims.h. */
struct fscontext *cwd_fs(void)
{
    struct proc *p = me()->proc;
    return p != NULL ? p->fs : NULL;
}
char *cwd_scratch(void) { return (char *)scratch(); }
static uint64_t cwd_check(struct vnode *v)
{
    uint64_t r = S_ISDIR(v->mode) ? vfs_may(v, X_OK, false) : 0;
    if (r)
        vnode_put(v);
    return r;
}

uint64_t cwd_lookup(bool root, struct vnode **out)
{
    if (root && sys_geteuid())
        return ERR(EPERM);
    uint64_t r = vfs_lookup(NULL, path(), true, out);
    return r ? r : cwd_check(*out);
}

/* Same ownership as a successful lookup, including for O_PATH. */
uint64_t cwd_fd(uint32_t fd, struct vnode **out)
{
    struct file *f = get(fd);
    if (f == NULL)
        return ERR(EBADF);
    *out = file_vnode_get(f);
    file_put(f);
    return *out == NULL ? ERR(ENOTDIR) : cwd_check(*out);
}

bool cwd_is_dir(struct vnode *v) { return S_ISDIR(v->mode); }

/* readlinkat's use (files/vncall.c calls it): a link's target by its
 * filesystem's readlink, at most SCRATCH_LEN bytes into the scratch
 * area, no NUL, and the count; EINVAL for a vnode that is no link or
 * whose filesystem has no readlink. A count above SCRATCH_LEN breaks
 * the operation's contract and panics, as the chunk helpers do. */
uint64_t vn_readlink(struct vnode *v)
{
    if (!S_ISLNK(v->mode) || v->ops->readlink == NULL)
        return ERR(EINVAL);
    uint64_t k = v->ops->readlink(v, (char *)scratch(), SCRATCH_LEN);
    if (!IS_ERR(k) && k > SCRATCH_LEN)
        panic("vfs: readlink filled %lu bytes of %d", k, SCRATCH_LEN);
    return k;
}

/* --- pipe2 ---------------------------------------------------------- */

/* sys_pipe2 and its two ends after the dispatcher's copy-out,
 * sys_pipe2_commit and sys_pipe2_abort, are emitted (files/pipe2call.c,
 * from files/pipe2call.lean: each descriptor reserved is committed or
 * given back, each file made committed or put, exactly once, and
 * nothing is committed unless the copy succeeded). Here are the
 * primitives they call (and fd_table, above), with their contracts in
 * files/pipe2call_prims.h. pipe2(fds, flags): the two descriptors
 * into the scratch area as Linux's two ints, the read end first.
 * O_CLOEXEC marks both, O_NONBLOCK makes both non-blocking; any other
 * flag is EINVAL. */
bool pipe2_flags_ok(uint64_t flags) { return (flags & ~(uint64_t)(O_CLOEXEC | O_NONBLOCK)) == 0; }

/* What the call's second half needs, after the eight bytes the
 * dispatcher copies out: only those eight leave the kernel. */
struct pipe2_kept {
    uint32_t fds[2];
    struct fdtable *t;
    uint64_t a, b;
    struct file *rd, *wr;
    uint64_t cloexec;
};
_Static_assert(sizeof(struct pipe2_kept) <= SCRATCH_LEN, "the scratch area holds pipe2's record");

void pipe2_keep(struct fdtable *t, uint64_t a, uint64_t b, struct file *rd, struct file *wr, bool cloexec)
{
    struct pipe2_kept k = { { (uint32_t)a, (uint32_t)b }, t, a, b, rd, wr, cloexec };
    memcpy(scratch(), &k, sizeof k);
}

void pipe2_kept(struct fdtable **t, uint64_t *a, uint64_t *b, struct file **rd, struct file **wr, uint64_t *cloexec)
{
    struct pipe2_kept k;
    memcpy(&k, scratch(), sizeof k);
    *t = k.t;
    *a = k.a;
    *b = k.b;
    *rd = k.rd;
    *wr = k.wr;
    *cloexec = k.cloexec;
}

/* --- poll ----------------------------------------------------------- */

/* poll(fds, nfds, timeout): nfds pollfds (at most POLL_MAX_FDS, which
 * is FD_MAX, RLIMIT_NOFILE; 8 bytes each: fd, events, revents) at user
 * address p, inside the user half. They stay in the caller's memory:
 * each scan reads them a pollfd at a time and writes each one's
 * revents back (files/pollscan.lean, emitted; poll_one below examines
 * one). Each file's poll operation answers what is ready now; a
 * descriptor that is not open is POLLNVAL. With nothing ready and a
 * timeout that allows waiting, the thread sleeps on the poll wait
 * queue (scheduler/pollwait.h) until an event wakes it, the timeout
 * runs out or a signal interrupts; the sequence read before the scan
 * is compared under the queue's lock, so an event during the scan is
 * not lost. The count of descriptors with events is returned; a fault
 * on a pollfd is EFAULT. */
struct kpollfd {
    int32_t fd;
    int16_t events;
    int16_t revents;
};
_Static_assert(sizeof(struct kpollfd) == POLLFD_LEN, "files/pollscan.lean's POLLFD_LEN");
_Static_assert(__builtin_offsetof(struct kpollfd, revents) == POLLFD_REVENTS, "its POLLFD_REVENTS");
_Static_assert(POLL_MAX_FDS == FD_MAX, "poll takes as many pollfds as the table holds descriptors");

/* The pollfd copy_in_scratch left in the scratch area, examined: its
 * revents in the area's first two bytes for copy_out_scratch, and 1
 * when they are not zero (files/pollscan_prims.h). */
uint64_t poll_one(void)
{
    struct kpollfd pf;
    memcpy(&pf, scratch(), sizeof pf);
    int16_t revents = 0;
    if (pf.fd >= 0) {
        struct file *f = get((uint64_t)pf.fd);
        if (f == NULL) {
            revents = POLLNVAL;
        } else {
            uint64_t ev = f->ops->poll != NULL ? f->ops->poll(f) : (POLLIN | POLLOUT);
            file_put(f);
            uint64_t want = (uint16_t)pf.events | POLLERR | POLLHUP;
            revents = (int16_t)(ev & want);
        }
    }
    memcpy(scratch(), &revents, POLLFD_REVENTS_LEN);
    return revents != 0;
}

/* The deadline in ticks for a timeout of ms milliseconds (negative:
 * forever, returned as 0), and the ticks left until it, 0 when it
 * has passed; a forever wait passes 0 ticks to the sleep, which does
 * not time out. Ticks of the boot CPU's timer, the clock
 * clock_gettime reads and a sleep's timeout counts (time/tick.c's
 * count is every CPU's together, n times as fast). */
static uint64_t boot_ticks(void)
{
    return __atomic_load_n(&ccb[0].ticks, __ATOMIC_RELAXED);
}

static uint64_t deadline_ticks(int64_t ms)
{
    if (ms < 0)
        return 0;
    return boot_ticks() + ((uint64_t)ms + TICK_MS) / TICK_MS + 1;
}

static uint64_t ticks_left(uint64_t deadline, bool forever)
{
    if (forever)
        return 0;
    uint64_t now = boot_ticks();
    return now < deadline ? deadline - now : 1;      /* 1: expired, a wait that returns at once */
}

/* Wait for an event or the deadline after a scan found nothing;
 * true to scan again, false to return the current count (timed out
 * or the deadline is now). A signal returns ERESTARTNOHAND through
 * *out. */
static bool poll_block(uint64_t seq, uint64_t deadline, bool forever, uint64_t *out)
{
    if (!forever && boot_ticks() >= deadline)
        return false;
    uint64_t r = poll_wait(seq, ticks_left(deadline, forever));
    if (r == SLEEPQ_INTR) {
        *out = ERR(ERESTARTNOHAND);                  /* EINTR when a handler runs, else restart */
        return false;
    }
    return true;
}

/* The deadline a poll waits to: the one a first call left in
 * sleep_deadline when a signal that ran no handler interrupted it
 * (the restart resumes that wait, as Linux's restart block does;
 * proc/sys.c's sleeps), else `fresh`. Forever and zero waits keep
 * none. */
static uint64_t poll_deadline(struct thread *t, uint64_t fresh, bool forever, bool zero)
{
    uint64_t deadline = fresh;
    if (t->sleep_deadline != 0 && !forever && !zero)
        deadline = t->sleep_deadline;
    t->sleep_deadline = 0;
    return deadline;
}

/* What a wait that ended without an event returns: 0 at the
 * deadline, or the signal's restart code, the deadline kept for the
 * restart (a handler run forgets it). */
static uint64_t poll_ended(struct thread *t, uint64_t out, uint64_t deadline, bool forever)
{
    if (out == ERR(ERESTARTNOHAND) && !forever)
        t->sleep_deadline = deadline;
    return out;
}

/* The scan-and-wait loop over the nfds pollfds at p, the dispatcher's
 * checked range, which each scan is handed unchanged. */
static uint64_t poll_core(uint64_t p, uint64_t nfds, uint64_t deadline, bool forever, bool zero)
{
    struct thread *t = me();
    for (;;) {
        uint64_t seq = poll_seq();                   /* before the scan: an event after it is not lost */
        uint64_t ready = poll_scan_user(p, nfds);    /* the count, at most nfds, or EFAULT */
        if (IS_ERR(ready) || ready > 0 || zero)
            return ready;
        uint64_t out = 0;
        if (!poll_block(seq, deadline, forever, &out))
            return poll_ended(t, out, deadline, forever);
    }
}

uint64_t sys_poll(uint64_t p, uint64_t nfds, uint64_t timeout_ms)
{
    if (nfds > POLL_MAX_FDS)
        return ERR(EINVAL);
    int64_t timeout = (int32_t)timeout_ms;           /* Linux's int: negative waits forever */
    bool forever = timeout < 0;
    uint64_t deadline = poll_deadline(me(), deadline_ticks(timeout), forever, timeout == 0);
    return poll_core(p, nfds, deadline, forever, timeout == 0);
}

/* --- epoll ---------------------------------------------------------- */

/* The trusted halves of epoll_ctl and epoll_pwait, and the primitives
 * of the emitted files/epoll.c that need this file's own (the
 * caller's descriptor table, its scratch area, a wait's deadline);
 * files/epoll_prims.h has their contracts and
 * arch/x86_64/INVARIANTS.md their lines. The interest list, the scan
 * and the wait's loop are emitted (files/epoll.lean). */

/* A descriptor asked for again: its file's serial and generation,
 * the generation read before the readiness, and the events ready
 * among those asked, EPOLLERR and EPOLLHUP. */
uint64_t epoll_probe(uint64_t fd, uint64_t ev, uint64_t *pid, uint64_t *pgen)
{
    struct file *f = get(fd);
    if (f == NULL) {
        *pid = 0;
        *pgen = 0;
        return 0;
    }
    *pid = f->serial;
    *pgen = f->ops->gen != NULL ? f->ops->gen(f) : 0;
    uint64_t now = f->ops->poll != NULL ? f->ops->poll(f) : (POLLIN | POLLOUT);
    file_put(f);
    return now & ((ev & (EPOLLIN | POLLPRI | EPOLLOUT | EPOLLRDHUP)) | EPOLLERR | EPOLLHUP);
}

struct kepoll_event {
    uint32_t events;
    uint64_t data;
} __attribute__((packed));
_Static_assert(sizeof(struct kepoll_event) == EPOLL_EVENT_LEN, "files/epoll.lean's EPOLL_EVENT_LEN");
_Static_assert(EPOLL_EVENT_LEN <= SCRATCH_LEN, "an event passes through the scratch area");
_Static_assert(EPOLLIN == POLLIN && EPOLLOUT == POLLOUT && EPOLLERR == POLLERR && EPOLLHUP == POLLHUP,
               "a file's poll answer is epoll's events");

void epoll_event_put(uint64_t m, uint64_t d)
{
    struct kepoll_event e = { (uint32_t)m, d };
    memcpy(scratch(), &e, sizeof e);
}

uint64_t epoll_block(uint64_t sq, uint64_t deadline, uint64_t forever)
{
    if (!forever && boot_ticks() >= deadline)
        return SLEEPQ_TIMEOUT;
    return poll_wait(sq, ticks_left(deadline, forever != 0));
}

/* epoll_ctl(epfd, op, fd, event): the dispatcher has copied the
 * event into the scratch area when the pointer was not NULL
 * (has_event), and answered EFAULT itself for a pointer that
 * faulted. The checks in Linux's order: a NULL event for ADD or MOD
 * (EFAULT), the two descriptors (EBADF), a file that cannot be
 * polled (EPERM), an epfd that is not an epoll or is fd's own file,
 * or an epoll as fd (EINVAL; Linux nests epolls, syscall/ABI.md), the
 * operation, EPOLLONESHOT and EPOLLEXCLUSIVE (EINVAL here). */
uint64_t sys_epoll_ctl(uint32_t epfd, uint64_t op, uint32_t fd, bool has_event)
{
    struct kepoll_event e = { 0, 0 };
    op = (uint32_t)op;
    if (op != EPOLL_CTL_DEL) {
        if (!has_event)
            return ERR(EFAULT);
        memcpy(&e, scratch(), sizeof e);
    }
    struct file *f = get(epfd);
    if (f == NULL)
        return ERR(EBADF);
    struct file *tf = get(fd);
    if (tf == NULL) {
        file_put(f);
        return ERR(EBADF);
    }
    uint64_t r;
    struct epoll *ep = epoll_of(f);
    if (tf->ops->poll == NULL)
        r = ERR(EPERM);
    else if (ep == NULL || f == tf || epoll_of(tf) != NULL)
        r = ERR(EINVAL);
    else if (op != EPOLL_CTL_ADD && op != EPOLL_CTL_MOD && op != EPOLL_CTL_DEL)
        r = ERR(EINVAL);
    else if ((e.events & (EPOLLONESHOT | EPOLLEXCLUSIVE)) != 0)
        r = ERR(EINVAL);
    else {
        r = epoll_ctl_slot(ep, op, fd, tf->serial, e.events, (e.events & EPOLLET) != 0, e.data);
        if (r == ERR(ENOSPC)) {
            /* A full list may hold stale registrations, which an
             * epoll_ctl leaves and a scan takes out (files/epoll.lean;
             * PLAN.md, e4): a peek of every slot, no wait, and the
             * ADD once more. Linux has no such limit to meet. */
            (void)epoll_wait_user(ep, 0, EPOLL_WATCH_MAX, 1, 1, 0, 0);
            r = epoll_ctl_slot(ep, op, fd, tf->serial, e.events, (e.events & EPOLLET) != 0, e.data);
        }
    }
    file_put(tf);
    file_put(f);
    return r;
}

/* epoll_pwait(epfd, events, maxevents, timeout, sigmask, size), and
 * epoll_wait as the same with no mask. The dispatcher has read the
 * mask and checked the array's range for `c` events, maxevents cut
 * to EPOLL_WATCH_MAX (no wait returns more); buf_ok is false when
 * that range is not the caller's, and the call then waits as Linux's
 * does and answers EFAULT only when there is an event to deliver. */
uint64_t sys_epoll_pwait(uint32_t epfd, uint64_t p, uint64_t maxevents, uint64_t c, uint64_t timeout_ms,
                         bool has_mask, uint64_t mask, bool buf_ok)
{
    int64_t max = (int32_t)maxevents;
    if (max <= 0 || max > EPOLL_MAXEVENTS)
        return ERR(EINVAL);
    if ((uint64_t)max > c)
        max = (int64_t)c;                            /* c is min(maxevents, EPOLL_WATCH_MAX) as 64 bits */
    struct file *f = get(epfd);
    if (f == NULL)
        return ERR(EBADF);
    struct epoll *ep = epoll_of(f);
    if (ep == NULL) {
        file_put(f);
        return ERR(EINVAL);
    }
    struct thread *t = me();
    int64_t timeout = (int32_t)timeout_ms;           /* Linux's int: negative waits forever */
    bool forever = timeout < 0;
    bool zero = timeout == 0;
    uint64_t deadline = poll_deadline(t, deadline_ticks(timeout), forever, zero);
    if (has_mask)
        signal_wait_mask(mask);                      /* for the wait; back at the return or after a handler */
    uint64_t r;
    if (buf_ok) {
        r = epoll_wait_user(ep, p, (uint64_t)max, zero, 0, deadline, forever);
    } else {
        r = epoll_wait_user(ep, 0, 1, zero, 1, deadline, forever);
        if (!IS_ERR(r) && r != 0)
            r = ERR(EFAULT);
    }
    file_put(f);
    return poll_ended(t, r, deadline, forever);
}

/* --- ppoll, select and pselect6 ------------------------------------- */

/* The dispatcher reads their timeouts and signal sets a word at a
 * time and hands them here as numbers (syscall/dispatch.lean). A
 * timeout of sec seconds and frac nanoseconds (a timespec) or
 * microseconds (select's timeval): its deadline in ticks, or false
 * for a value Linux refuses. A timeval's microseconds may exceed a
 * second; a timespec's nanoseconds may not. */
#define POLL_TICK_NS ((uint64_t)TICK_MS * 1000000ull)

static bool timeout_ticks(uint64_t sec, uint64_t frac, bool timeval, uint64_t *deadline, bool *zero)
{
    if ((int64_t)sec < 0 || (int64_t)frac < 0)
        return false;
    if (!timeval && frac >= 1000000000ull)
        return false;
    if (timeval) {
        sec += frac / 1000000ull;
        frac = (frac % 1000000ull) * 1000ull;
    }
    if (sec > (uint64_t)1 << 40)                     /* longer than the clock will run: as long as it can count */
        sec = (uint64_t)1 << 40;
    uint64_t ns = sec * 1000000000ull + frac;
    *zero = ns == 0;
    *deadline = boot_ticks() + (ns + POLL_TICK_NS - 1) / POLL_TICK_NS + 1;
    return true;
}

/* Where the three calls keep what the dispatcher's copies deliver
 * and collect, between its sites: the pack area of the thread's exec
 * buffer (threads/thread.h; execve's strings, idle while the thread
 * is in one of these calls: exec_begin resets it and execve reads
 * only what it packed): three descriptor sets in, three out, and the
 * time left, and the cut (SEL_BITS, below). A set is at most FD_MAX
 * bits, the size a table grows to, which is the reference kernel's
 * FD_SETSIZE. */
#define SEL_SET_BYTES (FD_MAX / 8)
#define SEL_AREA    ((uint8_t *)ucopy_buf()->pack)
#define SEL_IN(k)   (SEL_AREA + (k) * SEL_SET_BYTES)
#define SEL_OUT(k)  (SEL_AREA + (3 + (k)) * SEL_SET_BYTES)
#define SEL_LEFT    (SEL_AREA + 6 * SEL_SET_BYTES)
#define SEL_BITS    (SEL_LEFT + 16)
_Static_assert(FD_MAX % 64 == 0, "a descriptor set is whole words of the table's descriptors");
_Static_assert(7 * SEL_SET_BYTES <= sizeof(((struct exec_buf *)0)->pack), "the sets and the time fit the pack area");
_Static_assert(6 * SEL_SET_BYTES + 16 + 8 <= 7 * SEL_SET_BYTES, "the cut fits after the time");
_Static_assert(SEL_SET_BYTES <= SCRATCH_LEN, "a set passes through the scratch area");
_Static_assert(SEL_SET_BYTES == 128, "syscall/dispatch.lean's SEL_SET_BYTES: the bound its copies are proved against");

/* The time left to the deadline, as the call's own kind of timeout,
 * for the dispatcher to copy back where it read it. */
static void time_left_set(uint64_t deadline, bool forever, bool zero, bool timeval)
{
    uint64_t left[2] = { 0, 0 };
    uint64_t now = boot_ticks();
    if (!forever && !zero && now < deadline) {
        uint64_t ns = (deadline - now) * POLL_TICK_NS;
        left[0] = ns / 1000000000ull;
        left[1] = timeval ? (ns % 1000000000ull) / 1000ull : ns % 1000000000ull;
    }
    memcpy(SEL_LEFT, left, sizeof left);
}

void sys_time_left(void)
{
    memcpy(scratch(), SEL_LEFT, 16);
}

uint64_t sys_ppoll(uint64_t p, uint64_t nfds, bool has_time, uint64_t sec, uint64_t nsec, bool has_mask, uint64_t mask)
{
    if (nfds > POLL_MAX_FDS)
        return ERR(EINVAL);
    uint64_t fresh = 0;
    bool zero = false;
    if (has_time && !timeout_ticks(sec, nsec, false, &fresh, &zero))
        return ERR(EINVAL);
    bool forever = !has_time;
    uint64_t deadline = poll_deadline(me(), fresh, forever, zero);
    if (has_mask)
        signal_wait_mask(mask);                      /* for the wait; back at the return or after a handler */
    uint64_t r = poll_core(p, nfds, deadline, forever, zero);
    time_left_set(deadline, forever, zero, false);
    return r;
}

/* The bits of a descriptor set select looks at: n cut to the
 * table's size, FD_SMALL or FD_MAX as fd_size reads it under the
 * table's lock (files/fdg_thm.lean, size_read), as the reference
 * kernel cuts n to its table's max_fds (fs/select.c, core_sys_select).
 * A bit from the size up is neither read nor written, so a set bit
 * there whose descriptor is not open is no EBADF and is left as it
 * was; the sets' bytes, whole words of the bits, are at most
 * SEL_SET_BYTES, which the dispatcher's copies are proved against.
 * A negative n is select's EINVAL, and has no bytes. The cut is made
 * once a call, by sys_select_len, which the dispatcher runs before
 * the sets are copied in, and kept for sys_select (SEL_BITS): a
 * growth by another thread between the two changes neither the bytes
 * copied nor the bits scanned, as the reference kernel reads max_fds
 * once. */
static uint64_t select_bits(uint64_t n)
{
    int64_t bits = (int32_t)n;
    if (bits < 0)
        return 0;
    struct fdtable *t = files();
    uint64_t size = t != NULL ? fd_size(t) : 0;
    return (uint64_t)bits > size ? size : (uint64_t)bits;
}

uint64_t sys_select_len(uint64_t n)
{
    uint64_t bits = select_bits(n);
    memcpy(SEL_BITS, &bits, sizeof bits);
    return (bits + 63) / 64 * 8;
}

void sys_select_set(uint64_t k)
{
    if (k > 2)
        panic("sys_select_set: set %lu", k);
    memcpy(SEL_IN(k), scratch(), SEL_SET_BYTES);
}

void sys_select_get(uint64_t k)
{
    if (k > 2)
        panic("sys_select_get: set %lu", k);
    memcpy(scratch(), SEL_OUT(k), SEL_SET_BYTES);
}

static bool set_bit(const uint8_t *set, uint64_t fd)
{
    return (set[fd / 8] >> (fd % 8)) & 1;
}

/* One scan of the descriptors below `bits` named in the sets given:
 * the count of (descriptor, set) pairs ready, each marked in its set
 * out; ERR(EBADF) for a descriptor named and not open. */
static uint64_t select_scan(uint64_t bits, const bool has[3])
{
    static const uint64_t want[3] = { POLLIN | POLLHUP | POLLERR, POLLOUT | POLLERR, POLLPRI };
    uint64_t ready = 0;
    memset(SEL_OUT(0), 0, 3 * SEL_SET_BYTES);
    for (uint64_t fd = 0; fd < bits; fd++) {
        bool named = false;
        for (int k = 0; k < 3; k++)
            named = named || (has[k] && set_bit(SEL_IN(k), fd));
        if (!named)
            continue;
        struct file *f = get(fd);
        if (f == NULL)
            return ERR(EBADF);
        uint64_t ev = f->ops->poll != NULL ? f->ops->poll(f) : (POLLIN | POLLOUT);
        file_put(f);
        for (int k = 0; k < 3; k++) {
            if (has[k] && set_bit(SEL_IN(k), fd) && (ev & want[k]) != 0) {
                SEL_OUT(k)[fd / 8] |= (uint8_t)(1u << (fd % 8));
                ready++;
            }
        }
    }
    return ready;
}

/* select and pselect6 over the sets the dispatcher delivered: the
 * count of descriptors ready with the sets out holding them, 0 at
 * the timeout with the sets empty, or an error with nothing for the
 * dispatcher to copy back. */
uint64_t sys_select(uint64_t n, bool has_r, bool has_w, bool has_e, bool has_time, uint64_t sec, uint64_t frac,
                    bool pselect, bool has_mask, uint64_t mask)
{
    if ((int32_t)n < 0)
        return ERR(EINVAL);
    uint64_t bits = 0;
    memcpy(&bits, SEL_BITS, sizeof bits);          /* sys_select_len's cut, made before the sets came in */
    if (bits > FD_MAX)
        panic("sys_select: a cut of %lu bits", bits);
    const bool has[3] = { has_r, has_w, has_e };
    uint64_t fresh = 0;
    bool zero = false;
    if (has_time && !timeout_ticks(sec, frac, !pselect, &fresh, &zero))
        return ERR(EINVAL);
    bool forever = !has_time;
    struct thread *t = me();
    uint64_t deadline = poll_deadline(t, fresh, forever, zero);
    if (has_mask)
        signal_wait_mask(mask);
    uint64_t r;
    for (;;) {
        uint64_t seq = poll_seq();
        r = select_scan(bits, has);
        if (r != 0 || zero)
            break;
        uint64_t out = 0;
        if (!poll_block(seq, deadline, forever, &out)) {
            r = poll_ended(t, out, deadline, forever);
            break;
        }
    }
    time_left_set(deadline, forever, zero, !pselect);
    return r;
}

/* --- ioctl ---------------------------------------------------------- */

/* The bytes a request moves through the scratch area, for the
 * dispatcher's copies: the terminal's requests (devices/tty/tty.h),
 * the frame descriptor's (files/netdev.h), /dev/null's (files/mem.h),
 * 0 for every other. FIONBIO and FIONREAD copy in one direction
 * only, after descriptor lookup. Both entry points take the low
 * 32 bits of the request, including this first size lookup. */
uint64_t sys_ioctl_len(uint32_t req)
{
    if (req == FIONREAD)
        return 0;
    uint64_t n = tty_ioctl_len(req);
    if (n == 0)
        n = mem_ioctl_len(req);
    return n != 0 ? n : netdev_ioctl_len(req);
}

/* Linux stores the low word of the difference, even past EOF.
 * Take the same locks as SEEK_END and drop them before copyout. */
static uint64_t file_fionread(struct file *f, uint64_t arg)
{
    if (f->v && S_ISREG(f->v->mode)) {
        /* FUSE keeps the current size at the daemon. Ask with no
         * locks held. tmpfs supplies its size under the data lock. */
        struct kstat st;
        bool remote = f->v->ops->getattr && !data_locked(f);
        if (remote) {
            uint64_t r = vfs_getattr(f->v, &st);
            if (r)
                return r;
        }
        pos_lock(f);
        uint32_t n = (uint32_t)((remote ? st.size : f->v->size) - f->pos);
        pos_unlock(f);
        memcpy(scratch(), &n, sizeof n);
    } else {
        if (epoll_of(f))
            return ERR(EINVAL);
        if (!f->ops->ioctl)
            return ERR(ENOTTY);
        uint64_t r = f->ops->ioctl(f, FIONREAD, arg, scratch());
        if (r)
            return r;
    }
    if (arg > USER_TOP - sizeof(uint32_t) || copy_out_scratch(arg, sizeof(uint32_t)))
        return ERR(EFAULT);
    return 0;
}

/* sys_ioctl is emitted (files/fdcall.c, the second shape); its use,
 * with its contract in files/fdcall_prims.h: the file's operation
 * over the scratch area, which the dispatcher filled from arg when the
 * request has a structure and empties back afterwards. */
uint64_t file_ioctl(struct file *f, uint64_t req, uint64_t arg)
{
    /* Linux checks the descriptor before reading the int. Keep the
     * copy here, after sys_ioctl's lookup and O_PATH test, so even a
     * read-only argument works and a bad fd wins over a bad address. */
    if (req == FIONREAD)
        return file_fionread(f, arg);
    if (req == FIONBIO) {
        uint32_t value;
        if (arg > USER_TOP - sizeof value || copy_in_scratch(arg, sizeof value) != 0)
            return ERR(EFAULT);
        memcpy(&value, scratch(), sizeof value);
        if (value)
            __atomic_fetch_or(&f->flags, O_NONBLOCK, __ATOMIC_RELEASE);
        else
            __atomic_fetch_and(&f->flags, ~(uint64_t)O_NONBLOCK, __ATOMIC_RELEASE);
        return 0;
    }
    return f->ops->ioctl != NULL ? f->ops->ioctl(f, req, arg, scratch()) : ERR(ENOTTY);
}
