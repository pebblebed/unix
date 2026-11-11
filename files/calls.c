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
#include "files/fd.h"
#include "files/rw_prims.h"
#include "files/pipe.h"
#include "devices/tty/tty.h"
#include "scheduler/sleepq.h"
#include "scheduler/pollwait.h"
#include "time/tick.h"
#include "arch/x86_64/hal/apic.h"
#include "syscall/syscall.h"
#include "syscall/dispatch_prims.h"
#include "proc/proc.h"
#include "threads/thread.h"
#include "threads/thread_prims.h"
#include "scheduler/ccb.h"
#include "lib/string.h"
#include "lib/panic.h"

static struct thread *me(void) { return this_ccb()->current; }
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
    if (bare_files == NULL || IS_ERR(vfs_lookup_root("/dev/console", &cons)))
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

static void pos_lock(struct file *f)
{
    if (!(f->flags & FILE_STREAM))
        adaptive_acquire(&f->pos_lock);
}

static void pos_unlock(struct file *f)
{
    if (!(f->flags & FILE_STREAM))
        adaptive_release(&f->pos_lock);
}

/* --- read, write, getdents64 ---------------------------------------- */

uint64_t sys_read(uint64_t fd, uint64_t p, uint64_t n)
{
    struct file *f = get(fd);
    if (f == NULL)
        return ERR(EBADF);
    uint64_t r;
    if (!readable(f)) {
        r = ERR(EBADF);
    } else {
        pos_lock(f);
        r = vfs_read_user(f, p, n);
        pos_unlock(f);
    }
    file_put(f);
    return r;
}

uint64_t sys_write(uint64_t fd, uint64_t p, uint64_t n)
{
    struct file *f = get(fd);
    if (f == NULL)
        return ERR(EBADF);
    uint64_t r;
    if (!writable(f)) {
        r = ERR(EBADF);
    } else {
        pos_lock(f);
        r = vfs_write_user(f, p, n);
        pos_unlock(f);
    }
    file_put(f);
    return r;
}

uint64_t sys_getdents64(uint64_t fd, uint64_t p, uint64_t n)
{
    struct file *f = get(fd);
    if (f == NULL)
        return ERR(EBADF);
    uint64_t r;
    if (f->ops->readdir == NULL) {
        r = ERR(ENOTDIR);
    } else {
        pos_lock(f);
        r = vfs_getdents_user(f, p, n);
        pos_unlock(f);
    }
    file_put(f);
    return r;
}

/* --- Paths and open ------------------------------------------------- */

/* The path the dispatcher checked, into the thread's path buffer:
 * exec's copy (proc/exec.c), with a path too long for the buffer
 * reported as Linux names it. */
uint64_t vfs_path_in(uint64_t p)
{
    uint64_t r = exec_path(p);
    return r == ERR(E2BIG) ? ERR(ENAMETOOLONG) : r;
}

/* The directory a dirfd names, with a reference: the cwd for
 * AT_FDCWD (NULL here: vfs_lookup reads it), else the descriptor's
 * vnode, which must be a directory. */
static uint64_t start_dir(uint64_t dirfd, struct vnode **start)
{
    *start = NULL;
    if (dirfd == AT_FDCWD)
        return 0;
    struct file *f = get(dirfd);
    if (f == NULL)
        return ERR(EBADF);
    uint64_t r = 0;
    struct vnode *v = file_vnode_get(f);             /* the file's own reference keeps it until ours is taken */
    if (v == NULL) {
        r = ERR(ENOTDIR);
    } else if (!S_ISDIR(v->mode)) {
        vnode_put(v);
        r = ERR(ENOTDIR);
    } else {
        *start = v;
    }
    file_put(f);
    return r;
}

/* Resolve the path buffer against dirfd; an empty path with
 * AT_EMPTY_PATH names the dirfd itself. */
static uint64_t resolve(uint64_t dirfd, uint64_t atflags, struct vnode **out)
{
    struct vnode *start;
    uint64_t r = start_dir(dirfd, &start);
    if (IS_ERR(r))
        return r;
    if (path()[0] == 0) {
        if (!(atflags & AT_EMPTY_PATH) || start == NULL) {
            if (start != NULL)
                vnode_put(start);
            return ERR(ENOENT);
        }
        *out = start;
        return 0;
    }
    r = vfs_lookup(start, path(), out);
    if (start != NULL)
        vnode_put(start);
    return r;
}

uint64_t sys_openat(uint64_t dirfd, uint64_t flags, uint64_t mode)
{
    (void)mode;
    struct fdtable *t = files();
    if (t == NULL)
        return ERR(EPERM);
    struct vnode *v = NULL;
    uint64_t r = resolve(dirfd, 0, &v);
    if (IS_ERR(r)) {
        if (r == ERR(ENOENT) && (flags & O_CREAT))
            return ERR(EROFS);                       /* nothing can be made: every filesystem is read-only */
        return r;
    }
    if ((flags & O_CREAT) && (flags & O_EXCL)) {
        vnode_put(v);
        return ERR(EEXIST);
    }
    if ((flags & O_DIRECTORY) && !S_ISDIR(v->mode)) {
        vnode_put(v);
        return ERR(ENOTDIR);
    }
    if ((flags & O_TRUNC) && S_ISREG(v->mode) && (FILE_MODES(flags) & FILE_WRITE) && !(flags & O_PATH)) {
        vnode_put(v);
        return ERR(EROFS);
    }
    struct file *f = NULL;
    r = file_open_vnode(v, flags & (O_ACCMODE | O_APPEND | O_NONBLOCK | O_PATH | O_NOCTTY), &f);   /* O_NOCTTY for the
                                                                                                        console's open */
    vnode_put(v);
    if (IS_ERR(r))
        return r;
    r = fd_install(t, f, (flags & O_CLOEXEC) != 0, 0);
    if (IS_ERR(r))
        file_put(f);
    return r;
}

uint64_t sys_close(uint64_t fd)
{
    struct fdtable *t = files();
    return t != NULL ? fd_close(t, fd) : ERR(EBADF);
}

uint64_t sys_lseek(uint64_t fd, uint64_t off, uint64_t whence)
{
    struct file *f = get(fd);
    if (f == NULL)
        return ERR(EBADF);
    uint64_t r;
    if (f->ops->lseek == NULL) {
        r = ERR(ESPIPE);
    } else {
        pos_lock(f);
        r = f->ops->lseek(f, off, whence);
        pos_unlock(f);
    }
    file_put(f);
    return r;
}

/* --- stat ----------------------------------------------------------- */

static uint64_t stat_of(struct file *f, struct vnode *v)
{
    struct kstat st;
    uint64_t r;
    if (v != NULL) {
        r = vfs_getattr(v, &st);
    } else {                                         /* a file with no vnode: a pipe */
        memset(&st, 0, sizeof st);
        st.mode = S_IFIFO | 0600;
        st.nlink = 1;
        st.blksize = 4096;
        (void)f;
        r = 0;
    }
    if (!IS_ERR(r))
        memcpy(scratch(), &st, sizeof st);
    return r;
}

uint64_t sys_fstat(uint64_t fd)
{
    struct file *f = get(fd);
    if (f == NULL)
        return ERR(EBADF);
    uint64_t r = stat_of(f, f->v);
    file_put(f);
    return r;
}

uint64_t sys_stat(uint64_t dirfd, uint64_t atflags)
{
    struct vnode *v = NULL;
    uint64_t r = resolve(dirfd, atflags, &v);
    if (IS_ERR(r))
        return r;
    r = stat_of(NULL, v);
    vnode_put(v);
    return r;
}

/* --- dup, fcntl ----------------------------------------------------- */

uint64_t sys_dup(uint64_t fd)
{
    struct fdtable *t = files();
    struct file *f = get(fd);
    if (f == NULL)
        return ERR(EBADF);
    uint64_t r = fd_install(t, f, false, 0);
    if (IS_ERR(r))
        file_put(f);
    return r;
}

uint64_t sys_dup2(uint64_t oldfd, uint64_t newfd)
{
    struct fdtable *t = files();
    if (t == NULL)
        return ERR(EBADF);
    if (oldfd == newfd) {
        struct file *f = fd_lookup(t, oldfd);
        if (f == NULL)
            return ERR(EBADF);
        file_put(f);
        return newfd;
    }
    return fd_dup2(t, oldfd, newfd, false);
}

uint64_t sys_dup3(uint64_t oldfd, uint64_t newfd, uint64_t flags)
{
    struct fdtable *t = files();
    if (t == NULL)
        return ERR(EBADF);
    if (oldfd == newfd || (flags & ~(uint64_t)O_CLOEXEC) != 0)
        return ERR(EINVAL);
    return fd_dup2(t, oldfd, newfd, (flags & O_CLOEXEC) != 0);
}

uint64_t sys_fcntl(uint64_t fd, uint64_t cmd, uint64_t arg)
{
    struct fdtable *t = files();
    if (t == NULL)
        return ERR(EBADF);
    switch (cmd) {
    case F_DUPFD:
    case F_DUPFD_CLOEXEC: {
        struct file *f = fd_lookup(t, fd);
        if (f == NULL)
            return ERR(EBADF);
        uint64_t r = fd_install(t, f, cmd == F_DUPFD_CLOEXEC, arg);
        if (IS_ERR(r))
            file_put(f);
        return r;
    }
    case F_GETFD:
        return fd_get_cloexec(t, fd);                /* FD_CLOEXEC is 1 */
    case F_SETFD:
        return fd_set_cloexec(t, fd, (arg & FD_CLOEXEC) != 0);
    case F_GETFL: {
        struct file *f = fd_lookup(t, fd);
        if (f == NULL)
            return ERR(EBADF);
        uint64_t r = f->flags & (O_ACCMODE | O_APPEND | O_NONBLOCK | O_PATH);
        file_put(f);
        return r;
    }
    case F_SETFL: {
        struct file *f = fd_lookup(t, fd);
        if (f == NULL)
            return ERR(EBADF);
        uint64_t keep = f->flags & ~(uint64_t)(O_APPEND | O_NONBLOCK);
        __atomic_store_n(&f->flags, keep | (arg & (O_APPEND | O_NONBLOCK)), __ATOMIC_RELEASE);
        file_put(f);
        return 0;
    }
    default:
        return ERR(EINVAL);
    }
}

/* --- access, getcwd, chdir, readlinkat ------------------------------ */

/* As the one user, root: readable and writable files are every file
 * (a write to a read-only filesystem is EROFS), an executable one has
 * some execute bit. */
uint64_t sys_faccessat(uint64_t dirfd, uint64_t mode, uint64_t atflags)
{
    if ((mode & ~(uint64_t)(R_OK | W_OK | X_OK)) != 0)
        return ERR(EINVAL);
    struct vnode *v = NULL;
    uint64_t r = resolve(dirfd, atflags, &v);
    if (IS_ERR(r))
        return r;
    if ((mode & W_OK) && !S_ISCHR(v->mode))
        r = ERR(EROFS);
    else if ((mode & X_OK) && (v->mode & 0111) == 0)
        r = ERR(EACCES);
    vnode_put(v);
    return r;
}

/* The current directory's path into the scratch area: *len is its
 * length with the NUL, at most n (the dispatcher's bound). */
uint64_t sys_getcwd(uint64_t n, uint64_t *len)
{
    struct proc *p = me()->proc;
    *len = 0;
    if (p == NULL || p->fs == NULL)
        return ERR(EPERM);
    if (n > SCRATCH_LEN)
        n = SCRATCH_LEN;
    struct vnode *cwd = fscontext_cwd(p->fs);
    uint64_t r = vfs_path_of(cwd, (char *)scratch(), n);
    vnode_put(cwd);
    if (IS_ERR(r))
        return r;
    *len = r;
    return 0;
}

uint64_t sys_chdir(void)
{
    struct proc *p = me()->proc;
    if (p == NULL || p->fs == NULL)
        return ERR(EPERM);
    struct vnode *v = NULL;
    uint64_t r = vfs_lookup(NULL, path(), &v);
    if (IS_ERR(r))
        return r;
    if (!S_ISDIR(v->mode)) {
        vnode_put(v);
        return ERR(ENOTDIR);
    }
    fscontext_set_cwd(p->fs, v);                     /* takes over the reference */
    return 0;
}

/* No filesystem has symbolic links yet: the path's object is not a
 * link, or does not exist. */
uint64_t sys_readlinkat(uint64_t dirfd)
{
    struct vnode *v = NULL;
    uint64_t r = resolve(dirfd, 0, &v);
    if (IS_ERR(r))
        return r;
    r = S_ISLNK(v->mode) ? ERR(ENOSYS) : ERR(EINVAL);
    vnode_put(v);
    return r;
}

/* --- pipe2 ---------------------------------------------------------- */

/* pipe2(fds, flags): the two descriptors into the scratch area as
 * Linux's two ints, the read end first. O_CLOEXEC marks both,
 * O_NONBLOCK makes both non-blocking; any other flag is EINVAL. */
uint64_t sys_pipe2(uint64_t flags)
{
    struct fdtable *t = files();
    if (t == NULL)
        return ERR(EPERM);
    if ((flags & ~(uint64_t)(O_CLOEXEC | O_NONBLOCK)) != 0)
        return ERR(EINVAL);
    struct file *rd = NULL, *wr = NULL;
    uint64_t r = pipe_create(flags & O_NONBLOCK, &rd, &wr);
    if (IS_ERR(r))
        return r;
    bool cloexec = (flags & O_CLOEXEC) != 0;
    uint64_t a = fd_install(t, rd, cloexec, 0);
    if (IS_ERR(a)) {
        file_put(rd);
        file_put(wr);
        return a;
    }
    uint64_t b = fd_install(t, wr, cloexec, 0);
    if (IS_ERR(b)) {
        fd_close(t, a);
        file_put(wr);
        return b;
    }
    uint32_t fds[2] = { (uint32_t)a, (uint32_t)b };
    memcpy(scratch(), fds, sizeof fds);
    return 0;
}

/* --- poll ----------------------------------------------------------- */

/* poll(fds, nfds, timeout): the pollfds in the scratch area (nfds at
 * most POLL_MAX_FDS, 8 bytes each: fd, events, revents). Each file's
 * poll operation answers what is ready now; a descriptor that is not
 * open is POLLNVAL. With nothing ready and a timeout that allows
 * waiting, the thread sleeps on the poll wait queue
 * (scheduler/pollwait.h) until an event wakes it, the timeout runs
 * out or a signal interrupts; the sequence read before the scan is
 * compared under the queue's lock, so an event during the scan is
 * not lost. The count of descriptors with events is returned and the
 * revents written back. */
struct kpollfd {
    int32_t fd;
    int16_t events;
    int16_t revents;
};

/* One scan of the nfds pollfds at pf: the count with events, each
 * one's revents written. */
static uint64_t poll_scan(struct kpollfd *pf, uint64_t nfds)
{
    uint64_t ready = 0;
    for (uint64_t i = 0; i < nfds; i++) {
        pf[i].revents = 0;
        if (pf[i].fd < 0)
            continue;
        struct file *f = get((uint64_t)pf[i].fd);
        if (f == NULL) {
            pf[i].revents = POLLNVAL;
            ready++;
            continue;
        }
        uint64_t ev = f->ops->poll != NULL ? f->ops->poll(f) : (POLLIN | POLLOUT);
        file_put(f);
        uint64_t want = (uint16_t)pf[i].events | POLLERR | POLLHUP;
        pf[i].revents = (int16_t)(ev & want);
        if (pf[i].revents != 0)
            ready++;
    }
    return ready;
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

uint64_t sys_poll(uint64_t nfds, uint64_t timeout_ms)
{
    if (nfds > POLL_MAX_FDS)
        return ERR(EINVAL);
    struct kpollfd *pf = (struct kpollfd *)scratch();
    int64_t timeout = (int32_t)timeout_ms;           /* Linux's int: negative waits forever */
    bool forever = timeout < 0;
    uint64_t deadline = deadline_ticks(timeout);
    struct thread *t = me();
    if (t->sleep_deadline != 0 && !forever && timeout != 0)
        deadline = t->sleep_deadline;                /* restarted after a signal: the first call's deadline,
                                                        as Linux's restart block (proc/sys.c's sleeps) */
    t->sleep_deadline = 0;
    for (;;) {
        uint64_t seq = poll_seq();                   /* before the scan: an event after it is not lost */
        uint64_t ready = poll_scan(pf, nfds);
        if (ready > 0 || timeout == 0)
            return ready;
        uint64_t out = 0;
        if (!poll_block(seq, deadline, forever, &out)) {
            if (out == ERR(ERESTARTNOHAND) && !forever)
                t->sleep_deadline = deadline;        /* kept for the restart; a handler run forgets it */
            return out != 0 ? out : 0;               /* the deadline, or a signal */
        }
    }
}

/* --- ioctl ---------------------------------------------------------- */

/* The bytes a request moves through the scratch area, for the
 * dispatcher's copies: the terminal's requests (devices/tty/tty.h),
 * 0 for every other. */
uint64_t sys_ioctl_len(uint64_t req)
{
    return tty_ioctl_len(req);
}

/* ioctl(fd, req, arg): the file's operation over the scratch area,
 * which the dispatcher filled from arg when the request has a
 * structure and empties back afterwards. */
uint64_t sys_ioctl(uint64_t fd, uint64_t req, uint64_t arg)
{
    struct file *f = get(fd);
    if (f == NULL)
        return ERR(EBADF);
    uint64_t r = f->ops->ioctl != NULL ? f->ops->ioctl(f, req, arg, scratch()) : ERR(ENOTTY);
    file_put(f);
    return r;
}
