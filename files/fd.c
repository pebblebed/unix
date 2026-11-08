/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Descriptor tables and filesystem contexts (files/fd.h). Trusted C.
 *
 * A table's slots are under its lock; a file's count is moved by
 * read-modify-writes: up when a slot takes it, down when a slot
 * drops it, so the count is the number of slots naming the file
 * across every table plus the callers holding a reference inside an
 * operation (fd_lookup's), and file_put frees the file when it
 * reaches zero. No operation blocks under the lock, and the lock is
 * taken under no other of the file layer's. The put of the last
 * share closes every slot, each a file_put, which may run a file's
 * release (a pipe's wake, a device's close) with no lock held. */
#include <stddef.h>
#include "files/fd.h"
#include "files/vfs.h"
#include "syscall/syscall.h"
#include "memory_management/slab_alloc/slab.h"
#include "lib/string.h"
#include "lib/panic.h"

/* --- Tables --------------------------------------------------------- */

struct fdtable *fdtable_new(void)
{
    struct fdtable *t = kmalloc(sizeof *t);
    if (t == NULL)
        return NULL;
    memset(t, 0, sizeof *t);
    t->lock = (struct adaptive)ADAPTIVE_INIT;
    t->refs = 1;
    return t;
}

struct fdtable *fdtable_copy(struct fdtable *src)
{
    struct fdtable *t = fdtable_new();
    if (t == NULL)
        return NULL;
    adaptive_acquire(&src->lock);
    for (unsigned i = 0; i < FD_MAX; i++)
        if (src->fd[i] != NULL)
            t->fd[i] = file_get(src->fd[i]);
    memcpy(t->cloexec, src->cloexec, sizeof t->cloexec);
    adaptive_release(&src->lock);
    return t;
}

struct fdtable *fdtable_get(struct fdtable *t)
{
    __atomic_fetch_add(&t->refs, 1, __ATOMIC_ACQ_REL);
    return t;
}

void fdtable_put(struct fdtable *t)
{
    if (__atomic_fetch_sub(&t->refs, 1, __ATOMIC_ACQ_REL) != 1)
        return;
    /* The last share: nobody else can reach the table, so no lock. */
    for (unsigned i = 0; i < FD_MAX; i++)
        if (t->fd[i] != NULL) {
            file_put(t->fd[i]);
            t->fd[i] = NULL;
        }
    kfree(t);
}

static bool cloexec_bit(struct fdtable *t, uint64_t fd)
{
    return (t->cloexec[fd / 64] >> (fd % 64)) & 1;
}

static void cloexec_set(struct fdtable *t, uint64_t fd, bool on)
{
    if (on)
        t->cloexec[fd / 64] |= UINT64_C(1) << (fd % 64);
    else
        t->cloexec[fd / 64] &= ~(UINT64_C(1) << (fd % 64));
}

void fdtable_close_exec(struct fdtable *t)
{
    struct file *drop[FD_MAX];
    unsigned ndrop = 0;
    adaptive_acquire(&t->lock);
    for (unsigned i = 0; i < FD_MAX; i++)
        if (t->fd[i] != NULL && cloexec_bit(t, i)) {
            drop[ndrop++] = t->fd[i];
            t->fd[i] = NULL;
            cloexec_set(t, i, false);
        }
    adaptive_release(&t->lock);
    for (unsigned i = 0; i < ndrop; i++)
        file_put(drop[i]);                           /* releases run with no lock held */
}

/* --- Descriptors ---------------------------------------------------- */

uint64_t fd_install(struct fdtable *t, struct file *f, bool cloexec, uint64_t minfd)
{
    if (minfd >= FD_MAX)
        return ERR(EINVAL);
    adaptive_acquire(&t->lock);
    for (uint64_t i = minfd; i < FD_MAX; i++)
        if (t->fd[i] == NULL) {
            t->fd[i] = f;                            /* the caller's reference becomes the slot's */
            cloexec_set(t, i, cloexec);
            adaptive_release(&t->lock);
            return i;
        }
    adaptive_release(&t->lock);
    return ERR(EMFILE);
}

struct file *fd_lookup(struct fdtable *t, uint64_t fd)
{
    if (fd >= FD_MAX)
        return NULL;
    adaptive_acquire(&t->lock);
    struct file *f = t->fd[fd];
    if (f != NULL)
        file_get(f);
    adaptive_release(&t->lock);
    return f;
}

uint64_t fd_close(struct fdtable *t, uint64_t fd)
{
    if (fd >= FD_MAX)
        return ERR(EBADF);
    adaptive_acquire(&t->lock);
    struct file *f = t->fd[fd];
    t->fd[fd] = NULL;
    cloexec_set(t, fd, false);
    adaptive_release(&t->lock);
    if (f == NULL)
        return ERR(EBADF);
    file_put(f);
    return 0;
}

uint64_t fd_dup2(struct fdtable *t, uint64_t oldfd, uint64_t newfd, bool cloexec)
{
    if (oldfd >= FD_MAX || newfd >= FD_MAX)
        return ERR(EBADF);
    adaptive_acquire(&t->lock);
    struct file *f = t->fd[oldfd];
    if (f == NULL) {
        adaptive_release(&t->lock);
        return ERR(EBADF);
    }
    struct file *old = t->fd[newfd];
    if (old != f)
        file_get(f);
    else
        old = NULL;                                  /* the same file: the slot keeps its reference */
    t->fd[newfd] = f;
    cloexec_set(t, newfd, cloexec);
    adaptive_release(&t->lock);
    if (old != NULL)
        file_put(old);
    return newfd;
}

uint64_t fd_get_cloexec(struct fdtable *t, uint64_t fd)
{
    if (fd >= FD_MAX)
        return ERR(EBADF);
    adaptive_acquire(&t->lock);
    uint64_t r = t->fd[fd] == NULL ? ERR(EBADF) : cloexec_bit(t, fd);
    adaptive_release(&t->lock);
    return r;
}

uint64_t fd_set_cloexec(struct fdtable *t, uint64_t fd, bool on)
{
    if (fd >= FD_MAX)
        return ERR(EBADF);
    adaptive_acquire(&t->lock);
    uint64_t r = 0;
    if (t->fd[fd] == NULL)
        r = ERR(EBADF);
    else
        cloexec_set(t, fd, on);
    adaptive_release(&t->lock);
    return r;
}

/* --- Contexts ------------------------------------------------------- */

struct fscontext *fscontext_new(struct vnode *root)
{
    struct fscontext *c = kmalloc(sizeof *c);
    if (c == NULL)
        return NULL;
    memset(c, 0, sizeof *c);
    c->lock = (struct adaptive)ADAPTIVE_INIT;
    c->refs = 1;
    c->root = vnode_get(root);
    c->cwd = vnode_get(root);
    c->umask = 022;
    return c;
}

struct fscontext *fscontext_copy(struct fscontext *src)
{
    struct fscontext *c = kmalloc(sizeof *c);
    if (c == NULL)
        return NULL;
    memset(c, 0, sizeof *c);
    c->lock = (struct adaptive)ADAPTIVE_INIT;
    c->refs = 1;
    adaptive_acquire(&src->lock);
    c->root = vnode_get(src->root);
    c->cwd = vnode_get(src->cwd);
    c->umask = src->umask;
    adaptive_release(&src->lock);
    return c;
}

struct fscontext *fscontext_get(struct fscontext *c)
{
    __atomic_fetch_add(&c->refs, 1, __ATOMIC_ACQ_REL);
    return c;
}

void fscontext_put(struct fscontext *c)
{
    if (__atomic_fetch_sub(&c->refs, 1, __ATOMIC_ACQ_REL) != 1)
        return;
    vnode_put(c->root);
    vnode_put(c->cwd);
    kfree(c);
}

struct vnode *fscontext_cwd(struct fscontext *c)
{
    adaptive_acquire(&c->lock);
    struct vnode *v = vnode_get(c->cwd);
    adaptive_release(&c->lock);
    return v;
}

struct vnode *fscontext_root(struct fscontext *c)
{
    adaptive_acquire(&c->lock);
    struct vnode *v = vnode_get(c->root);
    adaptive_release(&c->lock);
    return v;
}

void fscontext_set_cwd(struct fscontext *c, struct vnode *v)
{
    adaptive_acquire(&c->lock);
    struct vnode *old = c->cwd;
    c->cwd = v;
    adaptive_release(&c->lock);
    vnode_put(old);
}
