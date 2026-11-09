/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Filesystem contexts (files/fd.h): a group's root and current
 * directory, each a vnode reference, and its umask, under one
 * adaptive lock, counted by the groups that share it. Trusted C, in
 * the descriptor table's shape (files/fd.lean, which is emitted as
 * fd.c): every operation is one section of the context's lock with a
 * vnode's count moved by vnode_get and vnode_put; the proof of the
 * vnode count over this text is owed (PLAN.md, proof backlog). */
#include <stddef.h>
#include "files/fd.h"
#include "files/vfs.h"
#include "memory_management/slab_alloc/slab.h"
#include "lib/string.h"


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
