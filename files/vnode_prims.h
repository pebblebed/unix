/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The trusted side of files/vnode.c (generated from
 * files/vnode.lean): the calls through the tables of operations and
 * the storage of files and mounts. Each is taken in the model with
 * the contract written beside it; files/INVARIANTS.md has the
 * tables' contracts.
 *
 * None of these moves a count the model follows but as its line
 * says: the releases run after the count reached zero and act on
 * nothing vnode.c reads; the allocators hand out an object no one
 * else names. */
#pragma once
#include <stddef.h>
#include <stdint.h>
#include "files/vfs.h"
#include "lib/panic.h"

/* vnode_ops.release, at the put that took the count from one to
 * zero, with no lock held. The model: nothing (a prim). */
static inline void vnode_release(struct vnode *v)
{
    if (v->ops->release != NULL)
        v->ops->release(v);
}

/* file_ops.release, by the put that took the file's count from one
 * to zero, before the file's vnode is put. The model: nothing. */
static inline void file_release(struct file *f)
{
    if (f->ops->release != NULL)
        f->ops->release(f);
}

/* file_ops.open on a file just made, its vnode set: 0, or an error
 * and the file is put. The model: a choice of 0 or not. */
static inline uint64_t file_ops_open(struct file *f)
{
    return f->ops->open != NULL ? f->ops->open(f) : 0;
}

/* A file for an open of v with flags, its operations picked by the
 * vnode's type (vfs.c): one reference, the caller's, the vnode word
 * NULL, in memory when it returns (the allocator's last store is an
 * exchange); or NULL with *err the refusal. It takes no reference to
 * v. The model: a file not allocated made live with its count one,
 * or none. */
struct file *file_for_vnode(struct vnode *v, uint64_t flags, uint64_t *err);

/* The free of a file whose last reference is gone and whose vnode
 * word is NULL (file_put's teardown). The model: an exchange of the
 * allocator's view (kfree takes the slab's lock). */
void file_free(struct file *f);

/* A mount record for filesystem fs, zeroed: its root and covered
 * words NULL; or NULL with *err set. The model: a mount not
 * allocated made live, or none. */
struct mount *mount_alloc(const struct fs_type *fs, uint64_t *err);
void mount_free(struct mount *m);

/* fs_ops.mount: 0 with *root the filesystem's root and one reference
 * to it, the mount's from here on; or an error and no reference. The
 * model: a vnode made with count one, or the refusal. */
static inline uint64_t mount_fs(struct mount *m, const void *source, uint64_t source_len, struct vnode **root)
{
    *root = NULL;
    uint64_t r = m->fs->ops->mount(m, source, source_len, root);
    if (r != 0) {
        *root = NULL;
        return r;
    }
    if (*root == NULL)
        panic("vfs: %s mounted with no root", m->fs->name);   /* the fs_ops contract */
    return 0;
}
