/* Copyright 2026 Pebblebed Management Company, LLC. */
#ifndef FILES_IFS_PRIMS_H
#define FILES_IFS_PRIMS_H

/* The initramfs's inode, which files/initramfs.c builds at mount and
 * nothing writes after, and files/ifs.c, generated from
 * files/ifs.lean, reads: a directory's parent (NULL for the root),
 * its children in archive order through next, and each one's name. */

#include <stdint.h>
#include "files/vfs.h"

struct inode {
    struct vnode v;
    struct inode *canonical;
    struct adaptive page_lock;
    struct page_cache cache;
    struct clean_page *pages[32];
    struct inode *parent;
    struct inode *children;                          /* a directory's, in archive order */
    struct inode *next;                              /* the next sibling */
    const uint8_t *data;                             /* a regular file's bytes, in the archive */
    uint64_t aino;                                   /* the archive's inode number, for hard links; 0 none */
    char name[NAME_MAX + 1];
    uint8_t namelen;
};

_Static_assert(__builtin_offsetof(struct inode, v) == 0, "ifs.lean: an inode is its vnode's address");
_Static_assert(NAME_MAX < 256, "ifs.lean: a name's byte is a word per inode and offset below 256");

/* dir's parent for "..", dir itself where it has none; otherwise the
 * first child of dir whose name is the len bytes at name, or NULL. */
struct vnode *ifs_find(struct vnode *dir, const char *name, uint64_t len);

/* The (i - 2)th child of dir in archive order, the first two entries
 * of a listing being "." and ".."; NULL past the last child. */
struct vnode *ifs_child_at(struct vnode *dir, uint64_t i);

#endif
