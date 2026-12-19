/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The trusted side of files/vnode.c (generated from
 * files/vnode.lean): the calls through the tables of operations and
 * the storage of files and mounts, and what the path walk reads of
 * a path's text and of the mount table. Each is taken in the model
 * with the contract written beside it; files/INVARIANTS.md has the
 * tables' contracts.
 *
 * None of these moves a count the model follows but as its line
 * says: the releases run after the count reached zero and act on
 * nothing vnode.c reads; the allocators hand out an object no one
 * else names. */
#pragma once
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "files/vfs.h"
#include "files/wcount.h"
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
    if (f->v != NULL && S_ISREG(f->v->mode) && (f->flags & FILE_WRITE))
        vnode_access_put(f->v, true);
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

/* A mount record for filesystem fs from the pool, claimed: its root
 * and covered words NULL; or NULL with *err ENOSPC when all MOUNT_MAX
 * are in use. The model: a mount not allocated made live (a
 * compare-and-swap of its state), or none. mount_free takes back a
 * record whose two words are NULL. */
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

/* --- The path walk (vfs_step, vfs_walk) ------------------------------ */

/* Transfer the forward step's reference to its caller. The model's
 * output local is w. This store changes no count. */
static inline void walk_step_out(struct vnode **out, struct vnode *result)
{
    *out = result;
}

/* vnode_ops.lookup: 0 with *out the child and a reference the caller
 * owns, or an error and no vnode (ENOTDIR for a vnode with no
 * lookup). The core holds its reference to dir across the call
 * (files/vnode_inv.lean, lookup_holds). The model: a vnode with one
 * more reference, the filesystem's to give, or the refusal. */
static inline uint64_t vnode_lookup(struct vnode *dir, const char *name, uint64_t len, struct vnode **out)
{
    *out = NULL;
    if (dir->ops->lookup == NULL)
        return ERR(ENOTDIR);
    if (dir->ops->page_handle && (*out = mount_child(dir, name, len)))
        return 0;
    uint64_t r = dir->ops->lookup(dir, name, len, out);
    if (r != 0) {
        *out = NULL;
        return r;
    }
    if (*out == NULL)
        panic("vfs: a lookup succeeded with no vnode");   /* the vnode_ops contract */
    return 0;
}

/* What one component is, from dir (vfs.c): not to be looked up in a
 * vnode that is no directory; "." and, at the namespace's root, "..",
 * which stay; ".." elsewhere, which first climbs out of the mounts
 * dir is the root of; any other name. The model: any of the four. */
#define STEP_NOTDIR 0
#define STEP_SELF   1
#define STEP_UP     2
#define STEP_DOWN   3
uint64_t step_kind(struct vnode *dir, const char *name, uint64_t len, struct vnode *root);

/* The mount dir is the root of, and the mount that covers v, NULL
 * for none (files/mtab.c, generated from files/mtab.lean): read with
 * no lock from the pool's list, which never changes, and from the
 * records' words, which a mount or an unmount on another CPU may be
 * changing: each answers for the table at some instant of its run
 * (files/INVARIANTS.md, "The mount table after boot"). The model: any
 * mount or none. The walk takes its references through mount_up and
 * mount_down (files/mtabd.c, generated from files/mtabd.lean), which
 * take the mount lock, look at the record again and take the
 * reference under it: the vnode the record covers if dir is its root
 * now, the record's root if it covers w now, NULL otherwise. The
 * model: any vnode with its count incremented, or none. */
struct mount *mount_rooted_at(struct vnode *dir);
struct mount *mount_covering(struct vnode *v);
struct vnode *mount_up(struct mount *m, struct vnode *dir);
struct vnode *mount_down(struct mount *m, struct vnode *w);

/* A path's text as the walk reads it (files/path.c, generated from
 * files/path.lean, with step_kind above): path_begin says whether
 * the path is absolute; path_component finds the next component and
 * says what the walk does with it: the path is at its end, or what
 * is left is the last component and the caller wants its parent (the
 * name is stored through `name` and `namelen`); the component is
 * longer than NAME_MAX and what it would be looked up in is a
 * directory; what it would be looked up in, or the parent wanted, is
 * not a directory (a name too long under a file is ENOTDIR, as on
 * Linux, where the length is the directory's lookup's to refuse); a
 * step that is the last; a step that is not. path_wants_dir: the last
 * component ended in a slash and what it named is no directory. The
 * model: any answer. */
struct path_walk {
    const char *p;                  /* where the next component starts */
    const char *comp;               /* the component a step looks up, */
    uint64_t len;                   /* its length, */
    const char *end;                /* and the character after it */
};
#define PATH_END     0
#define PATH_TOOLONG 1
#define PATH_NOTDIR  2
#define PATH_LAST    3
#define PATH_STEP    4
uint64_t path_begin(struct path_walk *ws, const char *path);
uint64_t path_component(struct path_walk *ws, struct vnode *cur, bool want_last, const char **nmout,
                        uint64_t *nlout);
uint64_t path_wants_dir(const struct path_walk *ws, struct vnode *w);

/* The walk's frames (vfs.c), for the symbolic links vfs_walk_run
 * follows: a stack of the texts being read, on vfs_walk's stack. A
 * frame is opened where a link is followed: it keeps where the rest
 * of the text the link was found in begins, and the link, with the
 * reference the walk held to it, so the link's vnode is not released
 * while its text (vnode.link, files/vfs.h) is read. The frames are
 * one walk's own: no other thread reads or writes them. The model: a
 * local of the CPU, the open frames' links newest first
 * (files/vnode.lean, `stackList`); it does not see the texts.
 *
 * SYMLINK_MAX is the most links one lookup follows (Linux's
 * MAXSYMLINKS): vfs_walk_run counts them and answers ELOOP for the
 * next, so at most SYMLINK_MAX frames are ever open (walk_push
 * panics on one more: the bound is the caller's count, read, not
 * proved). */
#define SYMLINK_MAX 40
struct walk_frame {
    const char *rest;               /* where the text below goes on */
    struct vnode *link;             /* the link read above it, held */
};
/* dir: 0, or one more than the depth at which a last component
 * before a slash asked for a directory. */
struct walk_frames {
    uint64_t depth;                 /* frames open */
    uint64_t dir;
    bool umount;                    /* preserve expiry marks for this walk */
    struct walk_frame fr[SYMLINK_MAX];
};
/* No frame open. The model: the local zero. */
void walk_init(struct walk_frames *wf, bool umount);
/* want_last for path_component: the caller's, for the path itself; a
 * link's text is walked to its last component whoever asked. The
 * model does not read it. */
bool walk_last(const struct walk_frames *wf, bool want_last);
/* After a step found w by the component path_component answered wk
 * for (PATH_STEP or PATH_LAST): clear a mount's expiry mark on entry
 * unless this is umount2. Answer whether w is a symbolic link to
 * follow here: a link, and not the last component of its text, or
 * the caller follows, or a slash comes after it, or a link's text is
 * being read (its last component is not the lookup's own to leave
 * unfollowed: Linux, link_path_walk). It also keeps wf->dir: a last
 * component before a slash asks that what the lookup arrives at be a
 * directory, until a component of a text below it is walked. The
 * model: yes or no. */
uint64_t walk_link(struct walk_frames *wf, const struct path_walk *ws, struct vnode *w, uint64_t wk,
                   bool follow);
/* A frame for the link w, which the caller holds a reference to: the
 * frame takes that reference, and keeps where the text being read
 * goes on; the cursor is then at w's text, and the answer is
 * path_begin's of it: not zero for an absolute target. The model:
 * w's reference moved from the walk's hand to the newest frame, and
 * either answer. */
uint64_t walk_push(struct walk_frames *wf, struct path_walk *ws, struct vnode *w);
/* The newest frame closed: its link, with the frame's reference, now
 * the caller's to put, and (walk_pop) the cursor back where the text
 * below goes on; NULL with no frame open, the cursor untouched. The
 * model: the newest link out of the local, or NULL where it is
 * zero. */
struct vnode *walk_pop(struct walk_frames *wf, struct path_walk *ws);
struct vnode *walk_drop(struct walk_frames *wf);
/* With every frame closed and the text at its end: a slash asked for
 * a directory (wf->dir) and cur is none. The model: yes or no. */
uint64_t walk_wants_dir(const struct walk_frames *wf, struct vnode *cur);
