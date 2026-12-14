/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The trusted primitives of the emitted files/tmpfs_dir.c and
 * files/tmpfs_pages.c (files/tmpfs_dir.lean and files/tmpfs_pages.lean
 * name each by the text of its call; files/tmpfs.c defines them).
 * What the proofs rely on is this list.
 *
 * tmpfs_name_eq(e, name, len): whether record e's name is the len
 *   bytes at name. Reads e's name and the caller's bytes; called
 *   under the tmpfs's lock, of a record in a list. The model has a
 *   name as a number and this as the equality of two.
 * tmpfs_ent_name(e, name, len): the len bytes at name, len at most
 *   NAME_MAX, become e's name. Called under the tmpfs's lock, of the
 *   caller's record before it is in a list; writes e's name and
 *   nothing else. The model: the store of e's name.
 * tmpfs_ent_out(e, out): record e reported into *out: its node's
 *   inode number and type, and its name. Called under the tmpfs's
 *   lock, of a record in a list (so its node word is a node); reads
 *   e and its node's ino and mode, which are written once, and
 *   writes *out, the caller's. Nothing to the model.
 * tmpfs_frame_new(tag): a frame no one else has, its owner word tag,
 *   every byte zero; NULL when there is none to be had or the free
 *   frames are at the reserve (USER_FRAME_RESERVE, vm/space.h: a
 *   file's write does not take the last frames, as a program's
 *   write does not). The model: a frame whose owner word is free,
 *   claimed, its slots all NULL.
 * tmpfs_frame_free(f): a frame the caller alone has, of this list's
 *   making, back to the frame allocator. The model: its owner word
 *   freed.
 * tmpfs_frame_zero(f, z): bytes [z, FRAME_SIZE) of the frame of
 *   bytes f zeroed, z at most FRAME_SIZE; called under the node's
 *   lock, of a frame in the node's index, by a truncation that ends
 *   inside f's page. Writes those bytes and nothing else. The model:
 *   the ghost of which of the frame's bytes may be other than zero,
 *   cut to z.
 * tmpfs_slots(f): the TMPFS_SLOTS slots of an index frame, its
 *   bytes as pointers. */
#pragma once
#include <stdint.h>
#include "files/tmpfs.h"
#include "syscall/syscall.h"

uint64_t tmpfs_name_eq(const struct tmpfs_ent *e, const char *name, uint64_t len);
void tmpfs_ent_name(struct tmpfs_ent *e, const char *name, uint64_t len);
void tmpfs_ent_out(const struct tmpfs_ent *e, struct kdirent *out);
struct frame *tmpfs_frame_new(uint64_t tag);
/* After remove releases the name lock, set the removed node's ctime
 * (attributes outside the directory model), then vnode_put its
 * name's reference. That reference keeps this exact node alive. */
void tmpfs_unlinked(struct vnode *v);
/* After rename releases the lock, stamp the parents and moved node,
 * put its temporary reference and dispose of any replaced name. */
void tmpfs_renamed(struct vnode *sd, struct vnode *dd, struct vnode *x,
                   struct tmpfs_ent *victim, struct vnode *nd);
void tmpfs_frame_free(struct frame *f);
void tmpfs_frame_zero(struct frame *f, uint64_t z);
static inline struct frame **tmpfs_slots(struct frame *f) { return (struct frame **)frame_virt(f); }
