/* Copyright 2026 Pebblebed Management Company, LLC. */
#ifndef FILES_MTAB_PRIMS_H
#define FILES_MTAB_PRIMS_H

/* What files/mtab.c, generated from files/mtab.lean, reads: the head
 * of the mount table, a list through struct mount's next. The list
 * is the pool of MOUNT_MAX records, linked once by files/vfs.c's
 * vfs_init with mount_link, emitted beside the readers, before any
 * other CPU reads it, and never written again.
 *
 * What files/mtabd.c, generated from files/mtabd.lean, calls and
 * does not emit: the mount lock (class mount, concurrency/LOCKORDER),
 * under which every write of a record's root and covered words and of
 * a vnode's mounted flag is made after boot, and under which a
 * remount writes a mount's rdonly word (files/tmpfs.c's
 * tmpfs_remount, trusted; files/INVARIANTS.md, "A tmpfs's remount");
 * and mount_busy, the
 * filesystem's answer to an unmount (fs_ops.busy; not zero for a
 * filesystem with no such operation), asked under the lock. To the
 * model mount_busy is any answer: that it is exact is the
 * filesystem's (files/vfs.h, fs_ops). */

#include "files/vfs.h"
#include "concurrency/adaptive.h"

extern struct mount *mounts;
extern struct adaptive mount_lock;

void mount_link(struct mount *m);
uint64_t mount_busy(struct mount *m);

/* files/mtabd.c. mount_add publishes the claimed record m (from
 * mount_alloc; its filesystem has made root, whose reference becomes
 * the record's) as a mount over at, which the caller holds: 0, or
 * EBUSY, EINVAL and nothing changed (the caller still owns root's
 * reference and the record). mount_remove unpublishes the mount m
 * whose root the caller holds and names: 0 with both the record's
 * references put and the record the caller's to free (mount_free),
 * or EINVAL (m's root is not root now, or m is the root mount) or
 * EBUSY (mount_busy) and nothing changed. */
uint64_t mount_add(struct mount *m, struct vnode *at, struct vnode *root);
uint64_t mount_remove(struct mount *m, struct vnode *root);

#endif
