/* Copyright 2026 Pebblebed Management Company, LLC. */
#ifndef FILES_MTAB_PRIMS_H
#define FILES_MTAB_PRIMS_H

/* What files/mtab.c, generated from files/mtab.lean, reads: the head
 * of the mount table, a list through struct mount's next with the
 * root mount last. files/vfs.c's vfs_mount is its one writer and
 * links a record only after mount_make has filled it. */

#include "files/vfs.h"

extern struct mount *mounts;

#endif
