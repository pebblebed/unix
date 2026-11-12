/* Copyright 2026 Pebblebed Management Company, LLC. */
#ifndef FILES_MTAB_PRIMS_H
#define FILES_MTAB_PRIMS_H

/* What files/mtab.c, generated from files/mtab.lean, reads: the head
 * of the mount table, a list through struct mount's next with the
 * root mount last. Its one writer is mount_link, emitted beside the
 * readers; files/vfs.c's vfs_mount calls it only after mount_make has
 * filled the record. */

#include "files/vfs.h"

extern struct mount *mounts;

void mount_link(struct mount *m);

#endif
