/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The filesystem type "fuse" (files/fuse_mount.c, trusted; PLAN.md,
 * u1d): what mount(2) and umount2(2) (files/mountcall.c) hand it and
 * ask of it. The connection is files/fuse.h's; the operations on the
 * mount's files are u1e's, and until then the root answers as
 * fuse_mount.c says. */
#pragma once
#include <stdbool.h>
#include <stdint.h>

struct fuse_conn;
struct mount;

/* vfs_mount's source for "fuse": the connection (the caller's
 * reference; the filesystem takes one of its own when the mount is
 * made) and the options its root is made with. */
struct fuse_mount_args {
    struct fuse_conn *conn;
    uint32_t rootmode;                  /* S_IFDIR and the permission bits */
    uint32_t uid, gid;
    uint64_t max_read;                  /* 0: not given (kept for u1e's INIT) */
    uint64_t flags;                     /* bit 0 default_permissions, bit 1 allow_other */
    uint64_t stflags;                   /* statfs's f_flags (files/vfs.h's ST_*) of mount(2)'s flags */
};

void fusefs_register(void);
/* m is a mount of this filesystem. */
bool fusefs_owns(const struct mount *m);
/* MNT_FORCE: the connection aborted, as Linux's umount_begin does,
 * whatever the unmount then answers. */
void fusefs_force(struct mount *m);
/* MNT_EXPIRE: 0 when the mount was marked by an earlier call and may
 * now be unmounted; ERR(EBUSY) while a vnode of it is held beyond the
 * caller's one; else it is marked, ERR(EAGAIN). A hint, read with no
 * lock: the unmount itself asks busy again under the mount lock. */
uint64_t fusefs_expire(struct mount *m);
