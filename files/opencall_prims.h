/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The trusted primitives of the emitted files/opencall.c
 * (files/opencall.lean names each by the text of its call;
 * files/calls.c defines them). The proof reads each one's answer as
 * anything (a word of its own the program never writes), so what it
 * relies on is this list:
 *
 * fd_table() (files/fdtab_prims.h) and vn_resolve(dirfd, a, &r)
 *   (files/vncall_prims.h, calls.c's resolve, trusted until grain c9:
 *   the one call that takes a vnode count) are those headers', with
 *   their contracts there.
 * open_atflags(flags): AT_SYMLINK_NOFOLLOW when (flags & O_NOFOLLOW)
 *   != 0, else 0; the atflags resolve is given (its last component
 *   followed unless O_NOFOLLOW). Reads its argument only.
 * The five yes-or-no reads, each exactly this C expression, reading
 *   the flags and a vnode the caller holds and touching no count:
 *   open_creates(flags):           (flags & O_CREAT) != 0
 *   open_excl(flags):              (flags & O_CREAT) && (flags & O_EXCL)
 *   open_not_dir(flags, v):        (flags & O_DIRECTORY) && !S_ISDIR(v->mode)
 *   open_truncates(flags, v):      (flags & O_TRUNC) && S_ISREG(v->mode) && !(flags & O_PATH)
 *   open_truncates_dir(flags, v):  (flags & O_TRUNC) && S_ISDIR(v->mode) && !(flags & O_PATH)
 *   v->mode is fixed when the vnode is made. O_TRUNC asks to write
 *   whatever the access mode, as Linux's build_open_flags has it
 *   (MAY_WRITE), and O_PATH drops it: on a filesystem that is
 *   read-only, as every one here is, a regular file is EROFS and a
 *   directory EISDIR (do_open, may_open).
 *
 * The rest are emitted: vnode_put, file_open_vnode and file_put
 * (files/vfs.h, files/vnode.c: the open takes a vnode reference of its
 * own, so the caller's is still the caller's to put, and on success
 * hands back a file with one reference) and fd_install (files/fd.h,
 * files/fd.c: on success the table takes the file's reference over;
 * on an error the reference is still the caller's). */
#pragma once
#include <stdbool.h>
#include <stdint.h>

struct vnode;

uint64_t open_atflags(uint64_t flags);
bool open_creates(uint64_t flags);
bool open_excl(uint64_t flags);
bool open_not_dir(uint64_t flags, struct vnode *v);
bool open_truncates(uint64_t flags, struct vnode *v);
bool open_truncates_dir(uint64_t flags, struct vnode *v);
