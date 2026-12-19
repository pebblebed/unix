/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The trusted primitives of the emitted files/opencall.c
 * (files/opencall.lean names each by the text of its call;
 * files/calls.c defines them). The proof reads each one's answer as
 * anything (a word of its own the program never writes), so what it
 * relies on is this list:
 *
 * fd_table() (files/fdtab_prims.h) is that header's, with its
 *   contract there.
 * open_resolve(dirfd, flags, mode, &r): the open's vnode with a
 *   reference, the caller's, and r 0 where the path named it or
 *   OPEN_MADE where this call's create answered it; or NULL, no
 *   reference, and the error in r. After the create checks below,
 *   it is vn_resolve(dirfd, open_atflags(flags), &r) as specified
 *   in files/vncall_prims.h, with access and O_NOATIME checked.
 *   Where that names nothing and the open
 *   creates (O_CREAT without O_PATH), the
 *   parent directory found by vfs_lookup_parent and the file asked
 *   of its filesystem (vnode_ops.create, files/vfs.h: the name's
 *   search and making one step, O_EXCL's refusal the filesystem's).
 *   A create with O_DIRECTORY gets EINVAL before lookup. For a
 *   create with a trailing slash only the parent is walked. Its
 *   errors stand. Otherwise the answer is EISDIR except for O_EXCL
 *   on the root or a final dot or dot-dot (EEXIST). Where the
 *   parent's filesystem has no create, or the parent is on a
 *   read-only mount (files/vfs.h, vnode_rdonly), r is ENOENT and
 *   the fact is kept for open_creates in the thread's scratch area,
 *   which no other primitive of an open touches. Trusted: the one call that
 *   takes a vnode count, and the parent walk's (until PLAN.md's g6;
 *   files/INVARIANTS.md, "The tmpfs").
 * open_atflags(flags) gives AT_SYMLINK_NOFOLLOW for O_NOFOLLOW or
 *   an exclusive create (O_CREAT and O_EXCL without O_PATH), else
 *   zero. It reads only its argument.
 * The five yes-or-no reads, each reading the flags, a vnode the
 *   caller holds and what is said here, and touching no count
 *   (creating: O_CREAT without O_PATH, which drops it as Linux's
 *   build_open_flags does):
 *   open_creates(flags):           creating, and this thread's last
 *                                  open_resolve found the parent with
 *                                  no create operation or on a
 *                                  read-only mount: EROFS
 *   open_excl(flags, r):           creating && (flags & O_EXCL) &&
 *                                  r != OPEN_MADE: the name was there
 *   open_not_dir(flags, v):        (flags & O_DIRECTORY) && !S_ISDIR(v->mode)
 *   open_truncates(flags, v):      (flags & O_TRUNC) && S_ISREG(v->mode) &&
 *                                  !(flags & O_PATH) && (v->ops->open == NULL
 *                                  || vnode_rdonly(v))
 *   open_truncates_dir(flags, v):  ((flags & O_TRUNC) || (flags & O_CREAT)) &&
 *                                  S_ISDIR(v->mode) && !(flags & O_PATH)
 *   v->mode and v->ops are fixed when the vnode is made, and
 *   vnode_rdonly(v) while v is reachable (its mount's word). O_TRUNC
 *   asks to write whatever the access mode, as Linux's
 *   build_open_flags has it (MAY_WRITE), and O_PATH drops it: a
 *   regular file of a filesystem with no open operation, which is
 *   read-only, or of a read-only mount, is EROFS, and a directory
 *   EISDIR, as it is under
 *   O_CREAT (do_open, may_open). A regular file of a filesystem with
 *   an open is truncated by it: file_open_vnode is handed O_TRUNC
 *   and files/vfs.c's file_for_vnode asks the filesystem
 *   (vnode_ops.open) once the file is made.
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

#define OPEN_MADE 1                 /* open_resolve's r: this call's create answered */

struct vnode *open_resolve(uint64_t dirfd, uint64_t flags, uint64_t mode, uint64_t *r);
uint64_t open_atflags(uint64_t flags);
bool open_creates(uint64_t flags);
bool open_excl(uint64_t flags, uint64_t r);
bool open_not_dir(uint64_t flags, struct vnode *v);
bool open_truncates(uint64_t flags, struct vnode *v);
bool open_truncates_dir(uint64_t flags, struct vnode *v);
