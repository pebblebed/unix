/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The trusted primitives of the emitted files/vncall.c (files/vncall.lean
 * names each by the text of its call; files/calls.c defines them). The
 * proof reads each one's answer as anything (a word of its own the
 * program never writes), so what it relies on is this list:
 *
 * vn_resolve(dirfd, atflags, err): calls.c's resolve, the thread's
 *   path buffer against dirfd (AT_EMPTY_PATH in atflags honoured):
 *   the vnode it names with one reference taken for the caller and
 *   *err = 0, or NULL with no reference and *err the error. resolve
 *   answers 0 only with a vnode (vfs_walk sets *out exactly when it
 *   returns 0), so NULL is the hand-written C's IS_ERR. The one call
 *   of the shape that takes a count; every reference it takes on the
 *   way (start_dir's file and directory, the walk's) it drops or
 *   hands back.
 * vn_stat_flags_ok(flags) accepts AT_SYMLINK_NOFOLLOW,
 *   AT_NO_AUTOMOUNT and AT_EMPTY_PATH only.
 * file_access(f, mode) reads the held file. With a vnode it calls
 *   vn_access. Otherwise only X_OK needs a permission bit, from
 *   the same attributes as fdcall_prims.h's file_stat.
 * vn_access_mode_ok(mode): mode has no bit but R_OK, W_OK and X_OK.
 *   Reads its argument only.
 * vn_stat(v): calls.c's stat_of of v, the kstat into the thread's
 *   scratch area; its result, vfs_getattr's.
 * vn_statfs(v): calls.c's statfs_of of v, vfs_statfs's struct
 *   statfs into the thread's scratch area; its result, vfs_statfs's.
 *   It may block (a FUSE mount asks its daemon), holding no lock.
 * vn_access(v, mode): as the one user, root: ERR(EROFS) for W_OK on
 *   a vnode of a read-only filesystem that is no character device (a
 *   regular file whose filesystem has no write, a directory whose
 *   filesystem has no create: files/vfs.h, vnode_ops; a tmpfs's are
 *   writable; or any vnode of a read-only mount, vnode_rdonly), else
 *   ERR(EACCES) for X_OK on a vnode
 *   that is not a directory and has no execute bit (root searches any
 *   directory, as on Linux), else 0.
 * vn_readlink(v): for a symbolic link, its filesystem's readlink
 *   into the thread's scratch area, at most SCRATCH_LEN bytes of the
 *   target with no NUL, and the count (panics on more); else
 *   ERR(EINVAL): EINVAL exactly for a vnode that is no link (or whose
 *   filesystem has no readlink), which sys_readlinkat reads as ENOENT
 *   for an empty path.
 * sys_readlinkat's empty path calls resolve_prims.h's
 *   resolve_path_empty and fd_file (calls.c) and vfs.h's
 *   file_vnode_get and file_put (emitted, files/vnode.c), with their
 *   contracts there.
 * The uses read a vnode the caller holds and touch no count. The put
 * is files/vfs.h's vnode_put (emitted, files/vnode.c), the shape's one
 * drop. */
#pragma once
#include <stdbool.h>
#include <stdint.h>

struct vnode;
struct file;

bool vn_stat_flags_ok(uint64_t flags);
uint64_t file_access(struct file *f, uint64_t mode);

struct vnode *vn_resolve(uint64_t dirfd, uint64_t atflags, uint64_t *err);
bool vn_access_mode_ok(uint64_t mode);
uint64_t vn_stat(struct vnode *v);
uint64_t vn_statfs(struct vnode *v);
uint64_t vn_access(struct vnode *v, uint64_t mode);
uint64_t vn_readlink(struct vnode *v);
