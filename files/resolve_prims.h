/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The trusted primitives of the emitted files/resolve.c (files/resolve.lean
 * names each by the text of its call), and the two functions it
 * defines. The proof reads each primitive's answer as anything (a word
 * of its own the program never writes), so what it relies on is this
 * list:
 *
 * fd_file(fd): files/fdcall_prims.h's (calls.c): the file fd names in
 *   the calling thread's table with one reference for the caller, or
 *   NULL with none.
 * cwd_is_dir(v): files/cwdcall_prims.h's (calls.c): S_ISDIR of v's
 *   mode, of a vnode the caller holds; touches no count.
 * resolve_path_empty() (calls.c): the thread's path buffer (exec's
 *   copy of the path the dispatcher checked) is the empty string;
 *   resolve_path() (calls.c): that buffer; resolve_path_absolute()
 *   (calls.c): its first byte is '/'. None touches a count, and
 *   nothing between the reads writes the buffer.
 * resolve_at_empty(atflags) (calls.c): AT_EMPTY_PATH is in atflags;
 *   reads its argument only.
 * resolve_follows(atflags) (calls.c): AT_SYMLINK_NOFOLLOW is not in
 *   atflags, the follow flag resolve's lookups pass; reads its
 *   argument only.
 * vfs_lookup(start, path, follow, out) (files/vfs.c, trusted; its own
 *   references are grains g7 and g8's): path walked from start (the
 *   thread's cwd when start is NULL), a symbolic link that is the last
 *   component followed exactly when follow is true (files/vfs.h,
 *   vfs_walk, for the links elsewhere in the path); 0 with *out the vnode it names
 *   and one reference for the caller, or an error with *out as it was
 *   (vfs_walk stores *out only when it answers 0). It takes and drops
 *   its own reference to start: start stays the caller's. The empty
 *   path names start itself (the cwd when start is NULL): vfs_walk's
 *   first component is the end, and *out is the start it was given.
 *
 * The rest of resolve.c's calls are emitted and proved: files/vfs.h's
 * file_vnode_get (a reference for the caller, or NULL), file_put and
 * vnode_put (files/vnode.c). */
#pragma once
#include <stdbool.h>
#include <stdint.h>
#include "files/fdcall_prims.h"
#include "files/cwdcall_prims.h"

struct vnode;

bool resolve_path_empty(void);
const char *resolve_path(void);
bool resolve_path_absolute(void);
bool resolve_at_empty(uint64_t atflags);
bool resolve_follows(uint64_t atflags);

/* Emitted, files/resolve.c. start_dir: the directory dirfd names, with
 * a reference, in *start (NULL for AT_FDCWD, and on an error), and 0;
 * or ERR(EBADF) for no file, ERR(ENOTDIR) for a file whose vnode is
 * none or not a directory, every reference got on the way dropped.
 * resolve: the path buffer against dirfd, AT_EMPTY_PATH in atflags
 * honoured as Linux does where files/resolve.lean says: 0 with *out a vnode and one reference for the caller, or
 * an error with *out as it was and every reference got dropped
 * (resolve_tr, files/resolve.lean). calls.c calls resolve. */
uint64_t start_dir(uint64_t dirfd, struct vnode **start);
uint64_t resolve(uint64_t dirfd, uint64_t atflags, struct vnode **out);
