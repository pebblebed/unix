/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The trusted primitives of the emitted files/cwdcall.c (files/cwdcall.lean
 * names each by the text of its call; files/calls.c defines them). The
 * proof reads each one's answer as anything (a word of its own the
 * program never writes), so what it relies on is this list:
 *
 * cwd_fs(): the calling thread's group's filesystem context, borrowed
 *   (the group holds its reference across the call); NULL for a thread
 *   with no group or a group with no context. Touches no count.
 * cwd_scratch(): the calling thread's scratch area (SCRATCH_LEN bytes,
 *   syscall/syscall.h), where getcwd's path is written for the
 *   dispatcher to copy out. Touches no count.
 * cwd_lookup(root, &v): follow the path and check search permission.
 *   Require privilege for chroot. Keep one reference on success.
 * cwd_fd(fd, &v): holds the file while taking one vnode reference
 *   on success. A failed search or bad descriptor keeps none.
 * cwd_is_dir(v): S_ISDIR of v's mode, of a vnode the caller holds.
 *   Touches no count.
 *
 * The other calls are files/vfs.h's vfs_lookup (trusted, vfs.c: a
 * vnode with one reference for the caller on success, none on an
 * error) and vfs_path_of (trusted, vfs.c: reads the vnode the caller
 * holds and puts every reference it takes, so the caller's count is
 * as it was), files/fd.h's fscontext_cwd (the cwd
 * with one reference for the caller) and fscontext_set_cwd (takes over
 * the caller's reference), emitted from files/fscontext.lean,
 * vnode_put (emitted, files/vnode.c), the calls' one drop, and
 * files/pack_prims.h's clamp_len (emitted from files/pack.lean). */
#pragma once
#include <stdbool.h>
#include <stdint.h>

struct fscontext;
struct vnode;

struct fscontext *cwd_fs(void);
char *cwd_scratch(void);
uint64_t cwd_lookup(bool root, struct vnode **out);
uint64_t cwd_fd(uint32_t fd, struct vnode **out);
bool cwd_is_dir(struct vnode *v);
