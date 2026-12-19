/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The trusted primitives of the emitted files/fcntl.c (files/fcntl.lean
 * names each by its call text, files/calls.c and files/flock.c
 * define them). The
 * proof reads each one's answer as anything (a word of its own the
 * program never writes), so what it relies on is this list:
 *
 * posix_lock(t, fd, f, cmd): consumes the record in thread scratch,
 * replacing it on a successful query. May sleep. The file reference
 * stays with the caller throughout.
 * file_status_flags(f): f->flags & (O_ACCMODE | O_APPEND | O_NONBLOCK
 *   | O_NOATIME | O_PATH), F_GETFL's answer. Reads a file the caller
 *   holds and touches no count.
 * file_set_status_flags(f, arg): sets O_APPEND, O_NONBLOCK and
 *   O_NOATIME from arg in one atomic release store (F_SETFL).
 *   Adding O_NOATIME requires root or the owner. A failed check
 *   returns an error and leaves the flags unchanged.
 *   It keeps every other bit, including the access mode and
 *   FILE_STREAM (files/fdcall_prims.h's position lock reads it).
 *   Writes a file the caller holds and touches no count.
 *
 * fd_table is files/fdtab_prims.h's. The rest of fcntl.c's calls are
 * emitted and proved: fd.h's fd_lookup, fd_install, fd_get_cloexec and
 * fd_set_cloexec (each of the last two takes the table's lock and
 * holds no reference after it, files/fdg.lean), and files/vfs.h's
 * file_put (files/vnode.c), the one drop of a reference got. */
#pragma once
#include <stdint.h>

#include "files/flock.h"

uint64_t file_status_flags(struct file *f);
uint64_t file_set_status_flags(struct file *f, uint64_t arg);
