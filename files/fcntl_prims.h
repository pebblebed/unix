/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The trusted primitives of the emitted files/fcntl.c (files/fcntl.lean
 * names each by the text of its call; files/calls.c defines them). The
 * proof reads each one's answer as anything (a word of its own the
 * program never writes), so what it relies on is this list:
 *
 * file_status_flags(f): f->flags & (O_ACCMODE | O_APPEND | O_NONBLOCK
 *   | O_PATH), F_GETFL's answer. Reads a file the caller holds and
 *   touches no count.
 * file_set_status_flags(f, arg): stores f->flags with O_APPEND and
 *   O_NONBLOCK as arg has them and every other bit as it was, one
 *   atomic release store (F_SETFL). The FILE_* bits, FILE_STREAM
 *   among them (files/fdcall_prims.h's position lock reads it), and
 *   the access mode are kept. Writes a file the caller holds and
 *   touches no count.
 *
 * fd_table is files/fdtab_prims.h's. The rest of fcntl.c's calls are
 * emitted and proved: fd.h's fd_lookup, fd_install, fd_get_cloexec and
 * fd_set_cloexec (each of the last two takes the table's lock and
 * holds no reference after it, files/fdg.lean), and files/vfs.h's
 * file_put (files/vnode.c), the one drop of a reference got. */
#pragma once
#include <stdint.h>

struct file;

uint64_t file_status_flags(struct file *f);
void file_set_status_flags(struct file *f, uint64_t arg);
