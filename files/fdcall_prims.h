/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The trusted primitives of the emitted files/fdcall.c (files/fdcall.lean
 * names each by the text of its call; files/calls.c defines them). The
 * proof reads each one's answer as anything (a word of its own the
 * program never writes), so what it relies on is this list:
 *
 * fd_file(fd): the file descriptor fd names in the calling thread's
 *   table (its group's, or the bare threads'), with one reference
 *   taken for the caller by fd.c's fd_lookup (files/fd.lean's
 *   `lookup`); NULL, with no reference, for none. The one call of the
 *   shape that takes a count.
 * file_readable(f), file_writable(f): FILE_READ, FILE_WRITE in
 *   f->flags; file_has_readdir(f): f->ops->readdir is set. Each reads
 *   a file the caller holds and touches no count.
 * file_pos_lock(f), file_pos_unlock(f): take and release f's position
 *   lock (an adaptive lock, class file) when f is positioned, no
 *   FILE_STREAM; nothing for a stream. f->flags is written once, when
 *   the file is made (files/vfs.c), so the two agree. Neither touches
 *   a count.
 *
 * The uses are rw_prims.h's vfs_read_user, vfs_write_user and
 * vfs_getdents_user (emitted), which touch no count; the put is
 * files/vfs.h's file_put (emitted, files/vnode.c), the shape's one
 * drop. */
#pragma once
#include <stdbool.h>
#include <stdint.h>

struct file;

struct file *fd_file(uint64_t fd);
bool file_readable(struct file *f);
bool file_writable(struct file *f);
bool file_has_readdir(struct file *f);
void file_pos_lock(struct file *f);
void file_pos_unlock(struct file *f);
