/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The trusted primitives of the emitted files/fdcall.c (files/fdcall.lean
 * names each by the text of its call; files/calls.c defines them). The
 * proof reads each one's answer as anything (a word of its own the
 * program never writes), so what it relies on is this list:
 *
 * fd_file(fd): the file descriptor fd names in the calling thread's
 *   table (its group's, or the bare threads'), with one reference
 *   taken for the caller by fd.c's fd_lookup (files/fdg.lean's
 *   `lookup`); NULL, with no reference, for none. The one call of the
 *   shape that takes a count.
 * file_readable(f), file_writable(f): FILE_READ, FILE_WRITE in
 *   f->flags; file_has_readdir(f): f->ops->readdir is set. Each reads
 *   a file the caller holds and touches no count.
 * file_pos_lock(f), file_pos_unlock(f): take and release f's position
 *   lock (an adaptive lock, class file) when f is positioned, no
 *   FILE_STREAM; nothing for a stream. FILE_STREAM is set when the file
 *   is made (files/vfs.c) and every later store to f->flags keeps it
 *   (F_SETFL's file_set_status_flags, fcntl_prims.h, writes O_APPEND,
 *   O_NOATIME and O_NONBLOCK only). Neither touches a count.
 * file_prepare_lock faults the buffer in before file_pos_lock
 *   for positioned files and pipes. The preparation is advisory.
 * file_transfer runs the emitted read, write or getdents loop.
 *   A zero-length scalar read can call vnode read directly with
 *   no buffer or return EISDIR. Empty readv elements skip both.
 *   A switch from FUSE to a socket between readv elements ends
 *   the read before the socket can reuse the request's stage.
 *   On a retry it releases the position and data locks before
 *   faulting, then takes them again. The caller retains its pin.
 * file_is_path(f): (f->flags & O_PATH) != 0, the file was opened
 *   O_PATH (a bit set when the file is made and never stored again);
 *   reads a file the caller holds and touches no count.
 * file_has_lseek(f): f->ops->lseek is set; reads a file the caller
 *   holds and touches no count.
 * file_lseek(f, off, whence): f->ops->lseek(f, off, whence), called
 *   only when file_has_lseek(f), under the position lock when f is
 *   positioned; moves f's position and touches no count.
 * file_stat(f): calls.c's stat_of(f, f->v), the attributes of f's
 *   vnode (synthetic when f has none) into the thread's scratch
 *   area, 0 or the getattr's error; touches no count.
 * file_statfs(f): calls.c's statfs_of(f, f->v), the struct statfs
 *   of f's vnode's filesystem (pipefs's or anon_inodefs' when f has
 *   none) into the thread's scratch area, 0 or the filesystem's
 *   error; may block (a FUSE mount asks its daemon), holding no lock;
 *   touches no count.
 * file_ioctl(f, req, arg): FIONBIO reads a user int at arg and sets
 *   or clears O_NONBLOCK, leaving flags alone on EFAULT. FIONREAD
 *   copies out one int only after a successful query. Otherwise
 *   f->ops->ioctl(f, req, arg, scratch) when f
 *   has an ioctl, else ERR(ENOTTY). FUSE clone takes and puts
 *   its own source file reference within the call. No operation
 *   consumes the caller's file reference.
 *
 * The other uses are rw_prims.h's vfs_read_user, vfs_write_user and
 * vfs_getdents_user (emitted), which touch no count; the put is
 * files/vfs.h's file_put (emitted, files/vnode.c), each shape's one
 * drop. */
#pragma once
#include <stdbool.h>
#include <stdint.h>

struct file;

struct file *fd_file(uint64_t fd);
bool file_is_path(struct file *f);
bool file_readable(struct file *f);
bool file_writable(struct file *f);
bool file_has_readdir(struct file *f);
void file_prepare_lock(struct file *f, uint64_t p, uint64_t n, bool wr);
uint64_t file_transfer(struct file *f, uint64_t p, uint64_t n, unsigned op);
void file_pos_lock(struct file *f);
void file_pos_unlock(struct file *f);
bool file_has_lseek(struct file *f);
uint64_t file_lseek(struct file *f, uint64_t off, uint64_t whence);
uint64_t file_stat(struct file *f);
uint64_t file_statfs(struct file *f);
uint64_t file_ioctl(struct file *f, uint64_t req, uint64_t arg);
