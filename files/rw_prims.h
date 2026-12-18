/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The trusted primitives of the emitted files/rw.c (files/rw.lean
 * names each by the text of its call). The chunk calls and the peek move at most
 * k bytes between the file and the calling thread's chunk buffer
 * (threads/thread.h, exec_buf::chunk) and report the count in their
 * result and an error in *err (0, or ERR(e)); vfs.c checks each
 * count against k and panics on a violation, which is what lets
 * rw.lean draw `got` below k + 1. The copies move between the chunk
 * buffer and user memory through the HAL's user-access sites
 * (arch/x86_64/hal/user.c) and return the bytes not copied; they are
 * not trusted text but emitted (syscall/ucopy.c, from
 * syscall/ucopy.lean). Their precondition, that the range lies
 * inside the user half, is the dispatcher's check
 * (syscall/dispatch.lean) composed with rw.lean's copy_within. */
#pragma once
#include <stdint.h>

struct file;
struct frame;

/* A read's peek (PLAN.md, p3): the next chunk of the current piece,
 * `off` bytes into it, at most k bytes, with `want` still wanted;
 * *end when the bytes end the piece, *fin when the call stops after
 * them; it may wait only when `first`. The commit takes the piece just
 * copied out, `n` bytes. getdents64's chunk answers *end and *fin too,
 * each chunk a piece. */
uint64_t file_read_peek(struct file *f, uint64_t off, uint64_t k, uint64_t want, uint64_t first,
                        uint64_t *end, uint64_t *fin, uint64_t *err);
void file_read_commit(struct file *f, uint64_t n);
uint64_t file_write_chunk(struct file *f, uint64_t k, uint64_t *err);
uint64_t file_getdents_chunk(struct file *f, uint64_t k, uint64_t *end, uint64_t *fin,
                             uint64_t *err);
uint64_t vfs_copy_out_chunk(uint64_t p, uint64_t n);
/* After a copy out that left `left` (0 < left <= got) of a chunk's
 * `got` bytes uncopied, `pend` bytes of the open piece having been
 * copied before it: the count of the piece the call keeps, at most
 * pend + got - left (vfs.c panics on left out of range). A read's
 * keeps the copied prefix of a piece of one chunk and moves a
 * positioned file's position back by `left`, or keeps none for a
 * whole-or-nothing file (FILE_RECORD, FILE_WHOLE) and none of a file
 * with its own peek (a pipe: the piece stays in it, whole);
 * getdents64's keeps none. */
uint64_t file_read_keep(struct file *f, uint64_t pend, uint64_t got, uint64_t left);
uint64_t file_getdents_keep(struct file *f, uint64_t pend, uint64_t got, uint64_t left);
/* A call's bracket (files/rw.lean): a pipe's call mutex taken for the
 * whole read or write, as the reference kernel's pipe mutex, and given
 * back; a large datagram gathered until file_write_end. A copy in that faulted, `n` bytes
 * of the call not yet written: the file's answer (a pipe's
 * pipe_write_fault, files/pipe2.lean `writeFault`), a batched file
 * keeping the copied prefix, else EFAULT. */
void file_read_begin(struct file *f);
void file_read_end(struct file *f);
void file_write_begin(struct file *f, uint64_t n);
uint64_t file_write_end(struct file *f, uint64_t n, uint64_t ret);
uint64_t file_retry(uint64_t used, uint64_t progress, uint64_t miss);
uint64_t file_write_fault(struct file *f, uint64_t n, uint64_t done, struct frame *fr, uint64_t copied);
uint64_t vfs_copy_in_chunk(uint64_t p, uint64_t n);

/* The three emitted entry points (rw.c). Preconditions: f is a file
 * the caller holds a reference to, and [p, p + n) lies inside the
 * user half (the dispatcher's sites_checked). The result is the
 * count moved, or an error when nothing was. */
uint64_t vfs_read_user(struct file *f, uint64_t p, uint64_t n);
uint64_t vfs_getdents_user(struct file *f, uint64_t p, uint64_t n);
uint64_t vfs_write_user(struct file *f, uint64_t p, uint64_t n);

uint64_t file_growth(uint64_t, uint64_t, uint64_t, uint64_t);
