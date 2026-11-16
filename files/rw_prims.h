/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The trusted primitives of the emitted files/rw.c (files/rw.lean
 * names each by the text of its call). The chunk calls move at most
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

uint64_t file_read_chunk(struct file *f, uint64_t k, uint64_t *err);
uint64_t file_write_chunk(struct file *f, uint64_t k, uint64_t *err);
uint64_t file_getdents_chunk(struct file *f, uint64_t k, uint64_t *err);
uint64_t vfs_copy_out_chunk(uint64_t p, uint64_t n);
/* After a copy out that left `left` (0 < left <= got) of a chunk's
 * `got` bytes uncopied: the count of the chunk the call keeps, at
 * most got - left (vfs.c panics on left out of range). A read's
 * keeps the copied prefix and moves a positioned file's position
 * back by `left`, or keeps none for a whole-or-nothing file
 * (FILE_RECORD, FILE_WHOLE); getdents64's keeps none. */
uint64_t file_read_keep(struct file *f, uint64_t got, uint64_t left);
uint64_t file_getdents_keep(struct file *f, uint64_t got, uint64_t left);
uint64_t vfs_copy_in_chunk(uint64_t p, uint64_t n);

/* The three emitted entry points (rw.c). Preconditions: f is a file
 * the caller holds a reference to, and [p, p + n) lies inside the
 * user half (the dispatcher's sites_checked). The result is the
 * count moved, or an error when nothing was. */
uint64_t vfs_read_user(struct file *f, uint64_t p, uint64_t n);
uint64_t vfs_getdents_user(struct file *f, uint64_t p, uint64_t n);
uint64_t vfs_write_user(struct file *f, uint64_t p, uint64_t n);
