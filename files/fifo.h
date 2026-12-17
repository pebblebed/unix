/* Copyright 2026 Pebblebed Management Company, LLC. */
#pragma once
#include <stdint.h>

struct file;
extern const struct file_ops fifo_ops;

/* Shared by anonymous pipes and FIFO opens. f->priv is the ring. */
struct pipe *pipe_alloc(void);
uint64_t pipe_ioctl_op(struct file *, uint64_t, uint64_t, void *);
uint64_t pipe_read_op(struct file *, void *, uint64_t);
uint64_t pipe_write_op(struct file *, const void *, uint64_t);
uint64_t pipe_write_fault_op(struct file *, uint64_t);
uint64_t pipe_peek_op(struct file *, void *, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
void pipe_commit_op(struct file *, uint64_t);
void pipe_call_begin(struct file *);
void pipe_call_end(struct file *);
