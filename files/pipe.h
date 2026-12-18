/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Pipes (files/pipe.c): a new pipe as two open files, the read end
 * and the write end, each with one reference, the caller's; flags
 * may carry O_NONBLOCK, which both ends take. The caller installs
 * them (files/calls.c, sys_pipe2). */
#pragma once
#include <stdint.h>

struct file;

/* Zero for other files. Both ends share the same nonzero serial. */
uint64_t pipe_serial(const struct file *f);
uint64_t pipe_create(uint64_t flags, struct file **rd, struct file **wr);
