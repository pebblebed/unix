/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The memory devices' operations over a kernel buffer, emitted from
 * files/mem.lean (mem.c): /dev/zero's read fills the buffer with
 * zeros and returns n (zero_in_bounds: it writes inside the buffer),
 * /dev/null's read returns 0, and both devices' write accepts n.
 * files/memdev.c wraps them as the file_ops of major 1. */
#pragma once
#include <stdint.h>

uint64_t mem_zero_read(uint8_t *buf, uint64_t n);
uint64_t mem_null_read(uint8_t *buf, uint64_t n);
uint64_t mem_write(const uint8_t *buf, uint64_t n);

/* The minor numbers of major 1 (Linux's). */
#define MEM_MAJOR      1
#define MEM_MINOR_NULL 3
#define MEM_MINOR_ZERO 5

/* This kernel's own request on /dev/null, in the private range its
 * other devices' requests use (files/netdev.h; Linux gives /dev/null
 * none, ENOTTY): the frames, MEM_FRAMES_WORDS words of 8 bytes at
 * arg. Word 0 is frame_nfree; word t, for an owner tag t from 1 to
 * 15, the frames whose owner word reads t (frame.h), counted by one
 * pass over the frame table that takes no lock, so exact only while
 * nothing allocates or frees; 16 the stacks in the stack cache, 17
 * the units in the thread cache, 18 the live threads. Read-only.
 * PLAN.md, m2. */
#define MEM_GETFRAMES    0x89f8
#define MEM_FRAMES_WORDS 19
uint64_t mem_ioctl_len(uint64_t req);
