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
