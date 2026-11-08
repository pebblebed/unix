/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/mem.lean by `lake build mem_gen`. Do not edit.
 * The Lean file holds /dev/zero's and /dev/null's read and write over
 * a kernel buffer, the proof that /dev/zero's store stays inside the
 * buffer (zero_in_bounds), and the printer that produced this text.
 * files/memdev.c registers them as the file operations of major 1.
 */
#include <stdint.h>
#include "files/mem.h"

#define unused_buf() (void)buf
#define unused_n() (void)n

uint64_t mem_zero_read(uint8_t *buf, uint64_t n);
uint64_t mem_null_read(uint8_t *buf, uint64_t n);
uint64_t mem_write(const uint8_t *buf, uint64_t n);

uint64_t mem_zero_read(uint8_t *buf, uint64_t n)
{
    uint64_t i;
    uint64_t ret;
    i = 0;
    while (i < n) {
        buf[i] = 0;
        i = i + 1;
    }
    ret = n;
    return ret;
}

uint64_t mem_null_read(uint8_t *buf, uint64_t n)
{
    uint64_t ret;
    unused_buf();
    unused_n();
    ret = 0;
    return ret;
}

uint64_t mem_write(const uint8_t *buf, uint64_t n)
{
    uint64_t ret;
    unused_buf();
    ret = n;
    return ret;
}
