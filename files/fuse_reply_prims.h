/* Copyright 2026 Pebblebed Management Company, LLC. */
/* What files/fuse_reply.c, emitted from files/fuse_reply.lean, reads
 * a reply through: the model's words `r8`, `r32` and `r64` at an
 * address. Trusted: that each reads exactly the 1, 4 or 8 bytes at a
 * (files/fuse_reply_run.lean's trace records that address and that
 * width, and proves both inside the reply), little-endian, with no
 * alignment assumed (a daemon's record may start anywhere). */
#pragma once
#include <stdint.h>

static inline uint64_t fuse_rd8(const uint8_t *a)
{
    return a[0];
}

static inline uint64_t fuse_rd32(const uint8_t *a)
{
    uint32_t v;
    __builtin_memcpy(&v, a, 4);
    return v;
}

static inline uint64_t fuse_rd64(const uint8_t *a)
{
    uint64_t v;
    __builtin_memcpy(&v, a, 8);
    return v;
}
