/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The frame allocator's one primitive: the bad-free path. In the model
 * it is a no-op on a path the test never takes; in the C it stops. */
#pragma once
#include "lib/panic.h"

static inline void frame_bad_free(void)
{
    panic("frame_free: frame is not owned");
}
