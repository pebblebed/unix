/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Trusted primitives. A bad free stops before touching the page.
 * Poisoning affects only the page, never the frame table. */
#pragma once
#include "memory_management/poison.h"

static inline void frame_bad_free(void)
{
    panic("frame_free: frame is not owned");
}

static inline void frame_poison_free(struct frame *f)
{
    if (mem_poison_on)
        memset(frame_virt(f), MEM_POISON_FREE, FRAME_SIZE);
}

static inline void frame_poison_alloc(struct frame *f)
{
    if (mem_poison_on)
        mem_poison_alloc(frame_virt(f), FRAME_SIZE, 0);
}
