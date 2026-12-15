/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from memory_management/page_alloc/share.lean by `lake build share_gen`.
 * Do not edit. The Lean file holds the share count of a frame (the
 * references copy-on-write's mappings hold), the proofs that the
 * count is the references held, that no frame is freed while one is
 * held and that frame_sole's yes is true, and the printer that
 * produced this text. The two words are struct frame's (frame.h);
 * frame_free is frame.c's.
 */
#include <stdbool.h>
#include <stdint.h>
#include "memory_management/page_alloc/frame.h"

void frame_share(struct frame *f);
void frame_drop(struct frame *f);
bool frame_sole(struct frame *f);

void frame_share(struct frame *f)
{
    frame_count_inc(&f->shared);
}

void frame_drop(struct frame *f)
{
    uint64_t d;
    uint64_t s;
    d = frame_count_inc(&f->dropped);
    s = __atomic_load_n(&f->shared, __ATOMIC_ACQUIRE);
    if (s == d) {
        frame_count_inc(&f->shared);
        frame_free(f);
    }
}

bool frame_sole(struct frame *f)
{
    uint64_t d;
    uint64_t s;
    d = __atomic_load_n(&f->dropped, __ATOMIC_ACQUIRE);
    s = __atomic_load_n(&f->shared, __ATOMIC_ACQUIRE);
    return s == d;
}
