/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The slot arena's bad path, for the generated slot_arena.c.
 * arch/x86_64/INVARIANTS.md ("vm/slot_arena_prims.h"). */
#pragma once
#include <stdint.h>
#include "vm/slot_arena.h"
#include "lib/panic.h"

/* A free of a number that is not a slot of the arena (0, or above the
 * count), or of a slot that is on the list, not out: a double free,
 * or a free of a slot never handed out. Dead for callers that free
 * exactly what they were handed (vm/slot_arena_step.lean, bad_dead);
 * in the model a no-op, in the C a panic with the arena's lock held,
 * which does not return, so the list is never touched on this path. */
static inline void slot_arena_bad_free(struct slot_arena *a, uint64_t i)
{
    panic("slot arena %p: free of %lu, which is not a slot of the arena that is out (count %lu)",
          (void *)a, i, a->count);
}
