/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The slot arena: a fixed stretch of the kernel virtual area cut into
 * count slots of size bytes each, slot i (1 to count) at
 * base + (i - 1) * size. The free slots are a list through the index
 * array next[], last freed first, and in[i] is 1 while slot i is on
 * it; all of it under the arena's core lock (class slotarena,
 * concurrency/LOCKORDER). Like the region allocator it hands out
 * addresses only: its caller maps and unmaps.
 *
 * slot_arena_alloc, slot_arena_free and slot_arena_va are emitted
 * from vm/slot_arena.lean (slot_arena.c); vm/INVARIANTS.md, "Slot
 * arena", has what is proved of them. slot_arena_init is trusted
 * (slot_arena_table.c; arch/x86_64/INVARIANTS.md). A slot is a number
 * and not a pointer because its address is arithmetic on it; a
 * caller keeps the slot to free it. */
#pragma once
#include <stdint.h>
#include <stdbool.h>
#include "concurrency/corelock.h"

#define SLOT_NONE ((uint64_t)0)

struct slot_arena {
    struct corelock lock;
    uint64_t head;      /* first free slot, or SLOT_NONE; lock */
    uintptr_t base;     /* the instance: set by slot_arena_init, */
    uint64_t size;      /* never written after it */
    uint64_t count;
    uint64_t *next;     /* count + 1 words, [0] unused; under lock */
    uint64_t *in;       /* likewise */
};

/* Make an arena of count slots of size bytes from base, with the
 * caller's arrays next and in of count + 1 words each, and give it
 * every slot: after it the list is 1, 2, ..., count. One CPU, before
 * any other uses the arena. base + count * size must not pass the
 * area's end; base and size are the caller's to choose (a page
 * multiple for a caller that maps them). */
void slot_arena_init(struct slot_arena *a, uintptr_t base, uint64_t size, uint64_t count,
                     uint64_t *next, uint64_t *in);

/* A free slot, taken off the list, or SLOT_NONE when none is free.
 * Never blocks: a core lock, a section of SLOTARENA_MAX steps. */
uint64_t slot_arena_alloc(struct slot_arena *a);

/* Slot i back on the list. i must be a slot of the arena that is out
 * (taken by slot_arena_alloc, or given by slot_arena_init's fill, and
 * not freed since); anything else panics (slot_arena_prims.h). */
void slot_arena_free(struct slot_arena *a, uint64_t i);

/* Slot i's address: base + (i - 1) * size. */
uintptr_t slot_arena_va(struct slot_arena *a, uint64_t i);

/* Whether l is the lock of an arena slot_arena_init has made: the
 * lock-order check's class slotarena (concurrency/lockorder.c). */
bool slot_arena_owns_lock(const struct corelock *l);
