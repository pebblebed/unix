/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from vm/slot_arena.lean by `lake build slot_arena_gen`.
 * Do not edit. The Lean files hold the slot arena's program
 * (slot_arena.lean), the proofs, for every instance, that a slot is
 * out in at most one hand, that the free list has no repeats and
 * holds exactly the slots of the arena not out, that the bad path is
 * dead for callers that free what they were handed, that two holders'
 * addresses are apart and that every lock section is at most
 * SLOTARENA_MAX steps whatever the count (slot_arena_inv, _step;
 * under x86-TSO, _tso), and the printer that produced this text. The
 * lock calls are concurrency/corelock.c inlined in the proofs; see
 * `call` in model/Lang.lean. The instance's setup and fill and the
 * bad path are trusted: slot_arena_table.c, slot_arena_prims.h.
 */
#include <stdint.h>
#include "vm/slot_arena.h"
#include "vm/slot_arena_prims.h"
#include "concurrency/corelock.h"

uint64_t slot_arena_alloc(struct slot_arena *a);
void slot_arena_free(struct slot_arena *a, uint64_t i);
uintptr_t slot_arena_va(struct slot_arena *a, uint64_t i);

uint64_t slot_arena_alloc(struct slot_arena *a)
{
    uint64_t i;
    uint64_t h;
    corelock_acquire(&a->lock);
    i = a->head;
    if (i != SLOT_NONE) {
        h = a->next[i];
        a->head = h;
        a->in[i] = 0;
    }
    corelock_release(&a->lock);
    return i;
}

void slot_arena_free(struct slot_arena *a, uint64_t i)
{
    uint64_t b;
    uint64_t h;
    corelock_acquire(&a->lock);
    if (i != SLOT_NONE && i < a->count + 1) {
        b = a->in[i];
        if (b == 0) {
            h = a->head;
            a->next[i] = h;
            a->head = i;
            a->in[i] = 1;
        } else {
            slot_arena_bad_free(a, i);
        }
    } else {
        slot_arena_bad_free(a, i);
    }
    corelock_release(&a->lock);
}

uintptr_t slot_arena_va(struct slot_arena *a, uint64_t i)
{
    uint64_t i0;
    uintptr_t va;
    i0 = i - 1;
    va = a->base + i0 * a->size;
    return va;
}
