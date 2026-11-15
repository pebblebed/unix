/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The slot arena's trusted half: an instance's setup and fill, and the
 * list of instances the lock-order check reads. Axioms in
 * arch/x86_64/INVARIANTS.md ("vm/slot_arena_table.c"). */
#include <stdint.h>
#include <stdbool.h>
#include "vm/slot_arena.h"
#include "arch/x86_64/boot/layout.h"
#include "lib/panic.h"

/* The arenas made: the kernel stacks' (vm/kstack.c), the descriptor
 * tables' (files/fd_alloc.c) and the boot selftest's; one to spare. */
#define SLOT_ARENA_INSTANCES 4

static struct slot_arena *slot_arena_list[SLOT_ARENA_INSTANCES];
static uint64_t slot_arena_made;   /* entries published, by release */

void slot_arena_init(struct slot_arena *a, uintptr_t base, uint64_t size, uint64_t count,
                     uint64_t *next, uint64_t *in)
{
    if (size == 0 || base < KVA_BASE || base > KVA_BASE + KVA_SIZE ||
        count > (KVA_BASE + KVA_SIZE - base) / size)
        panic("slot arena %p: %lu slots of %lu bytes from %lx leave the area", (void *)a, count,
              size, base);
    a->lock = (struct corelock)CORELOCK_INIT;
    a->head = SLOT_NONE;
    a->base = base;
    a->size = size;
    a->count = count;
    a->next = next;
    a->in = in;
    for (uint64_t i = 0; i <= count; i++) {
        next[i] = SLOT_NONE;
        in[i] = 0;
    }
    uint64_t k = __atomic_load_n(&slot_arena_made, __ATOMIC_RELAXED);
    if (k == SLOT_ARENA_INSTANCES)
        panic("slot arena %p: more than %d arenas", (void *)a, SLOT_ARENA_INSTANCES);
    slot_arena_list[k] = a;
    __atomic_store_n(&slot_arena_made, k + 1, __ATOMIC_RELEASE);
    /* The fill: every slot freed once, the highest first, so the list
     * hands out the lowest address first. */
    for (uint64_t i = count; i >= 1; i--)
        slot_arena_free(a, i);
}

bool slot_arena_owns_lock(const struct corelock *l)
{
    uint64_t made = __atomic_load_n(&slot_arena_made, __ATOMIC_ACQUIRE);
    for (uint64_t k = 0; k < made; k++)
        if (l == &slot_arena_list[k]->lock)
            return true;
    return false;
}
