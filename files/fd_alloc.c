/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The descriptor table's storage: made zeroed with its lock free and
 * one share, and freed. Trusted; the operations on a table are fd.c,
 * generated from files/fd.lean, whose model takes this allocator as
 * handing out a table no one names, every slot, flag and reserved mark
 * zero and the lock free, and fdtable_free as returning one whose
 * slots are empty and whose last share is gone (fdtable_put's
 * teardown).
 *
 * A table is one object of FDT_PAGES pages, larger than the slab's
 * largest (KMALLOC_MAX) and than a frame, so its storage is a slot of
 * the tables' slot arena (vm/slot_arena.h): FDT_SLOTS slots of
 * FDT_PAGES pages over one stretch of the kernel virtual area that
 * fdtable_init takes from the region allocator (vm/kva_region.h) at
 * boot and never gives back. Each page of a slot is mapped from a
 * frame of its own (vm/kva.h; owner FRAME_OWNER_FDT), as a kernel
 * stack's is (vm/kstack.c) with no guard page and no cache: fd.c's
 * indices are proved below FD_MAX. Both functions take the arena's
 * core lock alone, then the area's and the frame allocator's adaptive
 * locks one after another, and are called by a thread holding no lock
 * (clone, exit, init, the boot thread; fd.c's fdtable_copy before it
 * takes the source's lock, its fdtable_put after the teardown).
 * fdtable_free's first act is kva_unmap_run, which takes kva_lock
 * before any page leaves the table: a locked instruction, so the
 * closer's stores to the slots are in memory before the frames can be
 * handed to anyone (files/fd_tso.lean relies on that drain); the slot
 * goes back last. */
#include <stddef.h>
#include <stdint.h>
#include "files/fd.h"
#include "vm/kva.h"
#include "arch/x86_64/hal/mmu.h"
#include "concurrency/adaptive.h"
#include "vm/kva_region.h"
#include "vm/slot_arena.h"
#include "threads/thread.h"
#include "arch/x86_64/hal/page.h"
#include "memory_management/page_alloc/frame.h"
#include "lib/string.h"
#include "lib/panic.h"

#define FDT_PAGES ((sizeof(struct fdtable) + PAGE_SIZE - 1) / PAGE_SIZE)

_Static_assert(FDT_PAGES <= KVA_RUN_MAX, "a table is unmapped as one batch");

/* The arena: FDT_SLOTS slots (fd.h), next[] and in[] count + 1 words
 * each. */
static struct slot_arena fdt_arena;
static uint64_t fdt_arena_next[FDT_SLOTS + 1], fdt_arena_in[FDT_SLOTS + 1];
uint64_t fdtable_slots_out, fdtable_slots_high;    /* slots out now, and at most so far */

/* The count of slots out, for the boot's line. */
static void slots_count(int64_t d)
{
    uint64_t now = __atomic_add_fetch(&fdtable_slots_out, (uint64_t)d, __ATOMIC_RELAXED);
    uint64_t high = __atomic_load_n(&fdtable_slots_high, __ATOMIC_RELAXED);
    while (now > high &&
           !__atomic_compare_exchange_n(&fdtable_slots_high, &high, now, false, __ATOMIC_RELAXED,
                                        __ATOMIC_RELAXED))
        ;
}

void fdtable_init(void)
{
    uintptr_t stretch = kva_alloc(FDT_SLOTS * FDT_PAGES);
    if (stretch == 0)
        panic("fdtable: no stretch of the area for %lu tables", FDT_SLOTS);
    slot_arena_init(&fdt_arena, stretch, FDT_PAGES * PAGE_SIZE, FDT_SLOTS, fdt_arena_next,
                    fdt_arena_in);
    adaptive_acquire(&kva_lock);                     /* the stretch's page tables now, as the stacks' (PLAN.md, m3) */
    mmu_kva_tables(stretch, FDT_SLOTS * FDT_PAGES);
    adaptive_release(&kva_lock);
}

/* Unmap the pages [base, base + n pages) as one batch and return their
 * frames, zeroed (vm/INVARIANTS.md, "Unmap"). */
static void unmap_pages(uintptr_t base, uint64_t n)
{
    if (n == 0)
        return;
    struct frame *f = kva_unmap_run(base, n);           /* each in no TLB and no table on return */
    while (f != FRAME_NONE) {
        struct frame *next = f->vnext;
        memset(frame_virt(f), 0, PAGE_SIZE);
        frame_free(f);
        f = next;
    }
}

struct fdtable *fdtable_new(void)
{
    uint64_t slot = slot_arena_alloc(&fdt_arena);
    if (slot == SLOT_NONE)
        return NULL;
    slots_count(1);
    uintptr_t run = slot_arena_va(&fdt_arena, slot);
    for (uint64_t i = 0; i < FDT_PAGES; i++) {
        struct frame *f = frame_alloc(FRAME_OWNER_FDT);
        if (f == FRAME_NONE) {
            unmap_pages(run, i);
            slot_arena_free(&fdt_arena, slot);
            slots_count(-1);
            return NULL;
        }
        kva_map(run + i * PAGE_SIZE, f);
    }
    struct fdtable *t = (struct fdtable *)run;
    memset(t, 0, FDT_PAGES * PAGE_SIZE);
    t->lock = (struct adaptive)ADAPTIVE_INIT(ADAPTIVE_FD);
    t->refs = 1;
    return t;
}

/* The slot whose table is at va, which is a slot's address:
 * (va - base) / size + 1; anything else panics. */
static uint64_t table_slot(uintptr_t va)
{
    uintptr_t base = fdt_arena.base;
    uint64_t size = fdt_arena.size;
    if (va < base || (va - base) % size != 0 || (va - base) / size >= fdt_arena.count)
        panic("fdtable_free: %lx is not a table", va);
    return (va - base) / size + 1;
}

void fdtable_free(struct fdtable *t)
{
    uint64_t slot = table_slot((uintptr_t)t);
    unmap_pages((uintptr_t)t, FDT_PAGES);
    slot_arena_free(&fdt_arena, slot);
    slots_count(-1);
}
