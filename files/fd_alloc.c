/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The descriptor table's memory: a table made with its lock free, one
 * share and a storage of empty slots, a storage made alone for the
 * one growth, and each freed. Trusted; the operations on a table are
 * fd.c, generated from files/fdg.lean, whose model takes this
 * allocator as handing out a storage no one has, every slot, flag and
 * mark of it zero (fdslots_new; the model's `storeNew`), a table no
 * one names with that storage, its size and one share and the lock
 * free (fdtable_new and fdtable_new_big; `newBody`), and as taking
 * back a storage its one holder gives (fdslots_free) and a table
 * whose slots are empty and whose last share is gone, its storage
 * with it (fdtable_free; fdtable_put's teardown).
 *
 * A table is a struct fdtable from the slab. A storage of FD_SMALL
 * slots is from the slab too (FDS_SMALL_BYTES, a class of its own
 * size or the next above; under KMALLOC_MAX). A storage of FD_MAX
 * slots is FDS_PAGES pages, larger than the slab's largest and than
 * a frame, so it is a slot of the storages' slot arena
 * (vm/slot_arena.h): fdtable_slots slots of FDS_PAGES pages over one
 * stretch of the kernel virtual area that fdtable_init takes from
 * the region allocator (vm/kva_region.h) at boot and never gives
 * back, each page of a slot mapped from a frame of its own when the
 * storage is made (vm/kva.h; owner FRAME_OWNER_FDT) and unmapped
 * when it is freed, with no guard page and no cache: fd.c's indices
 * are proved below the table's size.
 *
 * Locks. fdtable_new, fdtable_new_big and fdslots_new take the
 * slab's adaptive lock, or the arena's core lock alone and then the
 * area's and the frame allocator's adaptive locks one after another;
 * the frees the same. Their callers hold no lock (clone, exit, init,
 * the boot thread; fd.c's fdtable_put after the teardown) or one
 * table's lock, class fd (fd.c's fdtable_copy, which makes the copy
 * inside the source's section so that it has the source's size; its
 * fd_grow, which makes the new storage and frees the old inside the
 * growing table's): the files layer over vm's and
 * memory_management's, in concurrency/LOCKORDER's order.
 *
 * What files/fdg_foot.lean relies on (x86-TSO): each of these
 * functions executes a locked instruction before it hands out or
 * takes back anything, so the caller's pending stores are in memory
 * first. fdslots_new's and fdslots_free's first act is the count's
 * atomic add; fdtable_free's is fdslots_free; the two makers' is
 * fdslots_new. So a closer's stores to the slots are in memory before
 * the storage's pages or object can be handed to anyone, and a
 * growth's copy is in memory before the old storage is.
 */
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
#include "memory_management/slab_alloc/slab.h"
#include "lib/panic.h"

#define FDS_SMALL_BYTES (FD_SMALL * sizeof(struct fdslot))
#define FDS_PAGES ((FD_MAX * sizeof(struct fdslot) + PAGE_SIZE - 1) / PAGE_SIZE)

_Static_assert(FDS_SMALL_BYTES <= KMALLOC_MAX, "a small storage is a slab object");
_Static_assert(FDS_PAGES <= KVA_RUN_MAX, "a full storage is unmapped as one batch");
_Static_assert(FD_SMALL < FD_MAX, "a table grows");

/* The arena of the full storages: fdtable_slots slots (fd.h), next[]
 * and in[] count + 1 words each, static and so sized for the most
 * the count can be. */
static struct slot_arena fdt_arena;
static uint64_t fdt_arena_next[FDT_SLOTS_MAX + 1], fdt_arena_in[FDT_SLOTS_MAX + 1];
uint64_t fdtable_slots;                            /* the arena's count; fdtable_init's one store */
uint64_t fdtable_slots_out, fdtable_slots_high;    /* slots out now, and at most so far */
static uint64_t fds_small_out;                     /* small storages out now */

/* The count of the arena's slots out, for the boot's line: a locked
 * instruction (see the header). */
static void slots_count(int64_t d)
{
    uint64_t now = __atomic_add_fetch(&fdtable_slots_out, (uint64_t)d, __ATOMIC_SEQ_CST);
    uint64_t high = __atomic_load_n(&fdtable_slots_high, __ATOMIC_RELAXED);
    while (now > high &&
           !__atomic_compare_exchange_n(&fdtable_slots_high, &high, now, false, __ATOMIC_RELAXED,
                                        __ATOMIC_RELAXED))
        ;
}

void fdtable_init(void)
{
    if (thread_cap == 0 || thread_cap > THREADS_MAX)
        panic("fdtable: the cap on threads is %lu, not yet fixed or past %lu", thread_cap, THREADS_MAX);
    fdtable_slots = thread_cap + 1;                  /* at most FDT_SLOTS_MAX: the arrays hold it */
    uintptr_t stretch = kva_alloc(fdtable_slots * FDS_PAGES);
    if (stretch == 0)
        panic("fdtable: no stretch of the area for %lu full storages", fdtable_slots);
    slot_arena_init(&fdt_arena, stretch, FDS_PAGES * PAGE_SIZE, fdtable_slots, fdt_arena_next,
                    fdt_arena_in);
    adaptive_acquire(&kva_lock);                     /* the stretch's page tables now, as the stacks' (PLAN.md, m3) */
    mmu_kva_tables(stretch, fdtable_slots * FDS_PAGES);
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

/* The slot whose storage is at va, which is a slot's address:
 * (va - base) / size + 1; anything else panics. */
static uint64_t storage_slot(uintptr_t va)
{
    uintptr_t base = fdt_arena.base;
    uint64_t size = fdt_arena.size;
    if (va < base || (va - base) % size != 0 || (va - base) / size >= fdt_arena.count)
        panic("fdslots_free: %lx is not a full storage", va);
    return (va - base) / size + 1;
}

struct fdslot *fdslots_new(uint64_t n)
{
    if (n == FD_SMALL) {
        (void)__atomic_add_fetch(&fds_small_out, 1, __ATOMIC_SEQ_CST);
        struct fdslot *s = kmalloc(FDS_SMALL_BYTES);
        if (s == NULL) {
            (void)__atomic_sub_fetch(&fds_small_out, 1, __ATOMIC_SEQ_CST);
            return NULL;
        }
        memset(s, 0, FDS_SMALL_BYTES);
        return s;
    }
    if (n != FD_MAX)
        panic("fdslots_new: %lu slots", n);
    slots_count(1);
    uint64_t slot = slot_arena_alloc(&fdt_arena);
    if (slot == SLOT_NONE) {
        slots_count(-1);
        return NULL;
    }
    uintptr_t run = slot_arena_va(&fdt_arena, slot);
    for (uint64_t i = 0; i < FDS_PAGES; i++) {
        struct frame *f = frame_alloc(FRAME_OWNER_FDT);
        if (f == FRAME_NONE) {
            unmap_pages(run, i);
            slot_arena_free(&fdt_arena, slot);
            slots_count(-1);
            return NULL;
        }
        kva_map(run + i * PAGE_SIZE, f);
    }
    memset((void *)run, 0, FDS_PAGES * PAGE_SIZE);
    return (struct fdslot *)run;
}

void fdslots_free(struct fdslot *s, uint64_t n)
{
    if (n == FD_SMALL) {
        (void)__atomic_sub_fetch(&fds_small_out, 1, __ATOMIC_SEQ_CST);
        kfree(s);
        return;
    }
    if (n != FD_MAX)
        panic("fdslots_free: %lu slots", n);
    slots_count(-1);
    uint64_t slot = storage_slot((uintptr_t)s);
    unmap_pages((uintptr_t)s, FDS_PAGES);
    slot_arena_free(&fdt_arena, slot);
}

/* A table over a storage of n slots. */
static struct fdtable *table_new(uint64_t n)
{
    struct fdslot *s = fdslots_new(n);
    if (s == NULL)
        return NULL;
    struct fdtable *t = kmalloc(sizeof *t);
    if (t == NULL) {
        fdslots_free(s, n);
        return NULL;
    }
    memset(t, 0, sizeof *t);
    t->lock = (struct adaptive)ADAPTIVE_INIT(ADAPTIVE_FD);
    t->size = n;
    t->slots = s;
    t->refs = 1;
    return t;
}

struct fdtable *fdtable_new(void)
{
    return table_new(FD_SMALL);
}

struct fdtable *fdtable_new_big(void)
{
    return table_new(FD_MAX);
}

void fdtable_free(struct fdtable *t)
{
    fdslots_free(t->slots, t->size);
    kfree(t);
}
