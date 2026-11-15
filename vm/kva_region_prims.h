/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The region allocator's trusted parts, for the generated
 * kva_region.c: the extent record, the storage's names
 * (kva_region_table.c) and the bad paths.
 * arch/x86_64/INVARIANTS.md ("vm/kva_region_prims.h"). The model
 * (kva_region.lean) names a record by a number, 1 to KVA_EXTENTS, and
 * no record by 0; the C names it by its address and no record by
 * EXTENT_NONE. The constants the proofs read by value are asserted
 * here against the headers that define them. */
#pragma once
#include <stdint.h>
#include "vm/kva_region.h"
#include "arch/x86_64/boot/layout.h"
#include "arch/x86_64/hal/page.h"
#include "concurrency/corelock.h"
#include "lib/panic.h"

/* A free extent of the area, or an unused record on the pool. Every
 * word is under kva_region_lock. */
struct extent {
    struct extent *next;           /* the next free extent by address,
                                    * or the next unused record */
    uintptr_t base;
    uint64_t npages;
};

#define EXTENT_NONE ((struct extent *)0)

/* The area in pages. */
#define KVA_PAGES (KVA_SIZE >> PAGE_SHIFT)

_Static_assert(PAGE_SIZE == 4096, "kva_region.lean reads PAGE_SIZE as 4096");
_Static_assert(KVA_BASE == 0xffff808000000000, "kva_region.lean reads KVA_BASE by value");
_Static_assert(KVA_SIZE == 0x8000000000, "kva_region.lean reads KVA_SIZE by value");
_Static_assert(KVA_PAGES == 0x8000000, "kva_region.lean reads KVA_PAGES by value");
/* The model's pool is a numeral, the C's an expression in the caps
 * (kva_region.h); a test build with another THREADS_MAX has another
 * pool, of which the theorems are the same text. */
_Static_assert(THREADS_MAX != 1024 || KVA_EXTENTS == 2098,
               "kva_region.lean's pool is 2098 records at THREADS_MAX = 1024");
_Static_assert(KVA_BASE % PAGE_SIZE == 0, "the area starts on a page");

/* The lock (class kvaregion, concurrency/LOCKORDER), the free extents
 * lowest first, and the unused records; kva_region_table.c. */
extern struct corelock kva_region_lock;
extern struct extent *kva_region_head;
extern struct extent *kva_region_pool;

/* Give the pool a record that is on neither list. Boot only:
 * kva_region_init donates each record of the static pool once. */
void kva_region_donate(struct extent *e);

/* The bad paths, all dead. Four are dead in the model, whose clients
 * ask for at least a page and free exactly the runs they were handed
 * (kva_region_step.lean, bad_dead). The fifth, a free that needs a
 * record when the pool has none, is dead in the model's runs with at
 * most KVA_EXTENTS runs out at once and every record donated before
 * the area is freed (kva_region_pool.lean, pool_never_empty); that
 * the kernel's runs are so many at most is the callers' count
 * (kva_region.h, KVA_RUNS_MAX), trusted. In the C none of them
 * returns. */
__attribute__((noreturn)) static inline void kva_alloc_bad(void)
{
    panic("kva_alloc: zero pages");
}

__attribute__((noreturn)) static inline void kva_free_bad_run(uintptr_t va, uint64_t npages)
{
    panic("kva_free: %lx + %lu pages is not a run of the area", va, npages);
}

__attribute__((noreturn)) static inline void kva_free_bad_below(uintptr_t va, uint64_t npages)
{
    panic("kva_free: %lx + %lu pages overlaps the free extent below", va, npages);
}

__attribute__((noreturn)) static inline void kva_free_bad_above(uintptr_t va, uint64_t npages)
{
    panic("kva_free: %lx + %lu pages overlaps the free extent above", va, npages);
}

__attribute__((noreturn)) static inline void kva_region_bad_pool(void)
{
    panic("kva_region: out of extent records (KVA_EXTENTS)");
}
