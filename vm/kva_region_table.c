/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Storage for the region allocator, and its start. Trusted; the
 * protocol over the lists is kva_region.c, generated from
 * kva_region.lean. */
#include "vm/kva_region.h"
#include "vm/kva_region_prims.h"

struct corelock kva_region_lock = CORELOCK_INIT;
static struct extent kva_extent_pool[KVA_EXTENTS];
struct extent *kva_region_head = EXTENT_NONE;
struct extent *kva_region_pool = EXTENT_NONE;
uint64_t kva_region_free_pages;

/* The model's boot CPU, in its order: each record donated once, then
 * the whole area freed as the first run. Both lists and the count
 * are zero before, as the model's memory is. */
void kva_region_init(void)
{
    for (uint64_t i = 0; i < KVA_EXTENTS; i++)
        kva_region_donate(&kva_extent_pool[i]);
    kva_free(KVA_BASE, KVA_PAGES);
}

/* The pool's high-water mark: the most records out of the pool at
 * once so far. A record is out of the pool while it is a free extent;
 * kva_free sets the base of each record it takes, to an address of
 * the area (never 0), and nothing clears it, and the static pool is
 * zero before, so the records with a base are those ever taken. The
 * pool is a stack (donate, take and give back are at its head), so
 * the records never taken lie below every other, in the donated
 * order, and one of them is taken only when every record above it is
 * out: the records ever taken were all out at once, at the last
 * such take. Under the lock, for the boot's line; reads only. */
uint64_t kva_region_pool_high(void)
{
    uint64_t n = 0;
    corelock_acquire(&kva_region_lock);
    for (uint64_t i = 0; i < KVA_EXTENTS; i++)
        if (kva_extent_pool[i].base != 0)
            n++;
    corelock_release(&kva_region_lock);
    return n;
}
