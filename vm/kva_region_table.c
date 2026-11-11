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
