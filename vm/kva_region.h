/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The kernel virtual area's region allocator: runs of base pages in
 * [KVA_BASE, KVA_BASE + KVA_SIZE), handed out and taken back by
 * address. Implemented by kva_region.c, generated from
 * kva_region.lean, which proves that no two outstanding runs overlap
 * and that the free extents stay merged; vm/INVARIANTS.md, "Region
 * allocator". A run's
 * holder is the owner of its pages: it alone maps them (kva_map) and
 * it unmaps every one (kva_unmap_run) before it frees the run. The
 * allocator keeps addresses only; it never touches a page or a table.
 * Under a core lock, so callable from any thread or idle context,
 * never from a stub. */
#pragma once
#include <stdint.h>

/* The free extents are a sorted list of records from a static pool of
 * KVA_EXTENTS; a free that would need one more than the pool has
 * panics (the bound on fragmentation the MVP accepts). */
#define KVA_EXTENTS 256

/* Boot CPU, once, after mmu_init_boot: the whole area is one free
 * extent (kva_region_table.c: the records donated, the area freed). */
void kva_region_init(void);

/* The lowest address of a run of npages pages no other outstanding run
 * overlaps, first fit by address; 0 when no free extent is large
 * enough. npages is nonzero. */
uintptr_t kva_alloc(uint64_t npages);

/* Return the run [va, va + npages pages) obtained from kva_alloc, every
 * page of it unmapped again. A run that overlaps a free extent, or is
 * not a page-aligned run of the area, is a bug and panics; the proof
 * is of callers that return exactly what they were handed. */
void kva_free(uintptr_t va, uint64_t npages);

/* Pages free, for the boot harness. */
extern uint64_t kva_region_free_pages;
