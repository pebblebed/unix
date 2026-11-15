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
#include "threads/thread.h"
#include "vm/kstack.h"

/* The runs that can be out at once, one being taken or given back
 * counted as out (vm/INVARIANTS.md, "Region allocator", has the
 * reading of each caller):
 *   stacks (vm/kstack.c)       THREADS_MAX + KSTACK_BOOT: the boot's,
 *                              and one for each thread unit made
 *                              after it, which only a creator that
 *                              holds one of the THREADS_MAX places
 *                              makes, and only on an empty cache;
 *   descriptor tables          THREADS_MAX + 1: a process's table
 *   (files/fd_alloc.c)         lives no longer than its last thread,
 *                              clone holds the new thread's place
 *                              before it makes one, and the bare
 *                              threads share one;
 *   KVA_RUNS_BOOT              the IOAPIC's page, for good, and the
 *                              boot exercise's (arch/x86_64/boot/
 *                              start.c: four at once, then one, in
 *                              the region selftest; one in each of
 *                              the batch and shootdown selftests;
 *                              init's table before its thread). */
#define KVA_RUNS_BOOT 8
#define KVA_RUNS_MAX (2 * THREADS_MAX + KSTACK_BOOT + 1 + KVA_RUNS_BOOT)

/* The free extents are a sorted list of records from a static pool of
 * KVA_EXTENTS: one for every run that can be out and one more. Free
 * extents are at most the runs out and one (each but the last is
 * followed at once by a run that is out), so a free never finds the
 * pool empty: kva_region_pool.lean, pool_never_empty, of at most
 * KVA_EXTENTS runs out. The panic on that path stays, as the model's
 * dead branch (kva_region_prims.h). The pool's size is also the bound
 * on the list a section walks: KVAREGION_MAX = 30 + 7 * KVA_EXTENTS
 * model steps under a core lock (concurrency/LOCKORDER). */
#define KVA_EXTENTS (KVA_RUNS_MAX + 1)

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

/* The most records out of the pool at once so far, for the boot's
 * line (kva_region_table.c; trusted, reads only). */
uint64_t kva_region_pool_high(void);
