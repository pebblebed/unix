/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Proved-boundary page-table move/rebind primitives for mremap(2),
 * emitted from vm/mremap.lean (vm/mremap.c).
 *
 * space_move_run moves a run of n <= SPACE_RUN_MAX leaf entries from
 * [old_va, old_va + n*PAGE_SIZE) to [new_va, new_va + n*PAGE_SIZE)
 * within S under S->lock:
 *   1. Reads and clears each source entry into S->move_saved[0..n).
 *   2. If any cleared entry was present (PTE_P), fences and shoots down
 *      [old_va, old_va + n*PAGE_SIZE) across S->cpus before publishing
 *      any destination entry.
 *   3. Publishes each nonzero saved word verbatim into its empty
 *      destination entry (preserving frame identity, refcount, COW,
 *      PROT_NONE/PTE_KEPT, PTE_LAZY, and W^X).
 *
 * space_move_pages moves all mapped/untouched entries in
 * [old_va, old_va + npages*PAGE_SIZE) to [new_va, new_va + npages*PAGE_SIZE),
 * reserving destination page tables on demand per mapped batch. If a
 * destination reservation fails mid-move (OOM), every already-moved
 * batch is moved back to old_va with shootdown of new_va and empty
 * destination tables are trimmed, returning 0 with zero leaked frames
 * or stale TLB entries. Caller holds S's mm->lock; source and
 * destination ranges must be page-aligned, below USER_TOP, disjoint,
 * and destination initially empty. Thread context. */
#pragma once
#include <stdint.h>
#include "vm/space.h"

void space_move_run(struct space *S, uintptr_t old_va, uintptr_t new_va, uint64_t n);
uint64_t space_move_pages(struct space *S, uintptr_t old_va, uintptr_t new_va, uint64_t npages);
