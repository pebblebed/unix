/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The trusted primitives of the emitted vm/mremap.c (vm/mremap.lean
 * names each by the text of its call); arch/x86_64/INVARIANTS.md,
 * "vm/mremap_prims.h". */
#pragma once
#include <stddef.h>
#include <stdint.h>
#include "arch/x86_64/hal/mmu.h"
#include "concurrency/xcall.h"
#include "vm/space.h"
#include "vm/mremap.h"
#include "lib/panic.h"

/* Leaf entry at old_va + (i << PAGE_SHIFT) without allocating tables;
 * NULL if no leaf table exists for that page. Under S->lock. */
static inline pte_t *space_pte_at(struct space *S, uintptr_t old_va, uint64_t i)
{
    return mmu_upte_look(S, old_va + (i << PAGE_SHIFT));
}

/* Leaf entry at new_va + (i << PAGE_SHIFT), whose tables the caller
 * already reserved (space_reserve). Under S->lock. */
static inline pte_t *space_pte_dst(struct space *S, uintptr_t new_va, uint64_t i)
{
    return mmu_upte(S, new_va + (i << PAGE_SHIFT));
}

/* Whether a saved leaf entry is hardware-present and may reside in a
 * CPU's TLB. Not-present entries (0, PTE_KEPT, PTE_LAZY) are never
 * cached by the walker. */
static inline uint64_t space_pte_present(pte_t x)
{
    return (x & PTE_P) != 0 ? 1 : 0;
}

/* Shoot down [old_va, old_va + n*PAGE_SIZE) on every CPU in S->cpus.
 * Called after tlb_unmap_fence() and before any destination store. */
static inline void space_move_flush(struct space *S, uintptr_t old_va, uint64_t n)
{
    xcall2(XCALL_TLB_FLUSH, old_va, n, __atomic_load_n(&S->cpus, __ATOMIC_ACQUIRE));
}

static inline void space_bad_move_run(void)
{
    panic("space_move_run: batch longer than SPACE_RUN_MAX");
}

static inline void space_bad_move_dst(void)
{
    panic("space_move_run: destination page is mapped already");
}

/* Next page index in [cur, lim) that holds a mapped or untouched entry
 * at base_va, or lim if none. */
static inline uint64_t space_move_seek(struct space *S, uintptr_t base_va, uint64_t cur, uint64_t lim)
{
    uintptr_t p = space_next_mapped(S, base_va + (cur << PAGE_SHIFT), base_va + (lim << PAGE_SHIFT));
    return (p - base_va) >> PAGE_SHIFT;
}

/* Reserve destination page tables for [new_va + (off << PAGE_SHIFT),
 * new_va + ((off + k) << PAGE_SHIFT)). Returns 1 on success, 0 on OOM. */
static inline uint64_t space_move_reserve(struct space *S, uintptr_t new_va, uint64_t off, uint64_t k)
{
    return space_reserve(S, new_va + (off << PAGE_SHIFT), k) ? 1 : 0;
}

/* Invoke the emitted space_move_run at page offset cur for cnt pages. */
static inline void space_move_batch(struct space *S, uintptr_t src_va, uintptr_t dst_va,
                                    uint64_t cur, uint64_t cnt)
{
    space_move_run(S, src_va + (cur << PAGE_SHIFT), dst_va + (cur << PAGE_SHIFT), cnt);
}

/* Trim empty destination page tables after an OOM rollback. */
static inline void space_move_trim(struct space *S, uintptr_t new_va, uint64_t off)
{
    space_trim_range(S, new_va, off);
}
