/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from vm/mremap.lean by `lake build vm_mremap_gen`. Do not edit.
 * The Lean modules (vm/mremap.lean, vm/mremap_sim.lean, vm/mremap_lend.lean)
 * hold space_move_run and space_move_pages, the proof that every step of
 * space_move_run with the hand-off adaptive lock simulates vm/tlb.lean (so
 * every moved frame is flushed from every CPU's TLB before destination
 * publication and no CPU retains a stale TLB entry for the old virtual
 * address on return, while preserving W^X, COW, PROT_NONE, and untouched-lazy
 * entries verbatim), and the proof that space_move_pages either moves every
 * page or rolls back cleanly on mid-move OOM with zero leaked frames or stale
 * TLB entries. The trusted primitives are in vm/mremap_prims.h.
 */
#include <stddef.h>
#include <stdint.h>
#include "vm/mremap.h"
#include "vm/mremap_prims.h"
#include "concurrency/adaptive.h"
#include "concurrency/xcall.h"
#include "arch/x86_64/hal/mmu.h"

void space_move_run(struct space *S, uintptr_t old_va, uintptr_t new_va, uint64_t n);
uint64_t space_move_pages(struct space *S, uintptr_t old_va, uintptr_t new_va, uint64_t npages);

void space_move_run(struct space *S, uintptr_t old_va, uintptr_t new_va, uint64_t n)
{
    pte_t *e;
    pte_t *d;
    pte_t x;
    pte_t y;
    uint64_t p;
    uint64_t flush;
    uint64_t i;
    if (SPACE_RUN_MAX < n) {
        space_bad_move_run();
    }
    adaptive_acquire(&S->lock);
    flush = 0;
    i = 0;
    while (i < n) {
        e = space_pte_at(S, old_va, i);
        if (e != NULL) {
            x = __atomic_load_n(&e[0], __ATOMIC_RELAXED);
        } else {
            x = 0;
        }
        S->move_saved[i] = x;
        if (x != 0) {
            __atomic_store_n(&e[0], 0, __ATOMIC_RELAXED);
            p = space_pte_present(x);
            if (p != 0) {
                flush = 1;
            }
        }
        i = i + 1;
    }
    if (flush != 0) {
        tlb_unmap_fence();
        space_move_flush(S, old_va, n);
    }
    i = 0;
    while (i < n) {
        x = S->move_saved[i];
        S->move_saved[i] = 0;
        if (x != 0) {
            d = space_pte_dst(S, new_va, i);
            y = __atomic_load_n(&d[0], __ATOMIC_RELAXED);
            if (y != 0) {
                space_bad_move_dst();
            } else {
                __atomic_store_n(&d[0], x, __ATOMIC_RELAXED);
            }
        }
        i = i + 1;
    }
    adaptive_release(&S->lock);
}

uint64_t space_move_pages(struct space *S, uintptr_t old_va, uintptr_t new_va, uint64_t npages)
{
    uint64_t cur;
    uint64_t ok;
    uint64_t off;
    uintptr_t base_va;
    uint64_t lim;
    uint64_t k;
    uintptr_t src_va;
    uintptr_t dst_va;
    uint64_t cnt;
    uint64_t r;
    uint64_t rk;
    off = 0;
    ok = 1;
    while (off < npages && ok != 0) {
        base_va = old_va;
        cur = off;
        lim = npages;
        cur = space_move_seek(S, base_va, cur, lim);
        off = cur;
        if (off < npages) {
            k = npages - off;
            if (SPACE_RUN_MAX < k) {
                k = SPACE_RUN_MAX;
            }
            ok = space_move_reserve(S, new_va, off, k);
            if (ok != 0) {
                src_va = old_va;
                dst_va = new_va;
                cur = off;
                cnt = k;
                space_move_batch(S, src_va, dst_va, cur, cnt);
                off = off + k;
            }
        }
    }
    if (ok == 0) {
        r = 0;
        while (r < off) {
            base_va = new_va;
            cur = r;
            lim = off;
            cur = space_move_seek(S, base_va, cur, lim);
            r = cur;
            if (r < off) {
                rk = off - r;
                if (SPACE_RUN_MAX < rk) {
                    rk = SPACE_RUN_MAX;
                }
                src_va = new_va;
                dst_va = old_va;
                cur = r;
                cnt = rk;
                space_move_batch(S, src_va, dst_va, cur, cnt);
                r = r + rk;
            }
        }
        space_move_trim(S, new_va, off);
    }
    return ok;
}
