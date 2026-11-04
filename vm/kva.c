/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from vm/kva.lean by `lake build kva_gen`. Do not edit.
 * The Lean file holds the map and the batched unmap protocol of the
 * kernel virtual area, the proof that each program step is a step of
 * the TLB machine of vm/tlb.lean (so every frame of the chain
 * kva_unmap_run returns is in no TLB and no table), and the printer
 * that produced this text. The
 * lock is the adaptive lock through its specification
 * (concurrency/adaptive_spec.lean); the lock and the in-flight record
 * are kva_table.c; the primitives are kva_prims.h.
 */
#include <stdint.h>
#include "vm/kva.h"
#include "vm/kva_prims.h"
#include "vm/space.h"
#include "concurrency/adaptive.h"
#include "concurrency/xcall.h"
#include "arch/x86_64/hal/mmu.h"

void kva_map(uintptr_t va, struct frame *f);
struct frame * kva_unmap_run(uintptr_t va, uint64_t n);

void kva_map(uintptr_t va, struct frame *f)
{
    pte_t *e;
    pte_t word;
    struct adaptive *l;
    pte_t x;
    l = &kva_lock;
    adaptive_acquire(l);
    e = mmu_kpte(va);
    x = __atomic_load_n(&e[0], __ATOMIC_RELAXED);
    if (x != 0) {
        kva_bad_map();
    } else {
        word = kva_word(f);
        __atomic_store_n(&e[0], word, __ATOMIC_RELAXED);
    }
    adaptive_release(l);
}

struct frame * kva_unmap_run(uintptr_t va, uint64_t n)
{
    pte_t *e;
    struct frame *f;
    struct adaptive *l;
    struct frame *head;
    uint64_t i;
    pte_t x;
    uint64_t members;
    if (KVA_RUN_MAX < n) {
        kva_bad_run();
    }
    l = &kva_lock;
    adaptive_acquire(l);
    head = FRAME_NONE;
    i = 0;
    while (i < n) {
        e = mmu_kpte(va + (i << PAGE_SHIFT));
        x = __atomic_load_n(&e[0], __ATOMIC_RELAXED);
        if (x == 0) {
            kva_bad_unmap();
        } else {
            f = kva_frame(x);
            kva_op.frame[i] = f;
            kva_op.n = i + 1;
            __atomic_store_n(&e[0], 0, __ATOMIC_RELAXED);
            f->vnext = head;
            head = f;
        }
        i = i + 1;
    }
    tlb_unmap_fence();
    members = __atomic_load_n(&kernel_cpus, __ATOMIC_ACQUIRE);
    xcall2(XCALL_TLB_FLUSH, va, n, members);
    kva_op.n = 0;
    adaptive_release(l);
    return head;
}
