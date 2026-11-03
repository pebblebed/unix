/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from vm/kva.lean by `lake build kva_gen`. Do not edit.
 * The Lean file holds the map and the unmap protocol of the kernel
 * virtual area, the proof that each program step is a step of the
 * TLB machine of vm/tlb.lean (so the frame kva_unmap returns is in no
 * TLB and no table), and the printer that produced this text. The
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
struct frame * kva_unmap(uintptr_t va);

void kva_map(uintptr_t va, struct frame *f)
{
    pte_t *e;
    pte_t word;
    struct adaptive *l;
    pte_t x;
    l = &kva_lock;
    adaptive_acquire(l);
    e = mmu_kpte(va);
    x = __atomic_load_n(&e[0], __ATOMIC_ACQUIRE);
    if (x != 0) {
        kva_bad_map();
    } else {
        word = kva_word(f);
        __atomic_store_n(&e[0], word, __ATOMIC_RELEASE);
    }
    adaptive_release(l);
}

struct frame * kva_unmap(uintptr_t va)
{
    pte_t *e;
    struct adaptive *l;
    pte_t x;
    struct frame *f;
    uint64_t members;
    l = &kva_lock;
    adaptive_acquire(l);
    e = mmu_kpte(va);
    x = __atomic_load_n(&e[0], __ATOMIC_ACQUIRE);
    if (x == 0) {
        kva_bad_unmap();
        f = FRAME_NONE;
    } else {
        f = kva_frame(x);
        __atomic_store_n(&kva_op.frame, f, __ATOMIC_RELEASE);
        __atomic_store_n(&e[0], 0, __ATOMIC_RELEASE);
        tlb_unmap_fence();
        members = __atomic_load_n(&kernel_cpus, __ATOMIC_ACQUIRE);
        xcall(XCALL_TLB_FLUSH, va, members);
        __atomic_store_n(&kva_op.frame, FRAME_NONE, __ATOMIC_RELEASE);
    }
    adaptive_release(l);
    return f;
}
