/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from vm/space.lean by `lake build space_gen`. Do not edit.
 * The Lean file holds the map, the batched unmap protocol, the
 * permission change, the destroy of a space's user half and the trim
 * of its empty page tables, the proof
 * that each program step is a step of the TLB machine of vm/tlb.lean
 * with the space's CPU set as the shootdown's members (so every frame
 * of the chain space_unmap_run returns is in no TLB and no table, a
 * page space_protect has narrowed is in no TLB with the permission it
 * lost, a table space_trim detached is in no TLB at any path and no
 * table before its frame goes back, and a destroyed space's tables and
 * frames likewise, with no
 * flush: its set is empty), and the printer that produced this text.
 * space_unmap_run and space_protect need a frame: each reads its entry
 * by kind (space_entry) and panics on one that names none, be it empty
 * or untouched (space_bad_unmap, space_bad_protect). The lock is the
 * space's adaptive lock through its specification
 * (concurrency/adaptive_spec.lean); the record is the space's; the
 * primitives are space_prims.h.
 */
#include <stdint.h>
#include "vm/space.h"
#include "vm/space_prims.h"
#include "concurrency/adaptive.h"
#include "concurrency/xcall.h"
#include "arch/x86_64/hal/mmu.h"

void space_map(struct space *S, uintptr_t va, struct frame *f, uint64_t prot);
struct frame * space_unmap_run(struct space *S, uintptr_t va, uint64_t n);
void space_protect(struct space *S, uintptr_t va, uint64_t prot);
void space_destroy(struct space *S);
void space_trim(struct space *S, uintptr_t va, uintptr_t end);
uint64_t space_file_prot(uint64_t prot, uint64_t shared, uint64_t many);

void space_map(struct space *S, uintptr_t va, struct frame *f, uint64_t prot)
{
    struct adaptive *l;
    pte_t *e;
    pte_t word;
    pte_t x;
    l = &S->lock;
    adaptive_acquire(l);
    e = mmu_upte(S, va);
    x = __atomic_load_n(&e[0], __ATOMIC_RELAXED);
    if (x != 0) {
        space_bad_map();
    } else {
        word = space_word(f, prot);
        __atomic_store_n(&e[0], word, __ATOMIC_RELAXED);
    }
    adaptive_release(l);
}

struct frame * space_unmap_run(struct space *S, uintptr_t va, uint64_t n)
{
    struct adaptive *l;
    pte_t *e;
    struct frame *f;
    pte_t x;
    struct frame *head;
    uint64_t i;
    if (SPACE_RUN_MAX < n) {
        space_bad_run();
    }
    l = &S->lock;
    adaptive_acquire(l);
    head = FRAME_NONE;
    i = 0;
    while (i < n) {
        e = mmu_upte(S, va + (i << PAGE_SHIFT));
        x = space_entry(e);
        if (x == 0 || x == SPACE_UNTOUCHED) {
            space_bad_unmap(x);
        } else {
            f = space_frame(x);
            S->op.frame[i] = f;
            S->op.n = i + 1;
            __atomic_store_n(&e[0], 0, __ATOMIC_RELAXED);
            f->vnext = head;
            head = f;
        }
        i = i + 1;
    }
    tlb_unmap_fence();
    xcall2(XCALL_TLB_FLUSH, va, n, __atomic_load_n(&S->cpus, __ATOMIC_ACQUIRE));
    S->op.n = 0;
    adaptive_release(l);
    return head;
}

void space_protect(struct space *S, uintptr_t va, uint64_t prot)
{
    struct adaptive *l;
    pte_t *e;
    struct frame *f;
    uint64_t old;
    pte_t word;
    pte_t x;
    l = &S->lock;
    adaptive_acquire(l);
    e = mmu_upte(S, va);
    x = space_entry(e);
    if (x == 0 || x == SPACE_UNTOUCHED) {
        space_bad_protect(x);
    } else {
        f = space_frame(x);
        old = space_prot(x);
        if (old != prot && old != SPACE_PROT_NONE && (old != SPACE_PROT_R || prot == SPACE_PROT_NONE) && (old != SPACE_PROT_COW || prot == SPACE_PROT_NONE)) {
            word = space_word(f, prot & ~(uint64_t)(SPACE_PROT_W | SPACE_PROT_X));
            __atomic_store_n(&e[0], word, __ATOMIC_RELAXED);
            tlb_unmap_fence();
            xcall2(XCALL_TLB_FLUSH, va, 1, __atomic_load_n(&S->cpus, __ATOMIC_ACQUIRE));
            old = prot - (prot) % (4);
        }
        if (old != prot) {
            word = space_word(f, prot);
            __atomic_store_n(&e[0], word, __ATOMIC_RELAXED);
        }
    }
    adaptive_release(l);
}

void space_destroy(struct space *S)
{
    struct adaptive *l;
    l = &S->lock;
    adaptive_acquire(l);
    space_destroy_check(S);
    space_half_free(S);
    adaptive_release(l);
    space_root_free(S);
}

void space_trim(struct space *S, uintptr_t va, uintptr_t end)
{
    struct adaptive *l;
    uint64_t k;
    l = &S->lock;
    adaptive_acquire(l);
    k = space_tables_detach(S, va, end);
    if (k != 0) {
        tlb_unmap_fence();
        xcall2(XCALL_TLB_FLUSH, 0, TLB_FLUSH_RUN_MAX + 1, __atomic_load_n(&S->cpus, __ATOMIC_ACQUIRE));
        space_tables_free(S);
    }
    adaptive_release(l);
}

uint64_t space_file_prot(uint64_t prot, uint64_t shared, uint64_t many)
{
    uint64_t r;
    if (prot == SPACE_PROT_W && shared == 0 && many != 0) {
        r = SPACE_PROT_COW;
    } else {
        r = prot;
    }
    return r;
}
