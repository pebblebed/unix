/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The kernel virtual area: 4 KB mappings of arbitrary frames in
 * [KVA_BASE, KVA_BASE + KVA_SIZE) (arch/x86_64/boot/layout.h), made and
 * unmade one page at a time. vm/INVARIANTS.md, "Kernel virtual area".
 * kva.c is generated from kva.lean, which proves that every step of
 * these two functions is a step of the TLB machine (vm/tlb.lean), so
 * the frame kva_unmap returns is in no TLB and in no table. This
 * header is the interface; kva_table.c the lock and the in-flight
 * record; kva_prims.h the primitives. */
#pragma once
#include <stdint.h>
#include "memory_management/page_alloc/frame.h"

struct adaptive;

/* The one unmap of the kernel half in flight: its frame while it is
 * detached (cleared from its entry, flushes owed), FRAME_NONE
 * otherwise. tlb.lean's `detached` status, made concrete. Written
 * under kva_lock. */
struct kva_op {
    struct frame *frame;
};

extern struct adaptive kva_lock;   /* serialises the area's mappers; takes frame_lock under it (mmu_kpte) */
extern struct kva_op kva_op;

/* Generated (kva.c). Thread context, since the lock is adaptive and
 * mmu_kpte may allocate a table. va is a page of the area. */

/* Map frame f at the unmapped page va: present, writable, global,
 * no-execute. Mapping a mapped page panics (kva_prims.h). The caller
 * owns f and keeps owning it; the mapping is its reference. */
void kva_map(uintptr_t va, struct frame *f);

/* Unmap the mapped page va by the shootdown protocol and return its
 * frame, which on return is in no CPU's TLB and in no table
 * (kva.lean, unmap_clean): the caller may free or reuse it.
 * Unmapping an unmapped page panics. */
struct frame *kva_unmap(uintptr_t va);
