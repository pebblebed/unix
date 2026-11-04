/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The kernel virtual area's primitives, called from the generated
 * kva.c. Trusted; arch/x86_64/INVARIANTS.md ("vm/kva_prims.h"). The
 * model (kva.lean) identifies an entry with its page and a present
 * word with its frame; these two encodings are what makes that
 * identification true: kva_frame(kva_word(f)) == f for every frame. */
#pragma once
#include <stdint.h>
#include "arch/x86_64/hal/mmu.h"
#include "memory_management/page_alloc/frame.h"
#include "lib/panic.h"

/* The entry word that maps f: present, writable, global (the kernel
 * half is in every space), no-execute. */
static inline pte_t kva_word(struct frame *f)
{
    return frame_phys(f) | PTE_P | PTE_RW | PTE_G | PTE_NX;
}

/* The frame a present entry word maps. */
static inline struct frame *kva_frame(pte_t x)
{
    return frame_at((x & PTE_ADDR) >> FRAME_SHIFT);
}

/* The bad paths: dead in the model (the test maps only unmapped pages
 * and unmaps only mapped ones); in the C they stop. */
static inline void kva_bad_map(void)
{
    panic("kva_map: page is mapped already");
}

static inline void kva_bad_unmap(void)
{
    panic("kva_unmap_run: page is not mapped");
}

static inline void kva_bad_run(void)
{
    panic("kva_unmap_run: batch longer than KVA_RUN_MAX");
}
