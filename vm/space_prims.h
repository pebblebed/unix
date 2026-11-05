/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The trusted primitives of the emitted vm/space.c (vm/space.lean names
 * each by the text of its call); arch/x86_64/INVARIANTS.md,
 * "vm/space_prims.h". */
#pragma once
#include <stdint.h>
#include "arch/x86_64/hal/mmu.h"
#include "memory_management/page_alloc/frame.h"
#include "lib/panic.h"

/* A present user data page: writable, user-accessible, not executable.
 * space_frame is its inverse on present entries. */
static inline pte_t space_word(struct frame *f)
{
    return frame_phys(f) | PTE_P | PTE_RW | PTE_US | PTE_NX;
}

static inline struct frame *space_frame(pte_t x)
{
    return frame_at((x & PTE_ADDR) >> FRAME_SHIFT);
}

static inline void space_bad_map(void)
{
    panic("space_map: page is mapped already");
}

static inline void space_bad_unmap(void)
{
    panic("space_unmap_run: page is not mapped");
}

static inline void space_bad_run(void)
{
    panic("space_unmap_run: batch longer than SPACE_RUN_MAX");
}
