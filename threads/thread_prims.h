/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Trusted primitives for the generated code: the model's `Expr.cpu`.
 * Each CPU's GS base points at its CPU control block, whose first
 * word is its index (scheduler/ccb.h); set by cpu_set_ccb before
 * anything on that CPU calls this. Axiom in arch/x86_64/INVARIANTS.md
 * ("per-CPU base"). */
#pragma once
#include <stdint.h>
#include "scheduler/ccb.h"

static inline uint64_t cpu_id(void)
{
    uint64_t id;
    __asm__ volatile ("movq %%gs:0, %0" : "=r"(id));
    return id;
}

static inline struct ccb *this_ccb(void)
{
    return &ccb[cpu_id()];
}
