/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Trusted primitives for the generated code: the model's `Expr.cpu`.
 * Each CPU's GS base points at its CPU control block, whose first
 * word is its index (scheduler/ccb.h); set by cpu_set_ccb before
 * anything on that CPU calls this. Axiom in arch/x86_64/INVARIANTS.md
 * ("per-CPU base"). */
#pragma once
#include <stdbool.h>
#include <stdint.h>
#include "arch/x86_64/hal/intr.h"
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

/* The thread running this code, from any context. this_ccb()->current
 * is two loads: the CPU's index, then that CPU's current. With
 * interrupts on and preemption on, the thread can be preempted
 * between them and resumed on another CPU, and the second load then
 * names whoever runs where it was. So a thread context that wants
 * itself asks here, where the two loads are under one mask; code that
 * is masked, or has preemption off, or is pinned, may read
 * this_ccb()->current as it stands. The same holds of every other
 * word of the block reached through this_ccb() or cpu_id()
 * (threads/INVARIANTS.md, "Reading the CPU's block"). */
static inline struct thread *thread_self(void)
{
    bool was = intr_disable();
    struct thread *t = this_ccb()->current;
    intr_set(was);
    return t;
}
