/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Trusted primitives for corelock.c. Each is a `prim` of the model in
 * corelock.lean, where it has no effect: the model has one thread per
 * CPU and nothing to preempt. That these really disable and enable
 * preemption is a Rely on the scheduler (concurrency/INVARIANTS.md).
 *
 * preempt_enable enters the scheduler if need-resched was set while
 * preemption was off (concurrency/INVARIANTS.md, "Preemption is
 * disabled only by core locks..."). It is called after the lock is
 * released, so no core lock is held when the scheduler runs. */
#pragma once
#include <stdbool.h>
#include "arch/x86_64/hal/cpu_prims.h"
#include "arch/x86_64/hal/intr.h"
#include "scheduler/ccb.h"
#include "scheduler/sched.h"
#include "threads/thread_prims.h"

/* The count is this CPU's, so the CPU is found and the count changed
 * under one mask: unmasked, a thread preempted between reading the
 * CPU's index and the increment, and resumed elsewhere, would raise
 * the count of the CPU it left (which then never preempts again) and
 * run on with preemption on (threads/INVARIANTS.md, "Reading the
 * CPU's block"). */
static inline void preempt_disable(void)
{
    bool was = intr_disable();
    ccb[cpu_id()].preempt_count++;
    intr_set(was);
    __atomic_signal_fence(__ATOMIC_SEQ_CST);
}

static inline void preempt_enable(void)
{
    __atomic_signal_fence(__ATOMIC_SEQ_CST);
    bool was = intr_disable();
    struct ccb *c = &ccb[cpu_id()];
    if (--c->preempt_count == 0 && c->need_resched)
        schedule(SCHED_YIELD);
    intr_set(was);
}
