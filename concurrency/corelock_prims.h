/* Trusted primitives for corelock.c. Each is a `prim` of the model in
 * corelock.lean, where it has no effect: the model has one thread per
 * CPU and nothing to preempt. That these really disable and enable
 * preemption is a Rely on the scheduler (concurrency/INVARIANTS.md).
 *
 * Until the CPU control block exists the count is a single global;
 * there is one CPU. */
#pragma once
#include "arch/x86_64/hal/cpu_prims.h"

extern unsigned preempt_count;

static inline void preempt_disable(void)
{
    preempt_count++;
    __atomic_signal_fence(__ATOMIC_SEQ_CST);
}

static inline void preempt_enable(void)
{
    __atomic_signal_fence(__ATOMIC_SEQ_CST);
    preempt_count--;
}
