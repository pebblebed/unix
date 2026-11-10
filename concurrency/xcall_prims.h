/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Trusted primitives for xcall.c. Each is a `prim` or the text of a
 * `call` in xcall.lean.
 *
 * preempt_disable, preempt_enable and pause are the core lock's
 * (corelock_prims.h, cpu_prims.h); intr_disable and intr_set are
 * hal/intr.lean's. In the model the two masking calls are prims with
 * no effect: what they do is in xcall_irq.lean's discipline, which
 * lets no stub start on a CPU between them.
 *
 * smp_online() is the model's `choose` of a bound on the walk, at most
 * MAX_CPUS; it only grows, and a CPU that comes online after the read
 * is not a target of this call. smp_send_xcall has no effect on the
 * modelled state: it is what makes a target run its stub.
 *
 * xcall_member is the model's `choose` of whether a CPU is a target:
 * the proof holds for any set. xcall_run is the handler; the model
 * gives it one effect, the store that says mailbox m no longer owes
 * the request a run, and the handlers themselves are the trusted
 * enumeration of arch/x86_64/INVARIANTS.md (xcall_handlers.c). */
#pragma once
#include <stdbool.h>
#include <stdint.h>
#include "concurrency/corelock_prims.h"
#include "concurrency/xcall.h"
#include "arch/x86_64/hal/cpu_prims.h"
#include "arch/x86_64/hal/intr.h"
#include "arch/x86_64/hal/smp.h"
#include "threads/thread_prims.h"

/* Whether CPU t is in the set. t is below smp_online(), at most
 * MAX_CPUS, which is the width of the set. */
static inline uint64_t xcall_member(uint64_t cpus, uint64_t t)
{
    return (cpus >> t) & 1;
}

/* The handler for op, on this CPU: interrupt context, or thread
 * context with preemption disabled. */
void xcall_run(enum xcall_op op, uint64_t arg, uint64_t arg2);

/* The initiator's own share: it is never a target of its own call. */
static inline void xcall_run_self(uint64_t cpus, enum xcall_op op, uint64_t arg, uint64_t arg2)
{
    if (xcall_member(cpus, cpu_id()))
        xcall_run(op, arg, arg2);
}
