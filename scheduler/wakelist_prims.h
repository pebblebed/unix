/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Trusted primitives for wakelist.c: the model's `Expr.cpu`, shared
 * with thread.c; sched_enqueue_home, the C spelling of the drain's
 * RUNNABLE store (wakebatch.lean, `drain`; scheduler/sched.c); and
 * wakelist_rearm, the drain's call for another pass. */
#pragma once
#include "threads/thread_prims.h"
#include "scheduler/sched.h"
#include "arch/x86_64/hal/smp.h"

/* The model's prim `wakelist_rearm` (wakebatch.lean, `drain`): ask for
 * another pass of this CPU's scheduler, by the reschedule interrupt
 * to this CPU. The drain calls it inside a pass, masked, when it
 * leaves a remainder or began with one: the interrupt is latched
 * until the thread switched to unmasks, taken there, and its stub's
 * need-resched makes the return from interrupt enter the scheduler.
 * Not need-resched set here: schedule clears it after its drain
 * (loop.lean). scheduler/loop_ipi3.lean reads the call as a start of
 * this CPU's reschedule clock (`rearms`). */
static inline void wakelist_rearm(void)
{
    smp_send_resched(this_ccb());
}
