/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The lender's bracket (Linear PEB-1099, S6; PEB-1165). A thread that
 * lends priority requeues the thread it lends to (sched_relevel,
 * emitted, scheduler/runqueue3.c), under that thread's run-queue
 * lock. A masked CPU, a pass, can wait behind that tenure, so it is
 * taken MASKED: then it is the requeue's own section, counted in the
 * requeue's listing, and no interrupt stub's length is in it.
 *
 * TRUSTED, and read, not proved. The emitted relevel calls
 * lender_requeue(t); the three lines below are all there is between
 * that call and the emitted sched_requeue_lent. The model has no
 * interrupt flag, so "the requeue runs masked" is this header's text
 * in either form it could have taken; here it is not even in the
 * printed listing. What stands in a theorem's place:
 *   - tools/lendersites.py, in every build: sched_requeue_lent is
 *     called by lender_requeue alone; lender_requeue by the emitted
 *     relevel and the boot's requeue exercise alone; ccb.lender is
 *     written here alone.
 *   - the lock-order checker (concurrency/lockorder.c, core_check):
 *     a run-queue lock over more than RQ_UNDER core locks is allowed
 *     only with the word set, and panics if interrupts are then on.
 *   - the two panics below: a bracket inside a bracket, or a leave
 *     with no enter, is a state nobody has read.
 * The word is set only between the two calls, on the CPU that made
 * them, masked throughout: the caller cannot move between them. No
 * pass and no stub sets it. */
#pragma once
#include <stdbool.h>
#include <stdint.h>
#include "threads/thread.h"
#include "threads/thread_prims.h"
#include "scheduler/ccb.h"
#include "scheduler/runqueue.h"
#include "arch/x86_64/hal/intr.h"
#include "lib/panic.h"

/* Mask, and say this CPU is a lender. Returns the flag as it was. */
static inline bool lender_enter(void)
{
    bool was = intr_disable();
    struct ccb *c = this_ccb();
    if (c->lender != 0)
        panic("lender: a lender's requeue inside a lender's requeue, cpu %lu", c->id);
    c->lender = 1;
    return was;
}

/* Masked, after lender_enter on this CPU. Unsay it and put the flag
 * back as lender_enter found it; never enables of its own accord. */
static inline void lender_leave(bool was)
{
    struct ccb *c = this_ccb();
    if (c->lender == 0)
        panic("lender: a lender's requeue left that was never entered, cpu %lu", c->id);
    c->lender = 0;
    intr_set(was);
}

/* sched_requeue_lent(t) with this CPU masked and marked a lender
 * from before its lock is asked for until after it is released. */
static inline uint64_t lender_requeue(struct thread *t)
{
    bool m = lender_enter();
    uint64_t r = sched_requeue_lent(t);
    lender_leave(m);
    return r;
}
