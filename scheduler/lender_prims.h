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
#include "scheduler/sched.h"
#include "arch/x86_64/hal/intr.h"
#include "arch/x86_64/hal/smp.h"
#include "concurrency/lend.h"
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

/* A thread whose level changed and that the requeue found on NO run
 * queue (Linear PEB-1169, (b)): the emitted relevel calls this when
 * lender_requeue answers 0. The thread may be RUNNING on another CPU
 * at a level it has just lost, where no queue's order reaches it and
 * until the next tick nothing asks that CPU for a pass. So: find the
 * CPU whose current thread it is, read the thread's level now, and
 * if a BETTER level is queued on that CPU send it the reschedule
 * interrupt, the tick's own first rule (sched.c, sched_tick) asked
 * now instead of at the next tick.
 *
 * Why not a pass whatever is queued: a pass picks before it queues
 * the thread it takes the CPU from (Linear PEB-1170), so a pass with
 * nothing better queued would hand the CPU to a worse thread, and a
 * thread just LENT a level would lose the CPU it was lent it for.
 *
 * TRUSTED, read, in no listing (the model's step is a primitive's).
 * Every read is one aligned load with no lock: another CPU's
 * current, the thread's counts (lend_epri, as the tick reads them),
 * that CPU's queue heads, which only it adds to. All may be stale:
 * a look that misses (the thread not yet current, a better thread
 * queued a moment later) is mended by that CPU's next tick, which
 * judges its runner by its level now; a look that sees too much is
 * one pass too many. At most smp_online() + 2 * NPRIO loads, the
 * scan's, and one wrmsr; no lock, no loop on another's state. Never
 * the caller's own CPU: its current thread is the caller, and the
 * caller's own change takes relevel's other arm.
 *
 * WHAT THE CALLER HOLDS: preemption off and its walk's chain locks
 * (sleep-queue class: its own lock's, and at a hop one more), not
 * masked: lender_leave has restored the flag. So these loads and
 * the one wrmsr are inside that hold of the chain locks, once for
 * each requeue of the walk that answers 0, and in no masked
 * stretch: INTR_OFF_MAX does not move. smp_send_resched is one
 * wrmsr and takes no lock (hal/smp.c); sched_stub_wake calls it
 * today with preemption off from wakers that hold a sleep-queue
 * lock, so the lock-order checker has nothing to learn here.
 *
 * Counted: each send adds one to this CPU's ccb.look_sends, which
 * the boot's judge reads (selftest=stale). The boot word "nolook"
 * sets sched_look_off, read first, and the look then does nothing:
 * so that the judge can see the tick's rule alone. */
static inline void sched_mark_runner(struct thread *t)
{
    if (__atomic_load_n(&sched_look_off, __ATOMIC_RELAXED) != 0)
        return;                                  /* the boot word "nolook": the tick's rule alone */
    uint64_t n = smp_online();
    for (uint64_t i = 0; i < n; i++) {
        struct ccb *c = ccb_at(i);
        if (__atomic_load_n(&c->current, __ATOMIC_ACQUIRE) != t)
            continue;
        if (c == this_ccb())
            return;
        uint64_t lv = lend_epri(t, t->prio);
        for (uint64_t p = 0; p < lv; p++)
            if (__atomic_load_n(&c->pin_head[p], __ATOMIC_ACQUIRE) != THREAD_NONE ||
                __atomic_load_n(&c->rq_head[p], __ATOMIC_ACQUIRE) != THREAD_NONE) {
                this_ccb()->look_sends++;        /* preemption is off: this CPU's alone */
                smp_send_resched(c);
                return;
            }
        return;
    }
}

/* The requeue's panic past LEND_BACK_MAX (scheduler/runqueue.h): the
 * emitted sched_requeue_lent calls it under the queue's lock with
 * the count it has just made. It does nothing on a boot whose
 * exercise makes loans by hand (sched.h, sched_loans_by_hand; the
 * boot word "requeue"): those loans are no lock's, thousands are
 * taken back in one stay, and the limit is a statement about the
 * locks. In the model the primitive is a step that writes nothing
 * and goes on (scheduler/runqueue3.lean, `.prim`), so the return is
 * a path the listing has. */
#define lend_back_panic(t, nb) \
    do { \
        if (__atomic_load_n(&sched_loans_by_hand, __ATOMIC_RELAXED) == 0) \
            panic("requeue: thread %lu had %lu loans taken back in one stay on a run queue", \
                  thread_tid(t), (uint64_t)(nb)); \
    } while (0)
