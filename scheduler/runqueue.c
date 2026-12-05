/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from scheduler/runqueue2.lean by `lake build runqueue_gen`.
 * Do not edit. Printed: the pop and the pick, runqueue_take and
 * sched_pick. The model's insert, remove, enqueue and requeue are
 * not printed: nothing called them, the kernel's being runqueue3.c's
 * (sched_enqueue_lent, sched_requeue_lent). The Lean file holds the
 * model; beside it are the proofs, of the model with all six, that a
 * thread is on at most one list, that RUNNABLE means on a list,
 * popped or being moved, that the pop takes the oldest thread at the
 * highest non-empty priority, that every lock section is bounded,
 * and the same under x86-TSO (runqueue2_thm.lean,
 * runqueue2_bound.lean, runqueue2_tso.lean). The printer that
 * produced this text is runqueue_gen.lean. The lock calls are
 * concurrency/corelock.c inlined in the proofs; see `call` in
 * model/Lang.lean.
 */
#include <stdint.h>
#include "scheduler/runqueue.h"
#include "scheduler/runqueue_prims.h"

struct thread * runqueue_take(uint64_t q);
struct thread * sched_pick(uint64_t q);

struct thread * runqueue_take(uint64_t q)
{
    uint64_t p;
    struct thread *t;
    uint64_t i;
    uint64_t lvl __attribute__((unused));
    struct thread *nx;
    p = 0;
    t = THREAD_NONE;
    while (p < 4) {
        i = q * 4 + p;
        t = __atomic_load_n(&RQ_HEAD(i), __ATOMIC_ACQUIRE);
        if (t != THREAD_NONE) {
            lvl = p;
            p = 4;
        } else {
            p = p + 1;
        }
    }
    if (t != THREAD_NONE) {
        nx = __atomic_load_n(&t->qnext, __ATOMIC_ACQUIRE);
        __atomic_store_n(&RQ_HEAD(i), nx, __ATOMIC_RELEASE);
        if (nx != THREAD_NONE) {
            __atomic_store_n(&nx->qprev, THREAD_NONE, __ATOMIC_RELEASE);
        }
        __atomic_store_n(&t->qof, 0, __ATOMIC_RELEASE);
    }
    return t;
}

struct thread * sched_pick(uint64_t q)
{
    struct thread *t;
    uint64_t old;
    corelock_acquire(RQ_LOCK(q));
    t = runqueue_take(q);
    if (t != THREAD_NONE) {
        old = 2;
        (void)__atomic_compare_exchange_n(&t->state, &old, 1, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
    }
    corelock_release(RQ_LOCK(q));
    return t;
}
