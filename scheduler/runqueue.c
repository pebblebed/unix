/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from scheduler/runqueue.lean by `lake build runqueue_gen`.
 * Do not edit. The Lean file holds the model, the proofs that a thread
 * is on at most one FIFO, that RUNNABLE means on a FIFO, that the pop
 * takes the oldest thread at the highest non-empty priority, and that
 * every lock section is bounded, and the printer that produced this
 * text. The lock calls are concurrency/corelock.c inlined in the
 * proofs; see `call` in model/Lang.lean.
 */
#include <stdint.h>
#include "scheduler/runqueue.h"
#include "scheduler/runqueue_prims.h"

void runqueue_insert(uint64_t q, struct thread *t, uint64_t p);
struct thread * runqueue_take(uint64_t q);
void sched_enqueue(uint64_t q, struct thread *t, uint64_t p);
struct thread * sched_pick(uint64_t q);

void runqueue_insert(uint64_t q, struct thread *t, uint64_t p)
{
    uint64_t i;
    struct thread *hh;
    struct thread *tl;
    i = q * 4 + p;
    __atomic_store_n(&t->qnext, THREAD_NONE, __ATOMIC_RELEASE);
    hh = __atomic_load_n(&RQ_HEAD(i), __ATOMIC_ACQUIRE);
    if (hh == THREAD_NONE) {
        __atomic_store_n(&RQ_HEAD(i), t, __ATOMIC_RELEASE);
    } else {
        tl = __atomic_load_n(&RQ_TAIL(i), __ATOMIC_ACQUIRE);
        __atomic_store_n(&tl->qnext, t, __ATOMIC_RELEASE);
    }
    __atomic_store_n(&RQ_TAIL(i), t, __ATOMIC_RELEASE);
}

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
    }
    return t;
}

void sched_enqueue(uint64_t q, struct thread *t, uint64_t p)
{
    corelock_acquire(RQ_LOCK(q));
    runqueue_insert(q, t, p);
    __atomic_store_n(&t->state, 2, __ATOMIC_RELEASE);
    corelock_release(RQ_LOCK(q));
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
