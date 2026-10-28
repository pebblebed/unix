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

void runqueue_insert(uint64_t q, uint64_t t, uint64_t p);
uint64_t runqueue_take(uint64_t q);
void sched_enqueue(uint64_t t, uint64_t p);
uint64_t sched_pick(uint64_t q);

void runqueue_insert(uint64_t q, uint64_t t, uint64_t p)
{
    uint64_t i;
    uint64_t hh;
    uint64_t tl;
    i = q * 4 + p;
    __atomic_store_n(&threads[t].qnext, 0, __ATOMIC_RELEASE);
    hh = __atomic_load_n(&RQ_HEAD(i), __ATOMIC_ACQUIRE);
    if (hh == 0) {
        __atomic_store_n(&RQ_HEAD(i), t, __ATOMIC_RELEASE);
    } else {
        tl = __atomic_load_n(&RQ_TAIL(i), __ATOMIC_ACQUIRE);
        __atomic_store_n(&threads[tl].qnext, t, __ATOMIC_RELEASE);
    }
    __atomic_store_n(&RQ_TAIL(i), t, __ATOMIC_RELEASE);
}

uint64_t runqueue_take(uint64_t q)
{
    uint64_t p;
    uint64_t t;
    uint64_t i;
    uint64_t lvl __attribute__((unused));
    uint64_t nx;
    p = 0;
    t = 0;
    while (p < 4) {
        i = q * 4 + p;
        t = __atomic_load_n(&RQ_HEAD(i), __ATOMIC_ACQUIRE);
        if (t != 0) {
            lvl = p;
            p = 4;
        } else {
            p = p + 1;
        }
    }
    if (t != 0) {
        nx = __atomic_load_n(&threads[t].qnext, __ATOMIC_ACQUIRE);
        __atomic_store_n(&RQ_HEAD(i), nx, __ATOMIC_RELEASE);
    }
    return t;
}

void sched_enqueue(uint64_t t, uint64_t p)
{
    uint64_t q;
    q = cpu_id();
    corelock_acquire(&ccb[q].rq_lock);
    runqueue_insert(q, t, p);
    __atomic_store_n(&threads[t].state, 2, __ATOMIC_RELEASE);
    corelock_release(&ccb[q].rq_lock);
}

uint64_t sched_pick(uint64_t q)
{
    uint64_t t;
    uint64_t old;
    corelock_acquire(&ccb[q].rq_lock);
    t = runqueue_take(q);
    if (t != 0) {
        old = 2;
        (void)__atomic_compare_exchange_n(&threads[t].state, &old, 1, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
    }
    corelock_release(&ccb[q].rq_lock);
    return t;
}
