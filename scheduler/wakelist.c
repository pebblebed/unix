/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from scheduler/wakebatch.lean by `lake build wakebatch_gen`.
 * Do not edit. The Lean file holds the model, the proofs that a thread
 * is on at most one list, remainder or drainer's chain, that a drain
 * makes at most DRAIN_BATCH threads runnable and leaves the rest where
 * the next pass finds them, and the printer that produced this text.
 */
#include <stdint.h>
#include "scheduler/wakelist.h"
#include "scheduler/wakelist_prims.h"

void wakelist_push(struct thread *t, struct ccb *d);
void wakelist_drain(void);

void wakelist_push(struct thread *t, struct ccb *d)
{
    struct thread *prev;
    __atomic_store_n(&t->wake_next, WAKE_LINK_PENDING, __ATOMIC_RELEASE);
    prev = __atomic_exchange_n(&d->wake_head, t, __ATOMIC_ACQ_REL);
    __atomic_store_n(&t->wake_next, prev, __ATOMIC_RELEASE);
}

void wakelist_drain(void)
{
    struct thread *rst;
    struct thread *cur;
    uint64_t cnt;
    struct thread *nxt;
    rst = __atomic_exchange_n(&this_ccb()->wake_rest, THREAD_NONE, __ATOMIC_ACQ_REL);
    if (rst == THREAD_NONE) {
        cur = __atomic_exchange_n(&this_ccb()->wake_head, THREAD_NONE, __ATOMIC_ACQ_REL);
    } else {
        cur = rst;
    }
    cnt = 0;
    while (cur != THREAD_NONE && cnt < DRAIN_BATCH) {
        nxt = __atomic_load_n(&cur->wake_next, __ATOMIC_ACQUIRE);
        while (nxt == WAKE_LINK_PENDING) {
            nxt = __atomic_load_n(&cur->wake_next, __ATOMIC_ACQUIRE);
        }
        sched_enqueue_home(cur);
        cur = nxt;
        cnt = cnt + 1;
    }
    (void)__atomic_exchange_n(&this_ccb()->wake_rest, cur, __ATOMIC_ACQ_REL);
    if (cur != THREAD_NONE || rst != THREAD_NONE) {
        wakelist_rearm();
    }
}
