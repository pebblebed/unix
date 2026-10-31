/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from scheduler/wakelist.lean by `lake build wakelist_gen`.
 * Do not edit. The Lean file holds the model, the proofs that a thread
 * is on at most one list and every push is drained exactly once, and
 * the printer that produced this text.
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
    struct thread *cur;
    struct thread *nxt;
    cur = __atomic_exchange_n(&this_ccb()->wake_head, THREAD_NONE, __ATOMIC_ACQ_REL);
    while (cur != THREAD_NONE) {
        nxt = __atomic_load_n(&cur->wake_next, __ATOMIC_ACQUIRE);
        while (nxt == WAKE_LINK_PENDING) {
            nxt = __atomic_load_n(&cur->wake_next, __ATOMIC_ACQUIRE);
        }
        sched_enqueue_home(cur);
        cur = nxt;
    }
}
