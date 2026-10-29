/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from concurrency/corelock.lean by `lake build corelock_gen`.
 * Do not edit. The Lean file holds the model, the mutual-exclusion
 * proof, and the printer that produced this text.
 */
#include <stdint.h>
#include "concurrency/corelock.h"
#include "concurrency/corelock_prims.h"

void corelock_acquire(struct corelock *l);
void corelock_serve(struct corelock *l);
void corelock_release(struct corelock *l);

void corelock_acquire(struct corelock *l)
{
    uint64_t t;
    uint64_t cur;
    preempt_disable();
    t = __atomic_fetch_add(&l->next, 1, __ATOMIC_ACQ_REL);
    cur = __atomic_load_n(&l->owner, __ATOMIC_ACQUIRE);
    while (cur != t) {
        pause();
        cur = __atomic_load_n(&l->owner, __ATOMIC_ACQUIRE);
    }
}

void corelock_serve(struct corelock *l)
{
    (void)__atomic_fetch_add(&l->owner, 1, __ATOMIC_ACQ_REL);
}

void corelock_release(struct corelock *l)
{
    (void)__atomic_fetch_add(&l->owner, 1, __ATOMIC_ACQ_REL);
    preempt_enable();
}
