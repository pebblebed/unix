/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from concurrency/adaptive.lean by `lake build adaptive_gen`.
 * Do not edit. The Lean file holds the lock's word protocol, the
 * proofs of mutual exclusion, of no lost wakeups (a waker finds its
 * thread BLOCKED; the flag is set while anyone is enrolled), their
 * x86-TSO forms (every write here is a read-modify-write), and the
 * printer that produced this text. The turnstile is
 * concurrency/turnstile.c; the chain locks are the sleepq locks.
 */
#include <stdint.h>
#include "concurrency/adaptive.h"
#include "concurrency/adaptive_prims.h"

void adaptive_acquire(struct adaptive *l);
void adaptive_release(struct adaptive *l);

void adaptive_acquire(struct adaptive *l)
{
    uint64_t b;
    struct ccb *me;
    struct thread *self;
    struct thread *old;
    uint64_t st;
    me = this_ccb();
    self = __atomic_load_n(&me->current, __ATOMIC_ACQUIRE);
    while (1) {
        old = THREAD_NONE;
        (void)__atomic_compare_exchange_n(&l->owner, &old, self, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
        if (old == THREAD_NONE) {
            return;
        }
        st = __atomic_load_n(&old->state, __ATOMIC_ACQUIRE);
        if (st == THREAD_RUNNING) {
            pause();
        } else {
            b = adaptive_chain(l);
            corelock_acquire(SQ_LOCK(b));
            (void)__atomic_exchange_n(&l->waiters, 1, __ATOMIC_ACQ_REL);
            old = THREAD_NONE;
            (void)__atomic_compare_exchange_n(&l->owner, &old, self, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
            if (old == THREAD_NONE) {
                corelock_release(SQ_LOCK(b));
                return;
            } else {
                turnstile_block(l, b);
            }
        }
    }
}

void adaptive_release(struct adaptive *l)
{
    uint64_t b;
    uint64_t more;
    uint64_t w;
    (void)__atomic_exchange_n(&l->owner, THREAD_NONE, __ATOMIC_ACQ_REL);
    w = __atomic_load_n(&l->waiters, __ATOMIC_ACQUIRE);
    if (w == 0) {
        return;
    }
    b = adaptive_chain(l);
    corelock_acquire(SQ_LOCK(b));
    more = turnstile_wakeone(l, b);
    if (more == 0) {
        (void)__atomic_exchange_n(&l->waiters, 0, __ATOMIC_ACQ_REL);
    }
    corelock_release(SQ_LOCK(b));
}
