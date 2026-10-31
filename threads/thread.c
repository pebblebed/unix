/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from threads/thread.lean by `lake build thread_gen`.
 * Do not edit. The Lean file holds the state machine, the conservation
 * proofs, and the printer that produced this text.
 */
#include <stdbool.h>
#include <stdint.h>
#include "threads/thread.h"
#include "threads/thread_prims.h"

bool thread_claim(struct thread *t);
void thread_set_current(struct thread *t);
void thread_switched_out(struct thread *t, uint64_t st);
bool thread_wake(struct thread *t);
void thread_drained(struct thread *t);

bool thread_claim(struct thread *t)
{
    uint64_t old;
    old = 2;
    (void)__atomic_compare_exchange_n(&t->state, &old, 1, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
    return old == 2;
}

void thread_set_current(struct thread *t)
{
    __atomic_store_n(&this_ccb()->current, t, __ATOMIC_RELEASE);
}

void thread_switched_out(struct thread *t, uint64_t st)
{
    __atomic_store_n(&this_ccb()->current, THREAD_NONE, __ATOMIC_RELEASE);
    __atomic_store_n(&t->state, st, __ATOMIC_RELEASE);
}

bool thread_wake(struct thread *t)
{
    uint64_t old;
    old = 0;
    (void)__atomic_compare_exchange_n(&t->state, &old, 3, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
    return old == 0;
}

void thread_drained(struct thread *t)
{
    __atomic_store_n(&t->state, 2, __ATOMIC_RELEASE);
}
