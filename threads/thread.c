/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from threads/thread.lean by `lake build thread_gen`.
 * Do not edit. The Lean file holds the state machine, the conservation
 * proofs, and the printer that produced this text.
 */
#include <stdbool.h>
#include <stdint.h>
#include "threads/thread.h"
#include "threads/thread_prims.h"

bool thread_claim(uint64_t t);
void thread_set_current(uint64_t t);
void thread_switched_out(uint64_t t, uint64_t st);
bool thread_wake(uint64_t t);
void thread_drained(uint64_t t);

bool thread_claim(uint64_t t)
{
    uint64_t old;
    old = 2;
    (void)__atomic_compare_exchange_n(&threads[t].state, &old, 1, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
    return old == 2;
}

void thread_set_current(uint64_t t)
{
    __atomic_store_n(&ccb[cpu_id()].current, t, __ATOMIC_RELEASE);
}

void thread_switched_out(uint64_t t, uint64_t st)
{
    __atomic_store_n(&ccb[cpu_id()].current, THREAD_NONE, __ATOMIC_RELEASE);
    __atomic_store_n(&threads[t].state, st, __ATOMIC_RELEASE);
}

bool thread_wake(uint64_t t)
{
    uint64_t old;
    old = 0;
    (void)__atomic_compare_exchange_n(&threads[t].state, &old, 3, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
    return old == 0;
}

void thread_drained(uint64_t t)
{
    __atomic_store_n(&threads[t].state, 2, __ATOMIC_RELEASE);
}
