/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from threads/thread_life.lean by `lake build thread_life_gen`.
 * Do not edit. The Lean files hold the exit path and the reaper's
 * pass as a program around the scheduler loop, the simulation that
 * brings scheduler/loop.lean's invariant to it, and the lifetime
 * theorem (threads/thread_life_thm.lean): a record reaches
 * thread_free only after its thread's final switch-out is published,
 * off every run queue, owned by no CPU, in no wake, and once.
 */
#include <stdbool.h>
#include <stdint.h>
#include "threads/thread.h"
#include "threads/thread_life_prims.h"

void thread_exit(void);
bool thread_reap(void);

void thread_exit(void)
{
    struct thread *xt;
    struct thread *xold;
    struct thread *xseen;
    uint64_t st;
    uint64_t sq;
    (void)intr_disable();
    xt = __atomic_load_n(&this_ccb()->current, __ATOMIC_ACQUIRE);
    xold = __atomic_load_n(&thread_zombies, __ATOMIC_ACQUIRE);
    __atomic_store_n(&xt->reap_next, xold, __ATOMIC_RELEASE);
    xseen = xold;
    (void)__atomic_compare_exchange_n(&thread_zombies, &xseen, xt, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
    while (xseen != xold) {
        xold = xseen;
        __atomic_store_n(&xt->reap_next, xold, __ATOMIC_RELEASE);
        xseen = xold;
        (void)__atomic_compare_exchange_n(&thread_zombies, &xseen, xt, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
    }
    st = SCHED_BLOCK;
    sq = 0;
    __atomic_store_n(&this_ccb()->block_lock, sq, __ATOMIC_RELEASE);
    /* no sleep-queue lock is held across this switch */
    schedule(st);
    thread_exit_returned();
    while (1) {
    }
}

bool thread_reap(void)
{
    uint64_t rb;
    uint64_t rmore;
    struct thread *rz;
    uint64_t rgo;
    uint64_t rseen;
    struct thread *rn;
    rb = __atomic_exchange_n(&thread_reap_busy, 1, __ATOMIC_ACQ_REL);
    rmore = 1;
    if (rb != 0) {
        return rmore == 1;
    }
    rz = __atomic_load_n(&thread_reaping, __ATOMIC_ACQUIRE);
    if (rz == THREAD_NONE) {
        rz = __atomic_exchange_n(&thread_zombies, THREAD_NONE, __ATOMIC_ACQ_REL);
        __atomic_store_n(&thread_reaping, rz, __ATOMIC_RELEASE);
    }
    rgo = 1;
    while (rgo == 1 && rz != THREAD_NONE) {
        rseen = __atomic_load_n(&rz->state, __ATOMIC_ACQUIRE);
        if (rseen == THREAD_BLOCKED) {
            rn = __atomic_load_n(&rz->reap_next, __ATOMIC_ACQUIRE);
            __atomic_store_n(&thread_reaping, rn, __ATOMIC_RELEASE);
            thread_free(rz);
            rz = rn;
        } else {
            rgo = 0;
        }
    }
    rmore = 0;
    if (rz != THREAD_NONE) {
        rmore = 1;
    }
    __atomic_store_n(&thread_reap_busy, 0, __ATOMIC_RELEASE);
    return rmore == 1;
}
