/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from scheduler/loop.lean by `lake build loop_gen`.
 * Do not edit. The Lean file holds the scheduler loop with contexts
 * and switches in the model, the proofs that publication is late (a
 * saved continuation is never RUNNING-less), that a RUNNING thread has
 * one owner, that current names a RUNNING thread, that the preemption
 * count is 1 at the switch and that idle is honest, and the printer
 * that produced this text. sched_pick, sched_enqueue_home and
 * wakelist_drain are the proved modules this loop composes; their
 * bodies are abstracted in the proofs (see the Lean file).
 */
#include <stdint.h>
#include "scheduler/sched.h"
#include "scheduler/loop_prims.h"

void schedule(uint64_t st);
void sched_finish(void);

void schedule(uint64_t st)
{
    uint64_t nc;
    uint64_t me;
    uint64_t cur;
    uint64_t idl;
    uint64_t lim;
    uint64_t next;
    uint64_t q;
    uint64_t off;
    uint64_t rnd;
    uint64_t keep;
    uint64_t dosw;
    me = cpu_id();
    __atomic_store_n(&ccb[me].preempt_count, 1, __ATOMIC_RELEASE);
    cur = __atomic_load_n(&ccb[me].current, __ATOMIC_ACQUIRE);
    idl = __atomic_load_n(&ccb[me].idle, __ATOMIC_ACQUIRE);
    wakelist_drain();
    nc = smp_online();
    lim = 2;
    if (cur == idl) {
        lim = nc + 1;
    }
    next = THREAD_NONE;
    q = me + MAX_CPUS;
    off = 1;
    rnd = 0;
    while (rnd < lim) {
        if (next == THREAD_NONE) {
            next = sched_pick(q);
        }
        rnd = rnd + 1;
        if (rnd == 1) {
            q = me;
        } else {
            q = (me + off) % (nc);
            off = off + 1;
        }
    }
    if (next == THREAD_NONE) {
        keep = 0;
        if (cur == idl) {
            keep = 1;
        }
        if (st == SCHED_YIELD) {
            keep = 1;
        }
        if (keep == 1) {
            __atomic_store_n(&ccb[me].need_resched, 0, __ATOMIC_RELEASE);
            __atomic_store_n(&ccb[me].slice, SLICE_TICKS, __ATOMIC_RELEASE);
            __atomic_store_n(&ccb[me].preempt_count, 0, __ATOMIC_RELEASE);
            dosw = 0;
        } else {
            next = idl;
            dosw = 1;
        }
    } else {
        dosw = 1;
    }
    if (dosw == 1) {
        __atomic_store_n(&ccb[me].prev, cur, __ATOMIC_RELEASE);
        __atomic_store_n(&ccb[me].prev_state, st, __ATOMIC_RELEASE);
        __atomic_store_n(&ccb[me].next, next, __ATOMIC_RELEASE);
        __atomic_store_n(&ccb[me].need_resched, 0, __ATOMIC_RELEASE);
        __atomic_store_n(&ccb[me].slice, SLICE_TICKS, __ATOMIC_RELEASE);
        ctx_switch(&threads[cur].rsp, threads[next].rsp);
        sched_finish();
    }
}

void sched_finish(void)
{
    uint64_t me;
    uint64_t p;
    uint64_t pst;
    uint64_t n;
    uint64_t idl;
    uint64_t lk;
    me = cpu_id();
    p = __atomic_load_n(&ccb[me].prev, __ATOMIC_ACQUIRE);
    pst = __atomic_load_n(&ccb[me].prev_state, __ATOMIC_ACQUIRE);
    n = __atomic_load_n(&ccb[me].next, __ATOMIC_ACQUIRE);
    idl = __atomic_load_n(&ccb[me].idle, __ATOMIC_ACQUIRE);
    if (p == idl) {
        __atomic_store_n(&ccb[me].current, n, __ATOMIC_RELEASE);
    } else {
        if (pst == SCHED_YIELD) {
            __atomic_store_n(&ccb[me].current, n, __ATOMIC_RELEASE);
            sched_enqueue_home(p);
        } else {
            __atomic_store_n(&ccb[me].current, THREAD_NONE, __ATOMIC_RELEASE);
            __atomic_store_n(&threads[p].state, THREAD_BLOCKED, __ATOMIC_RELEASE);
            __atomic_store_n(&ccb[me].current, n, __ATOMIC_RELEASE);
            lk = __atomic_load_n(&ccb[me].block_lock, __ATOMIC_ACQUIRE);
            if (lk != 0) {
                __atomic_store_n(&ccb[me].block_lock, 0, __ATOMIC_RELEASE);
                corelock_serve(SQ_LOCK(lk));
            }
        }
    }
    __atomic_store_n(&ccb[me].preempt_count, 0, __ATOMIC_RELEASE);
}
