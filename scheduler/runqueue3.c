/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from scheduler/runqueue3.lean by `lake build runqueue3_gen`.
 * Do not edit. The run queue's entry and requeue that read a thread's
 * level under the queue's lock (PLAN.md, G8o). The Lean file holds
 * the model; beside it are the proofs that a thread is on at most
 * one list, that RUNNABLE means on a list, popped or being moved,
 * that a requeue which returns 1 leaves its thread on the list of
 * the level its scan returned and one that returns 0 wrote nothing,
 * that a thread whose qof names a queue stands at the level its base
 * and its lending counts say whenever no CPU is inside a requeue or
 * an enqueue of it, that every lock section is bounded, and the same
 * under x86-TSO (runqueue3_thm.lean, runqueue3_lent_step.lean,
 * runqueue3_zero.lean, runqueue3_bound.lean, runqueue3_tso.lean,
 * runqueue3_mark.lean). The pop and the pick are here too, limited
 * by level (Linear PEB-726): runqueue_take(q, lw) and sched_pick(q,
 * lw) scan the levels 0 to lw, and sched_pick_limit is the limit a
 * pass of schedule computes: the last level for an idle or a
 * blocking thread, else the running thread's level (its base, or a
 * better level lent to it), read with no lock. What the limit is in
 * the scheduler's program, and what the pick then takes, is
 * scheduler/whole4_limit.lean's and root_live4.lean's. The printer
 * that produced this text is runqueue3_gen.lean. The lock calls are
 * concurrency/corelock.c and the scan concurrency/lend.c's
 * lend_epri, inlined in the proofs; see `call` in model/Lang.lean.
 */
#include <stdint.h>
#include "scheduler/sched.h"
#include "scheduler/runqueue.h"
#include "scheduler/runqueue_prims.h"
#include "scheduler/lender_prims.h"
#include "concurrency/lend.h"

struct thread * runqueue_take(uint64_t q, uint64_t lw);
struct thread * sched_pick(uint64_t q, uint64_t lw);
uint64_t sched_pick_limit(struct thread *cur, struct thread *idl, uint64_t st);
void runqueue_link(uint64_t q, struct thread *t, uint64_t p);
void runqueue_unlink(uint64_t q, struct thread *t);
void sched_enqueue_lent(uint64_t q, struct thread *t);
uint64_t sched_requeue_lent(struct thread *t);
void sched_relevel(struct thread *t, uint64_t self);

struct thread * runqueue_take(uint64_t q, uint64_t lw)
{
    uint64_t p;
    struct thread *t;
    uint64_t i;
    uint64_t lvl __attribute__((unused));
    struct thread *nx;
    p = 0;
    t = THREAD_NONE;
    while (p < 4 && p < lw + 1) {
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
        if (nx != THREAD_NONE) {
            __atomic_store_n(&nx->qprev, THREAD_NONE, __ATOMIC_RELEASE);
        }
        __atomic_store_n(&t->qof, 0, __ATOMIC_RELEASE);
    }
    return t;
}

struct thread * sched_pick(uint64_t q, uint64_t lw)
{
    struct thread *t;
    uint64_t old;
    corelock_acquire(RQ_LOCK(q));
    t = runqueue_take(q, lw);
    if (t != THREAD_NONE) {
        old = 2;
        (void)__atomic_compare_exchange_n(&t->state, &old, 1, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
    }
    corelock_release(RQ_LOCK(q));
    return t;
}

uint64_t sched_pick_limit(struct thread *cur, struct thread *idl, uint64_t st)
{
    uint64_t lw;
    uint64_t lbs;
    lw = NPRIO - 1;
    if (cur != idl && st == SCHED_YIELD) {
        lbs = __atomic_load_n(&cur->prio, __ATOMIC_ACQUIRE);
        lw = lend_epri(cur, lbs);
    }
    return lw;
}

void runqueue_link(uint64_t q, struct thread *t, uint64_t p)
{
    uint64_t i;
    struct thread *hh;
    struct thread *tl;
    i = q * 4 + p;
    __atomic_store_n(&t->qnext, THREAD_NONE, __ATOMIC_RELEASE);
    hh = __atomic_load_n(&RQ_HEAD(i), __ATOMIC_ACQUIRE);
    if (hh == THREAD_NONE) {
        __atomic_store_n(&t->qprev, THREAD_NONE, __ATOMIC_RELEASE);
        __atomic_store_n(&RQ_HEAD(i), t, __ATOMIC_RELEASE);
    } else {
        tl = __atomic_load_n(&RQ_TAIL(i), __ATOMIC_ACQUIRE);
        __atomic_store_n(&t->qprev, tl, __ATOMIC_RELEASE);
        __atomic_store_n(&tl->qnext, t, __ATOMIC_RELEASE);
    }
    __atomic_store_n(&RQ_TAIL(i), t, __ATOMIC_RELEASE);
    __atomic_store_n(&t->qlv, p, __ATOMIC_RELEASE);
}

void runqueue_unlink(uint64_t q, struct thread *t)
{
    uint64_t lv;
    uint64_t i;
    struct thread *pv;
    struct thread *nx;
    lv = __atomic_load_n(&t->qlv, __ATOMIC_ACQUIRE);
    i = q * 4 + lv;
    pv = __atomic_load_n(&t->qprev, __ATOMIC_ACQUIRE);
    nx = __atomic_load_n(&t->qnext, __ATOMIC_ACQUIRE);
    if (pv == THREAD_NONE) {
        __atomic_store_n(&RQ_HEAD(i), nx, __ATOMIC_RELEASE);
    } else {
        __atomic_store_n(&pv->qnext, nx, __ATOMIC_RELEASE);
    }
    if (nx == THREAD_NONE) {
        __atomic_store_n(&RQ_TAIL(i), pv, __ATOMIC_RELEASE);
    } else {
        __atomic_store_n(&nx->qprev, pv, __ATOMIC_RELEASE);
    }
}

void sched_enqueue_lent(uint64_t q, struct thread *t)
{
    uint64_t p;
    uint64_t bs;
    corelock_acquire(RQ_LOCK(q));
    (void)__atomic_exchange_n(&t->qof, q + 1, __ATOMIC_ACQ_REL);
    bs = __atomic_load_n(&t->prio, __ATOMIC_ACQUIRE);
    p = lend_epri(t, bs);
    runqueue_link(q, t, p);
    __atomic_store_n(&t->state, 2, __ATOMIC_RELEASE);
    corelock_release(RQ_LOCK(q));
}

uint64_t sched_requeue_lent(struct thread *t)
{
    uint64_t p;
    uint64_t on;
    uint64_t rq;
    uint64_t q;
    uint64_t bs;
    uint64_t lv;
    uint64_t nb;
    on = __atomic_load_n(&t->qof, __ATOMIC_ACQUIRE);
    if (on == 0) {
        rq = 0;
        return rq;
    }
    q = on - 1;
    corelock_acquire(RQ_LOCK(q));
    on = __atomic_load_n(&t->qof, __ATOMIC_ACQUIRE);
    if (on != q + 1) {
        corelock_release(RQ_LOCK(q));
        rq = 0;
        return rq;
    }
    bs = __atomic_load_n(&t->prio, __ATOMIC_ACQUIRE);
    p = lend_epri(t, bs);
    lv = __atomic_load_n(&t->qlv, __ATOMIC_ACQUIRE);
    if (lv == p) {
        corelock_release(RQ_LOCK(q));
        rq = 1;
        return rq;
    }
    runqueue_unlink(q, t);
    runqueue_link(q, t, p);
    if (lv < p) {
        nb = __atomic_fetch_add(&t->qback, 1, __ATOMIC_ACQ_REL);
        if (LEND_BACK_MAX < nb + 1) {
            lend_back_panic(t, nb + 1);
        }
    }
    corelock_release(RQ_LOCK(q));
    rq = 1;
    return rq;
}

void sched_relevel(struct thread *t, uint64_t self)
{
    uint64_t rq;
    if (self != 0) {
        __atomic_store_n(&ccb[cpu_id()].need_resched, 1, __ATOMIC_RELEASE);
    } else {
        rq = lender_requeue(t);
        if (rq == 0) {
            sched_mark_runner(t);
        }
    }
}
