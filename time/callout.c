/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from time/callout.lean by `lake build callout_gen`. Do
 * not edit. The Lean files hold the callouts' operations, the proofs
 * (time/callout_thm.lean: fn_due, fn_alone, run_named, listed,
 * cancel_sync, cancel_round, set_fresh, set_unarmed, lock_exclusive,
 * cancel_found, cursor_listed, hint_low, run_due_clean;
 * time/callout_tso.lean: the same under x86-TSO;
 * time/callout_bound.lean: no masked section examines more than
 * CALLOUT_BATCH callouts) and the printer that produced this text.
 * The lock calls are concurrency/corelock.c inlined in the proofs;
 * the mask, the panic and a callout's function are the model's
 * primitives (time/callout_prims.h), time/callout.lean says how. A
 * list is doubly linked and in no order: callout_set links at the
 * head and callout_cancel unlinks through the back link, neither
 * walks. The timer thread's pass walks, at most CALLOUT_BATCH
 * callouts in a masked section, and leaves its cursor in
 * callout_scan[cpu] between sections; a cancel that unlinks the
 * callout there moves the cursor on. A function is called after its
 * list's lock is released and the mask restored; callout_running[cpu]
 * names its callout from the pop to past the call, and callout_cancel
 * goes round while that word names its callout. The tick stub's
 * unlocked question, the timer thread, the storage of
 * callout_running, callout_scan and callout_min, and sleep_ticks are
 * time/callout_glue.c, trusted.
 */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "time/callout.h"
#include "time/callout_prims.h"

void callout_set(struct callout *co, uint64_t dt, callout_fn_t fn, void *arg);
bool callout_cancel(struct callout *co);
void callout_run_due(void);

void callout_set(struct callout *co, uint64_t dt, callout_fn_t fn, void *arg)
{
    bool was;
    uint64_t me;
    uint64_t a;
    uint64_t now;
    uint64_t d;
    uint64_t mn;
    struct callout *cu;
    was = intr_disable();
    me = cpu_id();
    corelock_acquire(&callout_lock[me]);
    a = co->armed;
    if (a != 0) {
        panic("callout_set: already armed");
    } else {
        now = ccb[me].ticks;
        d = now + dt;
        __atomic_store_n(&co->deadline, d, __ATOMIC_RELEASE);
        co->fn = fn;
        co->arg = arg;
        __atomic_store_n(&co->cpu, me, __ATOMIC_RELEASE);
        mn = __atomic_load_n(&callout_min[me], __ATOMIC_ACQUIRE);
        if (d < mn) {
            __atomic_store_n(&callout_min[me], d, __ATOMIC_RELEASE);
        }
        cu = __atomic_load_n(&ccb[me].callouts, __ATOMIC_ACQUIRE);
        co->next = cu;
        co->prev = NULL;
        co->armed = 1;
        if (cu != NULL) {
            cu->prev = co;
        }
        __atomic_store_n(&ccb[me].callouts, co, __ATOMIC_RELEASE);
    }
    corelock_release(&callout_lock[me]);
    intr_set(was);
}

bool callout_cancel(struct callout *co)
{
    bool was;
    uint64_t removed;
    uint64_t cc;
    uint64_t again;
    uint64_t a;
    struct callout *pv;
    struct callout *nx;
    struct callout *sc;
    struct callout *rn;
    removed = 0;
    cc = __atomic_load_n(&co->cpu, __ATOMIC_ACQUIRE);
    again = 1;
    while (again == 1) {
        again = 0;
        was = intr_disable();
        corelock_acquire(&callout_lock[cc]);
        a = co->armed;
        if (a != 0) {
            pv = co->prev;
            nx = co->next;
            sc = callout_scan[cc];
            if (sc == co) {
                callout_scan[cc] = nx;
            }
            if (pv == NULL) {
                __atomic_store_n(&ccb[cc].callouts, nx, __ATOMIC_RELEASE);
            } else {
                pv->next = nx;
            }
            if (nx != NULL) {
                nx->prev = pv;
            }
            co->armed = 0;
            removed = 1;
        } else {
            rn = __atomic_load_n(&callout_running[cc], __ATOMIC_ACQUIRE);
            if (rn == co) {
                again = 1;
            }
        }
        corelock_release(&callout_lock[cc]);
        intr_set(was);
    }
    return removed;
}

void callout_run_due(void)
{
    bool was;
    uint64_t me;
    uint64_t st;
    uint64_t more;
    struct callout *cu;
    uint64_t due;
    uint64_t n;
    uint64_t rd;
    uint64_t now;
    uint64_t mn;
    struct callout *rc;
    struct callout *pv;
    struct callout *nx;
    callout_fn_t f;
    void *ar;
    me = cpu_id();
    st = 0;
    more = 1;
    while (more == 1) {
        was = intr_disable();
        corelock_acquire(&callout_lock[me]);
        if (st == 0) {
            cu = __atomic_load_n(&ccb[me].callouts, __ATOMIC_ACQUIRE);
            __atomic_store_n(&callout_min[me], CALLOUT_NEVER, __ATOMIC_RELEASE);
            st = 1;
        } else {
            cu = callout_scan[me];
        }
        due = 0;
        n = 0;
        while (cu != NULL && due == 0 && n < CALLOUT_BATCH) {
            rd = __atomic_load_n(&cu->deadline, __ATOMIC_ACQUIRE);
            now = ccb[me].ticks;
            if (now < rd) {
                mn = __atomic_load_n(&callout_min[me], __ATOMIC_ACQUIRE);
                if (rd < mn) {
                    __atomic_store_n(&callout_min[me], rd, __ATOMIC_RELEASE);
                }
                cu = cu->next;
                n = n + 1;
            } else {
                due = 1;
            }
        }
        if (due == 1) {
            rc = cu;
            pv = rc->prev;
            nx = rc->next;
            callout_scan[me] = nx;
            if (pv == NULL) {
                __atomic_store_n(&ccb[me].callouts, nx, __ATOMIC_RELEASE);
            } else {
                pv->next = nx;
            }
            if (nx != NULL) {
                nx->prev = pv;
            }
            rc->armed = 0;
            (void)__atomic_exchange_n(&callout_running[me], rc, __ATOMIC_ACQ_REL);
            f = rc->fn;
            ar = rc->arg;
            preempt_disable();
        } else {
            callout_scan[me] = cu;
            if (cu == NULL) {
                mn = __atomic_load_n(&callout_min[me], __ATOMIC_ACQUIRE);
                now = ccb[me].ticks;
                if (now < mn) {
                    more = 0;
                } else {
                    st = 0;
                }
            }
        }
        corelock_release(&callout_lock[me]);
        intr_set(was);
        if (due == 1) {
            f(ar);
            (void)__atomic_exchange_n(&callout_running[me], NULL, __ATOMIC_ACQ_REL);
            preempt_enable();
        }
    }
}
