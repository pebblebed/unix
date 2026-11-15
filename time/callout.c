/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from time/callout.lean by `lake build callout_gen`. Do
 * not edit. The Lean files hold the callouts' operations, the proofs
 * (time/callout_thm.lean: fn_due, fn_alone, run_named, listed,
 * cancel_sync, cancel_round, set_fresh, set_unarmed, lock_exclusive;
 * time/callout_tso.lean: the same under x86-TSO) and the printer that
 * produced this text. The lock calls are concurrency/corelock.c
 * inlined in the proofs; the mask, the panic and a callout's function
 * are the model's primitives (time/callout_prims.h), time/callout.lean
 * says how. A function is called after its list's lock is released
 * and the mask restored; callout_running[cpu] names its callout from
 * the pop to past the call, and callout_cancel goes round while that
 * word names its callout. The tick stub's unlocked question, the
 * timer thread, callout_running's storage and sleep_ticks are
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
    struct callout *pv;
    struct callout *cu;
    uint64_t go;
    uint64_t cd;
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
        co->armed = 1;
        pv = NULL;
        cu = __atomic_load_n(&ccb[me].callouts, __ATOMIC_ACQUIRE);
        go = 1;
        while (cu != NULL && go == 1) {
            cd = __atomic_load_n(&cu->deadline, __ATOMIC_ACQUIRE);
            if (d < cd) {
                go = 0;
            } else {
                pv = cu;
                cu = cu->next;
            }
        }
        co->next = cu;
        if (pv == NULL) {
            __atomic_store_n(&ccb[me].callouts, co, __ATOMIC_RELEASE);
        } else {
            pv->next = co;
        }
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
    struct callout *cu;
    uint64_t go;
    struct callout *nx;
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
            pv = NULL;
            cu = __atomic_load_n(&ccb[cc].callouts, __ATOMIC_ACQUIRE);
            go = 1;
            while (cu != NULL && go == 1) {
                if (cu == co) {
                    nx = co->next;
                    if (pv == NULL) {
                        __atomic_store_n(&ccb[cc].callouts, nx, __ATOMIC_RELEASE);
                    } else {
                        pv->next = nx;
                    }
                    co->armed = 0;
                    removed = 1;
                    go = 0;
                } else {
                    pv = cu;
                    cu = cu->next;
                }
            }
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
    uint64_t more;
    struct callout *rc;
    uint64_t due;
    uint64_t rd;
    uint64_t now;
    struct callout *nx;
    callout_fn_t f;
    void *ar;
    me = cpu_id();
    more = 1;
    while (more == 1) {
        was = intr_disable();
        corelock_acquire(&callout_lock[me]);
        rc = __atomic_load_n(&ccb[me].callouts, __ATOMIC_ACQUIRE);
        due = 0;
        if (rc != NULL) {
            rd = __atomic_load_n(&rc->deadline, __ATOMIC_ACQUIRE);
            now = ccb[me].ticks;
            if (now < rd) {
            } else {
                due = 1;
            }
        }
        if (due == 1) {
            nx = rc->next;
            __atomic_store_n(&ccb[me].callouts, nx, __ATOMIC_RELEASE);
            rc->armed = 0;
            (void)__atomic_exchange_n(&callout_running[me], rc, __ATOMIC_ACQ_REL);
            f = rc->fn;
            ar = rc->arg;
            preempt_disable();
        } else {
            more = 0;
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
