/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from concurrency/lend.lean by `lake build lend_gen`.
 * Do not edit. The Lean file holds the lending record, its invariant,
 * and the printer that produced this text. The turnstile's chain lock
 * is held by the caller; lend_changed is lend_prims.h.
 */
#include <stdint.h>
#include "concurrency/lend.h"
#include "concurrency/lend_prims.h"

uint64_t lend_inherit(struct turnstile *ts, struct thread *t, uint64_t p);
void lend_waive(struct turnstile *ts);

uint64_t lend_inherit(struct turnstile *ts, struct thread *t, uint64_t p)
{
    struct thread *i;
    uint64_t ok;
    uint64_t e;
    i = __atomic_load_n(&ts->inheritor, __ATOMIC_ACQUIRE);
    if (i != THREAD_NONE && i != t) {
        ok = 0;
        return ok;
    }
    if (i == THREAD_NONE) {
        (void)__atomic_fetch_add(&t->lent[p], 1, __ATOMIC_ACQ_REL);
        (void)__atomic_exchange_n(&ts->epri, p, __ATOMIC_ACQ_REL);
        (void)__atomic_exchange_n(&ts->inheritor, t, __ATOMIC_ACQ_REL);
    } else {
        e = __atomic_load_n(&ts->epri, __ATOMIC_ACQUIRE);
        if (p < e) {
            (void)__atomic_fetch_add(&t->lent[p], 1, __ATOMIC_ACQ_REL);
            (void)__atomic_exchange_n(&ts->epri, p, __ATOMIC_ACQ_REL);
            (void)__atomic_fetch_add(&t->back[e], 1, __ATOMIC_ACQ_REL);
        }
    }
    lend_changed(t);
    ok = 1;
    return ok;
}

void lend_waive(struct turnstile *ts)
{
    struct thread *i;
    uint64_t e;
    struct thread *t;
    i = __atomic_load_n(&ts->inheritor, __ATOMIC_ACQUIRE);
    if (i == THREAD_NONE) {
        return;
    }
    e = __atomic_load_n(&ts->epri, __ATOMIC_ACQUIRE);
    (void)__atomic_exchange_n(&ts->inheritor, THREAD_NONE, __ATOMIC_ACQ_REL);
    (void)__atomic_fetch_add(&i->back[e], 1, __ATOMIC_ACQ_REL);
    t = i;
    lend_changed(t);
}
