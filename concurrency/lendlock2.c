/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from concurrency/lendlock2.lean by `lake build lendlock2_gen`.
 * Do not edit. The Lean file holds the lending lock's statements; its
 * family (concurrency/lendlock2_*.lean, adaptive_lending.lean) holds
 * what is proved of them, and lendlock2_gen.lean the printer's
 * context that produced this text.
 *
 * BUILT AND NOT LINKED until the lending switch (Linear PEB-1099):
 * every build compiles this file under the kernel's flags, and the
 * kernel links concurrency/turnstile.c, whose two functions' names
 * are here. The chain lock is held by the caller; sched_block,
 * sched_wake and turnstile_count are turnstile_prims.h; the lending
 * record is concurrency/lend.c.
 */
#include <stdint.h>
#include "concurrency/lendlock2.h"
#include "concurrency/turnstile_prims.h"

uint64_t turnstile_best(struct adaptive *l, uint64_t p);
void turnstile_change_pri(struct adaptive *l2, struct thread *o, uint64_t p);
void turnstile_block(struct adaptive *l, uint64_t b);
uint64_t turnstile_wakeone(struct adaptive *l);

uint64_t turnstile_best(struct adaptive *l, uint64_t p)
{
    struct turnstile *tq;
    uint64_t q;
    struct thread *h;
    tq = __atomic_load_n(&l->ts, __ATOMIC_ACQUIRE);
    if (tq == TURNSTILE_NONE) {
        return p;
    }
    q = 0;
    while (q < p) {
        h = __atomic_load_n(&tq->lhead[q], __ATOMIC_ACQUIRE);
        if (h != THREAD_NONE) {
            p = q;
            return p;
        }
        q = q + 1;
    }
    return p;
}

void turnstile_change_pri(struct adaptive *l2, struct thread *o, uint64_t p)
{
    struct turnstile *tq;
    uint64_t q;
    struct thread *n;
    struct thread *pv;
    struct thread *tl;
    tq = __atomic_load_n(&l2->ts, __ATOMIC_ACQUIRE);
    q = __atomic_load_n(&o->tpri, __ATOMIC_ACQUIRE);
    if (q == p) {
        return;
    }
    n = __atomic_load_n(&o->tsnext, __ATOMIC_ACQUIRE);
    pv = __atomic_load_n(&o->tsprev, __ATOMIC_ACQUIRE);
    if (pv == THREAD_NONE) {
        __atomic_store_n(&tq->lhead[q], n, __ATOMIC_RELEASE);
    } else {
        __atomic_store_n(&pv->tsnext, n, __ATOMIC_RELEASE);
    }
    if (n == THREAD_NONE) {
        __atomic_store_n(&tq->ltail[q], pv, __ATOMIC_RELEASE);
    } else {
        __atomic_store_n(&n->tsprev, pv, __ATOMIC_RELEASE);
    }
    __atomic_store_n(&o->tsnext, THREAD_NONE, __ATOMIC_RELEASE);
    tl = __atomic_load_n(&tq->ltail[p], __ATOMIC_ACQUIRE);
    __atomic_store_n(&o->tsprev, tl, __ATOMIC_RELEASE);
    if (tl == THREAD_NONE) {
        __atomic_store_n(&tq->lhead[p], o, __ATOMIC_RELEASE);
    } else {
        __atomic_store_n(&tl->tsnext, o, __ATOMIC_RELEASE);
    }
    __atomic_store_n(&tq->ltail[p], o, __ATOMIC_RELEASE);
    __atomic_store_n(&o->tpri, p, __ATOMIC_RELEASE);
}

void turnstile_block(struct adaptive *l, uint64_t b)
{
    uint64_t r;
    uint64_t ch;
    struct thread *self;
    struct adaptive *ts;
    struct thread *t;
    uint64_t p;
    struct turnstile *tq;
    struct thread *tl;
    uint64_t c;
    self = thread_self();
    (void)__atomic_exchange_n(&self->on, l, __ATOMIC_ACQ_REL);
    (void)__atomic_fetch_add(&self->ep, 1, __ATOMIC_ACQ_REL);
    ts = l;
    t = self;
    lend_return(ts, t);
    b = __atomic_load_n(&self->prio, __ATOMIC_ACQUIRE);
    r = lend_epri(t, b);
    p = r;
    tq = __atomic_load_n(&l->ts, __ATOMIC_ACQUIRE);
    if (tq == TURNSTILE_NONE) {
        tq = __atomic_load_n(&self->ts, __ATOMIC_ACQUIRE);
        __atomic_store_n(&l->ts, tq, __ATOMIC_RELEASE);
        __atomic_store_n(&tq->sobj, l, __ATOMIC_RELEASE);
    }
    __atomic_store_n(&self->tsnext, THREAD_NONE, __ATOMIC_RELEASE);
    tl = __atomic_load_n(&tq->ltail[p], __ATOMIC_ACQUIRE);
    __atomic_store_n(&self->tsprev, tl, __ATOMIC_RELEASE);
    if (tl == THREAD_NONE) {
        __atomic_store_n(&tq->lhead[p], self, __ATOMIC_RELEASE);
    } else {
        __atomic_store_n(&tl->tsnext, self, __ATOMIC_RELEASE);
    }
    __atomic_store_n(&tq->ltail[p], self, __ATOMIC_RELEASE);
    __atomic_store_n(&self->tpri, p, __ATOMIC_RELEASE);
    c = __atomic_load_n(&tq->waiters, __ATOMIC_ACQUIRE);
    __atomic_store_n(&tq->waiters, c + 1, __ATOMIC_RELEASE);
    turnstile_count();
    lend_walk(l, p);
    ch = adaptive_chain_of(l);
    __atomic_store_n(&this_ccb()->block_lock, ch, __ATOMIC_RELEASE);
    sched_block();
}

uint64_t turnstile_wakeone(struct adaptive *l)
{
    uint64_t ok __attribute__((unused));
    struct thread *self;
    struct adaptive *ts;
    struct thread *t;
    struct turnstile *tq;
    uint64_t more;
    uint64_t q;
    struct thread *n;
    struct thread *pv;
    uint64_t c;
    struct turnstile *m;
    struct thread *wk;
    uint64_t p;
    struct thread *i;
    self = thread_self();
    ts = l;
    t = self;
    lend_return(ts, t);
    tq = __atomic_load_n(&l->ts, __ATOMIC_ACQUIRE);
    if (tq == TURNSTILE_NONE) {
        more = 0;
    } else {
        q = 0;
        t = __atomic_load_n(&tq->lhead[q], __ATOMIC_ACQUIRE);
        while (t == THREAD_NONE) {
            q = q + 1;
            t = __atomic_load_n(&tq->lhead[q], __ATOMIC_ACQUIRE);
        }
        n = __atomic_load_n(&t->tsnext, __ATOMIC_ACQUIRE);
        pv = __atomic_load_n(&t->tsprev, __ATOMIC_ACQUIRE);
        if (pv == THREAD_NONE) {
            __atomic_store_n(&tq->lhead[q], n, __ATOMIC_RELEASE);
        } else {
            __atomic_store_n(&pv->tsnext, n, __ATOMIC_RELEASE);
        }
        if (n == THREAD_NONE) {
            __atomic_store_n(&tq->ltail[q], pv, __ATOMIC_RELEASE);
        } else {
            __atomic_store_n(&n->tsprev, pv, __ATOMIC_RELEASE);
        }
        (void)__atomic_exchange_n(&t->on, ADAPTIVE_NONE, __ATOMIC_ACQ_REL);
        c = __atomic_load_n(&tq->waiters, __ATOMIC_ACQUIRE);
        __atomic_store_n(&tq->waiters, c - 1, __ATOMIC_RELEASE);
        if (c == 1) {
            __atomic_store_n(&l->ts, TURNSTILE_NONE, __ATOMIC_RELEASE);
            __atomic_store_n(&tq->sobj, NULL, __ATOMIC_RELEASE);
            more = 0;
        } else {
            m = __atomic_load_n(&t->ts, __ATOMIC_ACQUIRE);
            if (m == tq) {
                wk = t;
                t = __atomic_load_n(&tq->lhead[q], __ATOMIC_ACQUIRE);
                while (t == THREAD_NONE) {
                    q = q + 1;
                    t = __atomic_load_n(&tq->lhead[q], __ATOMIC_ACQUIRE);
                }
                m = __atomic_load_n(&t->ts, __ATOMIC_ACQUIRE);
                __atomic_store_n(&wk->ts, m, __ATOMIC_RELEASE);
                __atomic_store_n(&t->ts, tq, __ATOMIC_RELEASE);
                t = wk;
            }
            more = 1;
            p = NPRIO;
            p = turnstile_best(l, p);
            if (p < NPRIO) {
                ok = lend_inherit(ts, t, p);
            }
        }
        sched_wake(t);
    }
    i = __atomic_load_n(&ts->inheritor, __ATOMIC_ACQUIRE);
    if (i != THREAD_NONE) {
        more = 1;
    }
    return more;
}
