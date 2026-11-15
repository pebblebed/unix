/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from concurrency/lendlock.lean by `lake build turnstile_gen`.
 * Do not edit. The Lean file holds the program: the turnstile's queue
 * by level, the lending calls and the walk, as the adaptive lock
 * calls them. What is proved of it is said there and in
 * concurrency/INVARIANTS.md, "Priority is lent": the parts, each of
 * its own family's program; the whole is checked on executions. The
 * chain lock is held by the caller (adaptive.c); sched_block and
 * sched_wake are turnstile_prims.h, the record is lend.c.
 */
#include <stdint.h>
#include "concurrency/turnstile.h"
#include "concurrency/turnstile_prims.h"

uint64_t turnstile_best(struct adaptive *l, uint64_t p);
void turnstile_change_pri(struct adaptive *l, struct thread *t, uint64_t p);
void lend_walk(struct adaptive *l, uint64_t p);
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
        h = __atomic_load_n(&tq->head[q], __ATOMIC_ACQUIRE);
        if (h != THREAD_NONE) {
            p = q;
            return p;
        }
        q = q + 1;
    }
    return p;
}

void turnstile_change_pri(struct adaptive *l, struct thread *t, uint64_t p)
{
    struct turnstile *tq;
    uint64_t q;
    struct thread *n;
    struct thread *pv;
    struct thread *tl;
    tq = __atomic_load_n(&l->ts, __ATOMIC_ACQUIRE);
    q = __atomic_load_n(&t->tspri, __ATOMIC_ACQUIRE);
    if (q == p) {
        return;
    }
    n = __atomic_load_n(&t->tsnext, __ATOMIC_ACQUIRE);
    pv = __atomic_load_n(&t->tsprev, __ATOMIC_ACQUIRE);
    if (pv == THREAD_NONE) {
        __atomic_store_n(&tq->head[q], n, __ATOMIC_RELEASE);
    } else {
        __atomic_store_n(&pv->tsnext, n, __ATOMIC_RELEASE);
    }
    if (n == THREAD_NONE) {
        __atomic_store_n(&tq->tail[q], pv, __ATOMIC_RELEASE);
    } else {
        __atomic_store_n(&n->tsprev, pv, __ATOMIC_RELEASE);
    }
    __atomic_store_n(&t->tsnext, THREAD_NONE, __ATOMIC_RELEASE);
    tl = __atomic_load_n(&tq->tail[p], __ATOMIC_ACQUIRE);
    __atomic_store_n(&t->tsprev, tl, __ATOMIC_RELEASE);
    if (tl == THREAD_NONE) {
        __atomic_store_n(&tq->head[p], t, __ATOMIC_RELEASE);
    } else {
        __atomic_store_n(&tl->tsnext, t, __ATOMIC_RELEASE);
    }
    __atomic_store_n(&tq->tail[p], t, __ATOMIC_RELEASE);
    __atomic_store_n(&t->tspri, p, __ATOMIC_RELEASE);
}

void lend_walk(struct adaptive *l, uint64_t p)
{
    uint64_t ok;
    uint64_t ch;
    struct adaptive *x;
    struct thread *o;
    struct adaptive *ts;
    struct thread *t;
    uint64_t e0;
    struct adaptive *l2;
    struct adaptive *ml;
    uint64_t e1;
    uint64_t q;
    x = l;
    while (1) {
        o = __atomic_load_n(&x->owner, __ATOMIC_ACQUIRE);
        if (o == THREAD_NONE) {
            o = __atomic_load_n(&x->inheritor, __ATOMIC_ACQUIRE);
        }
        if (o == THREAD_NONE) {
            if (x != l) {
                ch = adaptive_chain(x);
                corelock_release(SQ_LOCK(ch));
            }
            return;
        }
        p = turnstile_best(x, p);
        ts = x;
        t = o;
        ok = lend_inherit(ts, t, p);
        if (ok == 0) {
            lend_waive(ts);
            t = o;
            ok = lend_inherit(ts, t, p);
        }
        e0 = __atomic_load_n(&o->ts_enrols, __ATOMIC_ACQUIRE);
        l2 = __atomic_load_n(&o->ts_on, __ATOMIC_ACQUIRE);
        if (x != l) {
            ch = adaptive_chain(x);
            corelock_release(SQ_LOCK(ch));
        }
        if (l2 == ADAPTIVE_NONE) {
            return;
        }
        ch = adaptive_chain(l2);
        corelock_acquire(SQ_LOCK(ch));
        ml = __atomic_load_n(&o->ts_on, __ATOMIC_ACQUIRE);
        e1 = __atomic_load_n(&o->ts_enrols, __ATOMIC_ACQUIRE);
        if (e1 != e0 || ml != l2) {
            corelock_release(SQ_LOCK(ch));
            return;
        }
        q = __atomic_load_n(&o->tspri, __ATOMIC_ACQUIRE);
        if (p < q) {
        } else {
            corelock_release(SQ_LOCK(ch));
            return;
        }
        turnstile_change_pri(l2, o, p);
        x = l2;
    }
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
    self = __atomic_load_n(&this_ccb()->current, __ATOMIC_ACQUIRE);
    (void)__atomic_exchange_n(&self->ts_on, l, __ATOMIC_ACQ_REL);
    (void)__atomic_fetch_add(&self->ts_enrols, 1, __ATOMIC_ACQ_REL);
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
    tl = __atomic_load_n(&tq->tail[p], __ATOMIC_ACQUIRE);
    __atomic_store_n(&self->tsprev, tl, __ATOMIC_RELEASE);
    if (tl == THREAD_NONE) {
        __atomic_store_n(&tq->head[p], self, __ATOMIC_RELEASE);
    } else {
        __atomic_store_n(&tl->tsnext, self, __ATOMIC_RELEASE);
    }
    __atomic_store_n(&tq->tail[p], self, __ATOMIC_RELEASE);
    __atomic_store_n(&self->tspri, p, __ATOMIC_RELEASE);
    c = __atomic_load_n(&tq->waiters, __ATOMIC_ACQUIRE);
    __atomic_store_n(&tq->waiters, c + 1, __ATOMIC_RELEASE);
    turnstile_count();
    lend_walk(l, p);
    ch = adaptive_chain(l);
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
    self = __atomic_load_n(&this_ccb()->current, __ATOMIC_ACQUIRE);
    ts = l;
    t = self;
    lend_return(ts, t);
    tq = __atomic_load_n(&l->ts, __ATOMIC_ACQUIRE);
    if (tq == TURNSTILE_NONE) {
        more = 0;
    } else {
        q = 0;
        t = __atomic_load_n(&tq->head[q], __ATOMIC_ACQUIRE);
        while (t == THREAD_NONE) {
            q = q + 1;
            t = __atomic_load_n(&tq->head[q], __ATOMIC_ACQUIRE);
        }
        n = __atomic_load_n(&t->tsnext, __ATOMIC_ACQUIRE);
        pv = __atomic_load_n(&t->tsprev, __ATOMIC_ACQUIRE);
        if (pv == THREAD_NONE) {
            __atomic_store_n(&tq->head[q], n, __ATOMIC_RELEASE);
        } else {
            __atomic_store_n(&pv->tsnext, n, __ATOMIC_RELEASE);
        }
        if (n == THREAD_NONE) {
            __atomic_store_n(&tq->tail[q], pv, __ATOMIC_RELEASE);
        } else {
            __atomic_store_n(&n->tsprev, pv, __ATOMIC_RELEASE);
        }
        (void)__atomic_exchange_n(&t->ts_on, ADAPTIVE_NONE, __ATOMIC_ACQ_REL);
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
                t = __atomic_load_n(&tq->head[q], __ATOMIC_ACQUIRE);
                while (t == THREAD_NONE) {
                    q = q + 1;
                    t = __atomic_load_n(&tq->head[q], __ATOMIC_ACQUIRE);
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
