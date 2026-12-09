/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from concurrency/gatelock2.lean by `lake build gatelock2_gen`.
 * Do not edit. The Lean file holds the hand-off lock's statements; its
 * family (concurrency/gatelock2_*.lean, adaptive_gate2.lean) holds
 * what is proved of them, and gatelock2_gen.lean the printer's
 * context that produced this text.
 *
 * The kernel's adaptive lock, its gate word, its turnstile by
 * priority level and the walk that lends, since the hand-off switch
 * (Linear PEB-1144). What is proved of this text, what is assumed
 * and what is only run: concurrency/INVARIANTS.md, "The adaptive
 * lock's contract" and "Priority is lent". The chain locks are the
 * sleep queues' (corelock.c on scheduler/sleepq.h's table);
 * sched_block, sched_wake and turnstile_count are turnstile_prims.h;
 * the lending record is concurrency/lend.c.
 */
#include <stdint.h>
#include "concurrency/gatelock2.h"
#include "concurrency/turnstile_prims.h"

void adaptive_acquire(struct adaptive *l);
void adaptive_release(struct adaptive *l);
uint64_t adaptive_chain(struct adaptive *l);
uint64_t adaptive_chain_of(struct adaptive *l);
uint64_t adaptive_chain_asleep(struct thread *o, struct adaptive *l);
void lend_walk(struct adaptive *l, uint64_t p);
uint64_t turnstile_best(struct adaptive *l, uint64_t p);
void turnstile_change_pri(struct adaptive *l2, struct thread *o, uint64_t p);
void turnstile_block(struct adaptive *l, uint64_t b);
uint64_t turnstile_wakeone(struct adaptive *l, uint64_t hg);

void adaptive_acquire(struct adaptive *l)
{
    uint64_t b;
    struct ccb *me __attribute__((unused));
    struct thread *self;
    uint64_t lo;
    uint64_t sp;
    uint64_t go;
    struct thread *gt;
    uint64_t st;
    struct thread *old;
    me = this_ccb();
    self = thread_self();
    lo = 0;
    sp = 0;
    while (1) {
        go = 0;
        while (go == 0) {
            gt = THREAD_NONE;
            (void)__atomic_compare_exchange_n(&l->gate, &gt, self, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
            if (gt == THREAD_NONE || gt == self) {
                go = 1;
            } else {
                st = __atomic_load_n(&gt->state, __ATOMIC_ACQUIRE);
                if (st == THREAD_RUNNING && lo == 0 && sp < ADAPTIVE_SPIN_MAX) {
                    pause();
                    sp = sp + 1;
                } else {
                    if (sp < ADAPTIVE_SPIN_MAX) {
                    } else {
                        lo = 1;
                    }
                    b = adaptive_chain(l);
                    corelock_acquire(SQ_LOCK(b));
                    (void)__atomic_exchange_n(&l->waiters, 1, __ATOMIC_ACQ_REL);
                    gt = THREAD_NONE;
                    (void)__atomic_compare_exchange_n(&l->gate, &gt, self, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
                    if (gt == THREAD_NONE || gt == self) {
                        corelock_release(SQ_LOCK(b));
                        go = 1;
                    } else {
                        __atomic_store_n(&self->lost, lo, __ATOMIC_RELEASE);
                        turnstile_block(l, b);
                        lo = 1;
                    }
                }
            }
        }
        old = THREAD_NONE;
        (void)__atomic_compare_exchange_n(&l->owner, &old, self, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
        if (old == THREAD_NONE) {
            return;
        }
    }
}

void adaptive_release(struct adaptive *l)
{
    uint64_t b;
    uint64_t more;
    uint64_t hg;
    uint64_t w;
    (void)__atomic_exchange_n(&l->owner, THREAD_NONE, __ATOMIC_ACQ_REL);
    hg = 1;
    w = __atomic_load_n(&l->waiters, __ATOMIC_ACQUIRE);
    if (w == 0) {
        (void)__atomic_exchange_n(&l->gate, THREAD_NONE, __ATOMIC_ACQ_REL);
        hg = 0;
        w = __atomic_load_n(&l->waiters, __ATOMIC_ACQUIRE);
        if (w == 0) {
            return;
        }
    }
    b = adaptive_chain(l);
    corelock_acquire(SQ_LOCK(b));
    more = turnstile_wakeone(l, hg);
    if (more == 0) {
        (void)__atomic_exchange_n(&l->waiters, 0, __ATOMIC_ACQ_REL);
    }
    corelock_release(SQ_LOCK(b));
}

uint64_t adaptive_chain(struct adaptive *l)
{
    struct thread *cs;
    uint64_t kc;
    uint64_t oc __attribute__((unused));
    uint64_t b;
    cs = thread_self();
    (void)__atomic_fetch_add(&cs->ep, 1, __ATOMIC_ACQ_REL);
    kc = __atomic_load_n(&l->cls, __ATOMIC_ACQUIRE);
    __atomic_store_n(&cs->tchain, kc + 1, __ATOMIC_RELEASE);
    oc = kc + 1;
    b = kc + 1;
    return b;
}

uint64_t adaptive_chain_of(struct adaptive *l)
{
    uint64_t kc;
    uint64_t ch;
    kc = __atomic_load_n(&l->cls, __ATOMIC_ACQUIRE);
    ch = kc + 1;
    return ch;
}

uint64_t adaptive_chain_asleep(struct thread *o, struct adaptive *l)
{
    uint64_t sc;
    uint64_t kc;
    uint64_t mc;
    uint64_t ch;
    sc = __atomic_load_n(&o->tchain, __ATOMIC_ACQUIRE);
    kc = __atomic_load_n(&l->cls, __ATOMIC_ACQUIRE);
    mc = kc + 1;
    if (mc < sc && sc < ADAPTIVE_CHAIN_END) {
        ch = sc;
    } else {
        ch = 0;
    }
    return ch;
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
    ch = 0;
    while (1) {
        o = __atomic_load_n(&x->gate, __ATOMIC_ACQUIRE);
        if (o == THREAD_NONE) {
            o = __atomic_load_n(&x->inheritor, __ATOMIC_ACQUIRE);
        }
        if (o == THREAD_NONE) {
            if (ch != 0) {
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
        e0 = __atomic_load_n(&o->ep, __ATOMIC_ACQUIRE);
        l2 = __atomic_load_n(&o->on, __ATOMIC_ACQUIRE);
        if (ch != 0) {
            corelock_release(SQ_LOCK(ch));
        }
        if (l2 == ADAPTIVE_NONE) {
            return;
        }
        ch = adaptive_chain_asleep(o, l);
        if (ch == 0) {
            return;
        }
        corelock_acquire(SQ_LOCK(ch));
        ml = __atomic_load_n(&o->on, __ATOMIC_ACQUIRE);
        e1 = __atomic_load_n(&o->ep, __ATOMIC_ACQUIRE);
        if (e1 != e0 || ml != l2) {
            corelock_release(SQ_LOCK(ch));
            return;
        }
        q = __atomic_load_n(&o->tpri, __ATOMIC_ACQUIRE);
        if (p < q) {
        } else {
            corelock_release(SQ_LOCK(ch));
            return;
        }
        turnstile_change_pri(l2, o, p);
        x = l2;
    }
}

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

uint64_t turnstile_wakeone(struct adaptive *l, uint64_t hg)
{
    uint64_t ok __attribute__((unused));
    struct thread *self;
    struct adaptive *ts;
    struct thread *t;
    struct thread *gt;
    struct turnstile *tw;
    uint64_t more;
    uint64_t p;
    struct turnstile *tq;
    uint64_t q;
    struct thread *n;
    struct thread *pv;
    uint64_t c;
    struct turnstile *m;
    struct thread *wk;
    uint64_t ro;
    struct thread *i;
    self = thread_self();
    ts = l;
    t = self;
    lend_return(ts, t);
    if (hg == 0) {
        gt = THREAD_NONE;
        (void)__atomic_compare_exchange_n(&l->gate, &gt, self, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
        if (gt == THREAD_NONE) {
            hg = 1;
        }
    }
    if (hg == 0) {
        tw = __atomic_load_n(&l->ts, __ATOMIC_ACQUIRE);
        more = 1;
        if (tw == TURNSTILE_NONE) {
        } else {
            p = NPRIO;
            lend_walk(l, p);
        }
    } else {
        tq = __atomic_load_n(&l->ts, __ATOMIC_ACQUIRE);
        if (tq == TURNSTILE_NONE) {
            more = 0;
            if (hg != 0) {
                (void)__atomic_exchange_n(&l->gate, THREAD_NONE, __ATOMIC_ACQ_REL);
            }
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
            if (hg != 0) {
                ro = __atomic_load_n(&t->lost, __ATOMIC_ACQUIRE);
                if (ro != 0) {
                    (void)__atomic_exchange_n(&l->gate, t, __ATOMIC_ACQ_REL);
                } else {
                    (void)__atomic_exchange_n(&l->gate, THREAD_NONE, __ATOMIC_ACQ_REL);
                }
            }
            sched_wake(t);
        }
    }
    i = __atomic_load_n(&ts->inheritor, __ATOMIC_ACQUIRE);
    if (i != THREAD_NONE) {
        more = 1;
    }
    return more;
}
