/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from concurrency/turnstile.lean by `lake build turnstile_gen`.
 * Do not edit. The Lean file holds the turnstile structure, its
 * invariant, and the printer that produced this text. The chain lock
 * is held by the caller (adaptive.c); sched_block and sched_wake are
 * turnstile_prims.h.
 */
#include <stdint.h>
#include "concurrency/turnstile.h"
#include "concurrency/turnstile_prims.h"

void turnstile_block(struct adaptive *l, uint64_t b);
uint64_t turnstile_wakeone(struct adaptive *l);

void turnstile_block(struct adaptive *l, uint64_t b)
{
    struct thread *self;
    struct turnstile *ts;
    struct thread *h;
    struct thread *tl;
    uint64_t c;
    self = __atomic_load_n(&this_ccb()->current, __ATOMIC_ACQUIRE);
    ts = __atomic_load_n(&l->ts, __ATOMIC_ACQUIRE);
    if (ts == TURNSTILE_NONE) {
        ts = __atomic_load_n(&self->ts, __ATOMIC_ACQUIRE);
        __atomic_store_n(&l->ts, ts, __ATOMIC_RELEASE);
        __atomic_store_n(&ts->sobj, l, __ATOMIC_RELEASE);
    }
    __atomic_store_n(&self->tsnext, THREAD_NONE, __ATOMIC_RELEASE);
    h = __atomic_load_n(&ts->head, __ATOMIC_ACQUIRE);
    if (h == THREAD_NONE) {
        __atomic_store_n(&ts->head, self, __ATOMIC_RELEASE);
    } else {
        tl = __atomic_load_n(&ts->tail, __ATOMIC_ACQUIRE);
        __atomic_store_n(&tl->tsnext, self, __ATOMIC_RELEASE);
    }
    __atomic_store_n(&ts->tail, self, __ATOMIC_RELEASE);
    c = __atomic_load_n(&ts->waiters, __ATOMIC_ACQUIRE);
    __atomic_store_n(&ts->waiters, c + 1, __ATOMIC_RELEASE);
    turnstile_count();
    __atomic_store_n(&this_ccb()->block_lock, b, __ATOMIC_RELEASE);
    sched_block();
}

uint64_t turnstile_wakeone(struct adaptive *l)
{
    struct turnstile *ts;
    uint64_t more;
    struct thread *t;
    struct thread *n;
    uint64_t c;
    struct turnstile *m;
    ts = __atomic_load_n(&l->ts, __ATOMIC_ACQUIRE);
    if (ts == TURNSTILE_NONE) {
        more = 0;
        return more;
    }
    t = __atomic_load_n(&ts->head, __ATOMIC_ACQUIRE);
    n = __atomic_load_n(&t->tsnext, __ATOMIC_ACQUIRE);
    __atomic_store_n(&ts->head, n, __ATOMIC_RELEASE);
    c = __atomic_load_n(&ts->waiters, __ATOMIC_ACQUIRE);
    __atomic_store_n(&ts->waiters, c - 1, __ATOMIC_RELEASE);
    if (n == THREAD_NONE) {
        __atomic_store_n(&ts->tail, THREAD_NONE, __ATOMIC_RELEASE);
        __atomic_store_n(&l->ts, TURNSTILE_NONE, __ATOMIC_RELEASE);
        __atomic_store_n(&ts->sobj, NULL, __ATOMIC_RELEASE);
        more = 0;
    } else {
        m = __atomic_load_n(&n->ts, __ATOMIC_ACQUIRE);
        __atomic_store_n(&t->ts, m, __ATOMIC_RELEASE);
        __atomic_store_n(&n->ts, ts, __ATOMIC_RELEASE);
        more = 1;
    }
    sched_wake(t);
    return more;
}
