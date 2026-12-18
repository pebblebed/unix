/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from scheduler/sleepq.lean. Do not edit. The Lean files
 * hold the sleep queues' operations, the proofs and the printer that
 * produced this text. The proofs are of the program that calls the
 * bodies printed here, sleepq_requeue's included, the move share by
 * the channel key (scheduler/sleepq_inv.lean: lists_ok, wake_blocked,
 * kick_in_flight, wait_reason, requeue_moves_unmarked, lock_excl;
 * sleepq_count.lean: count_moved, what a requeue to the same
 * channel adds to its answer is the number of threads on the held
 * lock's list whose channel is that one, capped at nmove). The
 * lock calls are concurrency/corelock.c inlined in the proofs; the
 * channel hash (sleepq.h), sched_wake and the block (sleepq_prims.h),
 * the callout and the user access are the model's abstractions,
 * scheduler/sleepq.lean says how.
 */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "scheduler/sleepq.h"
#include "scheduler/sleepq_prims.h"
#include "concurrency/corelock.h"

static void enqueue(uint64_t eq, struct thread *et);
static void unlink(uint64_t uq, struct thread *ut);
static struct thread * next_on(uint64_t nq, struct wchan c, uint32_t mask);
static void dequeue_wake(uint64_t dq, struct thread *dt, uint64_t reason);
static uint64_t sleepq_sample(uint32_t *value, uint64_t addr, struct futex_check *check);
uint64_t sleepq_wait_any(struct wchan c, const uint64_t *word, uint64_t uaddr, uint64_t expected, uint64_t ticks,
                         uint64_t flags, struct futex_check *check);
uint64_t sleepq_wake_mask_locked(struct wchan c, uint64_t n, uint32_t mask);
void sleepq_acquire(struct wchan c);
void sleepq_release(struct wchan c);
uint64_t sleepq_wake_mask(struct wchan c, uint64_t n, uint32_t mask);
uint64_t sleepq_requeue(struct wchan c, struct wchan d, uint64_t nwake, uint64_t nmove, struct futex_batch *batch);
void sleepq_kick(struct thread *kt, uint64_t kr);

static void enqueue(uint64_t eq, struct thread *et)
{
    struct thread *tl;
    et->chan_next = THREAD_NONE;
    tl = sq_tail[eq];
    et->chan_prev = tl;
    if (tl == THREAD_NONE) {
        sq_head[eq] = et;
    } else {
        tl->chan_next = et;
    }
    sq_tail[eq] = et;
}

static void unlink(uint64_t uq, struct thread *ut)
{
    struct thread *p;
    struct thread *nx;
    p = ut->chan_prev;
    nx = ut->chan_next;
    if (p == THREAD_NONE) {
        sq_head[uq] = nx;
    } else {
        p->chan_next = nx;
    }
    if (nx == THREAD_NONE) {
        sq_tail[uq] = p;
    } else {
        nx->chan_prev = p;
    }
    ut->chan_next = THREAD_NONE;
    ut->chan_prev = THREAD_NONE;
}

static struct thread * next_on(uint64_t nq, struct wchan c, uint32_t mask)
{
    uint64_t eligible;
    struct thread *nc;
    uint64_t wa;
    uint64_t wb;
    nc = sq_head[nq];
    while (nc != THREAD_NONE) {
        wa = nc->wchan.a;
        wb = nc->wchan.b;
        eligible = mask == 0 || (nc->futex_bitset & mask) != 0;
        if (wa == c.a && wb == c.b && eligible != 0) {
            return nc;
        } else {
            nc = nc->chan_next;
        }
    }
    return nc;
}

static void dequeue_wake(uint64_t dq, struct thread *dt, uint64_t reason)
{
    unlink(dq, dt);
    __atomic_store_n(&dt->sq_mark, reason, __ATOMIC_RELEASE);
    (void)__atomic_exchange_n(&dt->sq_idx, 0, __ATOMIC_ACQ_REL);
    sched_wake(dt);
}

static uint64_t sleepq_sample(uint32_t *value, uint64_t addr, struct futex_check *check)
{
    uint64_t left;
    uint64_t changed;
    __atomic_thread_fence(__ATOMIC_SEQ_CST);
    left = uaccess_copy_in(value, (const void *)addr, sizeof *value);
    __atomic_thread_fence(__ATOMIC_SEQ_CST);
    changed = sleepq_stale(check);
    if (changed != 0) {
        left = 1;
    }
    return left;
}

uint64_t sleepq_wait_any(struct wchan c, const uint64_t *word, uint64_t uaddr, uint64_t expected, uint64_t ticks,
                         uint64_t flags, struct futex_check *check)
{
    uint64_t i;
    uint64_t fault;
    uint32_t uv;
    struct thread *t;
    uint64_t r;
    uint64_t kv;
    uint64_t mark;
    uint64_t sig;
    t = thread_self();
    i = sleepq_index(c);
    __atomic_store_n(&t->sq_mark, 0, __ATOMIC_RELEASE);
    if (0 < ticks) {
        callout_set(&t->sq_timer, ticks, sleepq_timer_fn, t);
    }
    corelock_acquire(SQ_LOCK(i));
    r = 0;
    if (word != NULL) {
        kv = __atomic_load_n(&word[0], __ATOMIC_ACQUIRE);
        if (kv != expected) {
            r = SLEEPQ_AGAIN;
        }
    } else {
        if (uaddr != 0) {
            fault = sleepq_sample(&uv, uaddr, check);
            if (fault != 0) {
                r = SLEEPQ_FAULT;
            } else {
                if (uv != expected) {
                    r = SLEEPQ_AGAIN;
                }
            }
        }
    }
    if (r == 0) {
        t->wchan.a = c.a;
        t->wchan.b = c.b;
        (void)__atomic_exchange_n(&t->sq_idx, i, __ATOMIC_ACQ_REL);
        mark = __atomic_load_n(&t->sq_mark, __ATOMIC_ACQUIRE);
        sig = 0;
        if (mark == 0 && flags == 0) {
            sig = proc_signal_ready();
        }
        if (mark != 0 || sig != 0) {
            (void)__atomic_exchange_n(&t->sq_idx, 0, __ATOMIC_ACQ_REL);
            if (mark != 0) {
                r = mark;
            } else {
                r = SLEEPQ_INTR;
            }
        }
    }
    if (r != 0) {
        corelock_release(SQ_LOCK(i));
        if (0 < ticks) {
            callout_cancel(&t->sq_timer);
        }
        return r;
    }
    enqueue(i, t);
    __atomic_store_n(&this_ccb()->block_lock, i, __ATOMIC_RELEASE);
    sleepq_block();
    if (0 < ticks) {
        callout_cancel(&t->sq_timer);
    }
    r = __atomic_load_n(&t->sq_mark, __ATOMIC_ACQUIRE);
    return r;
}

uint64_t sleepq_wake_mask_locked(struct wchan c, uint64_t n, uint32_t mask)
{
    uint64_t i;
    uint64_t woken;
    uint64_t more;
    struct thread *nc;
    i = sleepq_index(c);
    woken = 0;
    more = 1;
    while (more != 0) {
        nc = THREAD_NONE;
        if (woken < n) {
            nc = next_on(i, c, mask);
        }
        if (nc != THREAD_NONE) {
            dequeue_wake(i, nc, SLEEPQ_WOKEN);
            woken = woken + 1;
        } else {
            more = 0;
        }
    }
    return woken;
}

void sleepq_acquire(struct wchan c)
{
    uint64_t i;
    i = sleepq_index(c);
    corelock_acquire(SQ_LOCK(i));
}

void sleepq_release(struct wchan c)
{
    uint64_t i;
    i = sleepq_index(c);
    corelock_release(SQ_LOCK(i));
}

uint64_t sleepq_wake_mask(struct wchan c, uint64_t n, uint32_t mask)
{
    uint64_t woken;
    sleepq_acquire(c);
    woken = sleepq_wake_mask_locked(c, n, mask);
    sleepq_release(c);
    return woken;
}

uint64_t sleepq_requeue(struct wchan c, struct wchan d, uint64_t nwake, uint64_t nmove, struct futex_batch *batch)
{
    uint64_t done;
    uint64_t i;
    uint64_t j;
    uint64_t lo;
    uint64_t hi;
    struct thread *nc;
    uint64_t moved;
    uint64_t wa;
    uint64_t wb;
    uint64_t more;
    uint64_t mk;
    i = sleepq_index(c);
    j = sleepq_index(d);
    if (i < j) {
        lo = i;
        hi = j;
    } else {
        lo = j;
        hi = i;
    }
    corelock_acquire(SQ_LOCK(lo));
    if (hi != lo) {
        corelock_acquire(SQ_LOCK(hi));
    }
    done = sleepq_compare(batch);
    if (done == 0) {
        done = sleepq_wake_mask_locked(c, nwake, 0);
        if (c.a == d.a && c.b == d.b) {
            nc = sq_head[i];
            moved = 0;
            while (nc != THREAD_NONE && moved < nmove) {
                wa = nc->wchan.a;
                wb = nc->wchan.b;
                if (wa == c.a && wb == c.b) {
                    moved = moved + 1;
                }
                nc = nc->chan_next;
            }
            done = done + moved;
        } else {
            more = 1;
            while (more != 0) {
                nc = THREAD_NONE;
                if (0 < nmove) {
                    nc = next_on(i, c, 0);
                }
                if (nc != THREAD_NONE) {
                    __atomic_thread_fence(__ATOMIC_SEQ_CST);
                    mk = __atomic_load_n(&nc->sq_mark, __ATOMIC_ACQUIRE);
                    if (mk != 0) {
                        dequeue_wake(i, nc, mk);
                    } else {
                        if (i != j) {
                            unlink(i, nc);
                            enqueue(j, nc);
                            (void)__atomic_exchange_n(&nc->sq_idx, j, __ATOMIC_ACQ_REL);
                        }
                        sleepq_move_key(nc, d, batch);
                        nc->wchan.b = d.b;
                    }
                    nmove = nmove - 1;
                    done = done + 1;
                } else {
                    more = 0;
                }
            }
        }
    }
    if (hi != lo) {
        corelock_release(SQ_LOCK(hi));
    }
    corelock_release(SQ_LOCK(lo));
    return done;
}

void sleepq_kick(struct thread *kt, uint64_t kr)
{
    uint64_t old;
    uint64_t i;
    uint64_t i2;
    uint64_t mk;
    old = 0;
    (void)__atomic_compare_exchange_n(&kt->sq_mark, &old, kr, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
    i = __atomic_load_n(&kt->sq_idx, __ATOMIC_ACQUIRE);
    while (i != 0) {
        corelock_acquire(SQ_LOCK(i));
        i2 = __atomic_load_n(&kt->sq_idx, __ATOMIC_ACQUIRE);
        if (i2 == i) {
            mk = __atomic_load_n(&kt->sq_mark, __ATOMIC_ACQUIRE);
            if (mk != 0) {
                unlink(i, kt);
                (void)__atomic_exchange_n(&kt->sq_idx, 0, __ATOMIC_ACQ_REL);
                sched_wake(kt);
            }
            corelock_release(SQ_LOCK(i));
            return;
        }
        corelock_release(SQ_LOCK(i));
        i = __atomic_load_n(&kt->sq_idx, __ATOMIC_ACQUIRE);
    }
}
