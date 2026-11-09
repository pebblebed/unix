/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Sleep queues (sleepq.h): the locks' storage and the queues on them.
 * Trusted; the queue and the compare-and-block are to be emitted from
 * Lean in the turnstile's shape (PLAN.md, decision 12, owed), and
 * the protocol is stated in scheduler/INVARIANTS.md. Zero-initialised:
 * every lock free and every queue empty, the state the proofs start
 * from.
 *
 * One list per lock, FIFO through thread->chan_next, each thread
 * carrying its channel (thread->wchan) so one list serves every
 * channel hashing to the lock. A thread is on at most one list, the
 * one its sq_idx names; sq_idx is written by exchange under that
 * lock, set before the thread enqueues, cleared by whoever dequeues it
 * and changed by a requeue that moves it, so a kick that reads it and
 * takes the lock it names finds the thread there, or finds it gone
 * and leaves only its mark, or finds it moved and reads again. */
#include <stddef.h>
#include "scheduler/sleepq.h"
#include "scheduler/sched.h"
#include "scheduler/ccb.h"
#include "threads/thread.h"
#include "threads/thread_prims.h"
#include "proc/proc.h"
#include "time/callout.h"
#include "arch/x86_64/hal/intr.h"
#include "arch/x86_64/hal/user.h"
#include "lib/panic.h"

struct corelock sleepq_lock[NSLEEPQ + 1];

/* The heads and tails, index 1..NSLEEPQ, under the lock of the same
 * index. */
static struct thread *sq_head[NSLEEPQ + 1];
static struct thread *sq_tail[NSLEEPQ + 1];

static struct thread *me(void) { return this_ccb()->current; }

uint64_t sleepq_index(struct wchan c)
{
    uint64_t h = (c.a >> 4) * 0x9E3779B97F4A7C15ull + c.b * 0xC2B2AE3D27D4EB4Full;
    return (h >> 40) % NSLEEPQ + 1;
}

void sleepq_acquire(struct wchan c) { corelock_acquire(SQ_LOCK(sleepq_index(c))); }
void sleepq_release(struct wchan c) { corelock_release(SQ_LOCK(sleepq_index(c))); }

/* Under lock i: append t. */
static void enqueue(uint64_t i, struct thread *t)
{
    t->chan_next = THREAD_NONE;
    if (sq_tail[i] == THREAD_NONE)
        sq_head[i] = t;
    else
        sq_tail[i]->chan_next = t;
    sq_tail[i] = t;
}

/* Under lock i: unlink t, which is on the list. */
static void unlink(uint64_t i, struct thread *t)
{
    struct thread **pp = &sq_head[i], *prev = THREAD_NONE;
    while (*pp != t) {
        prev = *pp;
        pp = &(*pp)->chan_next;
    }
    *pp = t->chan_next;
    if (sq_tail[i] == t)
        sq_tail[i] = prev;
    t->chan_next = THREAD_NONE;
}

/* Under lock i: the oldest thread on c after `from`, or THREAD_NONE. */
static struct thread *next_on(uint64_t i, struct wchan c, struct thread *from)
{
    struct thread *t = from == THREAD_NONE ? sq_head[i] : from->chan_next;
    while (t != THREAD_NONE && !wchan_eq(t->wchan, c))
        t = t->chan_next;
    return t;
}

/* Under lock i: take t off the list with the reason and make it
 * runnable. The exchange of sq_idx is the dequeuer's half of the
 * kick protocol. */
static void dequeue_wake(uint64_t i, struct thread *t, uint64_t reason)
{
    unlink(i, t);
    t->sq_mark = reason;
    __atomic_exchange_n(&t->sq_idx, 0, __ATOMIC_ACQ_REL);
    sched_wake(t);                                   /* BLOCKED: it switched holding this lock */
}

static void timer_fn(void *arg)
{
    sleepq_kick((struct thread *)arg, SLEEPQ_TIMEOUT);
}

/* The wait, both forms. word is a kernel word or NULL; uaddr a user
 * word, used when word is NULL and uaddr is not 0. */
static uint64_t wait(struct wchan c, const uint64_t *word, uint64_t uaddr, uint64_t expected, uint64_t ticks,
                     uint64_t flags)
{
    struct thread *t = me();
    uint64_t i = sleepq_index(c);
    t->sq_mark = 0;                                  /* before the callout can fire */
    if (ticks > 0)
        callout_set(&t->sq_timer, ticks, timer_fn, t);
    corelock_acquire(SQ_LOCK(i));
    uint64_t r = 0;
    if (word != NULL) {
        if (*word != expected)
            r = SLEEPQ_AGAIN;
    } else if (uaddr != 0) {
        uint32_t v;
        if (uaccess_copy_in(&v, (const void *)uaddr, sizeof v) != 0)
            r = SLEEPQ_FAULT;
        else if (v != expected)
            r = SLEEPQ_AGAIN;
    }
    if (r == 0) {
        t->wchan = c;
        __atomic_exchange_n(&t->sq_idx, i, __ATOMIC_ACQ_REL);  /* the sleeper's half of the kick protocol */
        uint64_t mark = __atomic_load_n(&t->sq_mark, __ATOMIC_ACQUIRE);
        if (mark != 0 || (!(flags & SLEEPQ_UNINTERRUPTIBLE) && proc_signal_ready())) {
            __atomic_exchange_n(&t->sq_idx, 0, __ATOMIC_ACQ_REL);
            r = mark != 0 ? mark : SLEEPQ_INTR;
        }
    }
    if (r != 0) {
        corelock_release(SQ_LOCK(i));
        if (ticks > 0)
            callout_cancel(&t->sq_timer);
        return r;
    }
    enqueue(i, t);
    __atomic_store_n(&this_ccb()->block_lock, i, __ATOMIC_RELEASE);
    bool was = intr_disable();
    schedule(SCHED_BLOCK);                           /* the lock is served after BLOCKED is published */
    intr_set(was);
    if (ticks > 0)
        callout_cancel(&t->sq_timer);                /* waits for a running function; after it, no kick is in flight */
    return t->sq_mark;
}

uint64_t sleepq_wait(struct wchan c, const uint64_t *word, uint64_t expected, uint64_t ticks, uint64_t flags)
{
    return wait(c, word, 0, expected, ticks, flags);
}

uint64_t sleepq_wait_user(struct wchan c, uint64_t uaddr, uint32_t expected, uint64_t ticks)
{
    return wait(c, NULL, uaddr, expected, ticks, 0);
}

uint64_t sleepq_wake_locked(struct wchan c, uint64_t n)
{
    uint64_t i = sleepq_index(c), woken = 0;
    struct thread *t;
    while (woken < n && (t = next_on(i, c, THREAD_NONE)) != THREAD_NONE) {
        dequeue_wake(i, t, SLEEPQ_WOKEN);
        woken++;
    }
    return woken;
}

uint64_t sleepq_wake(struct wchan c, uint64_t n)
{
    sleepq_acquire(c);
    uint64_t woken = sleepq_wake_locked(c, n);
    sleepq_release(c);
    return woken;
}

uint64_t sleepq_requeue(struct wchan c, struct wchan d, uint64_t nwake, uint64_t nmove)
{
    uint64_t i = sleepq_index(c), j = sleepq_index(d);
    uint64_t lo = i < j ? i : j, hi = i < j ? j : i;
    corelock_acquire(SQ_LOCK(lo));
    if (hi != lo)
        corelock_acquire(SQ_LOCK(hi));
    uint64_t done = sleepq_wake_locked(c, nwake);
    struct thread *t;
    while (nmove > 0 && (t = next_on(i, c, THREAD_NONE)) != THREAD_NONE) {
        if (i != j) {
            unlink(i, t);
            enqueue(j, t);
            __atomic_exchange_n(&t->sq_idx, j, __ATOMIC_ACQ_REL);
        }
        t->wchan = d;
        nmove--;
        done++;
    }
    if (hi != lo)
        corelock_release(SQ_LOCK(hi));
    corelock_release(SQ_LOCK(lo));
    return done;
}

void sleepq_kick(struct thread *t, uint64_t reason)
{
    uint64_t zero = 0;                               /* the kicker's fenced store: the mark, unless a waker's reason is there */
    __atomic_compare_exchange_n(&t->sq_mark, &zero, reason, false, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
    uint64_t i;
    /* Not queued (0): the sleeper tests the mark after its own exchange.
     * Queued on another lock when this one is taken: a requeue moved it
     * between the read and the lock, so read again (Linux's unqueue_me
     * retries the same way); else the mark would wait for a wake on the
     * channel it was moved to. */
    while ((i = __atomic_load_n(&t->sq_idx, __ATOMIC_ACQUIRE)) != 0) {
        corelock_acquire(SQ_LOCK(i));
        if (__atomic_load_n(&t->sq_idx, __ATOMIC_ACQUIRE) == i) {
            unlink(i, t);
            __atomic_exchange_n(&t->sq_idx, 0, __ATOMIC_ACQ_REL);
            sched_wake(t);
            corelock_release(SQ_LOCK(i));
            return;
        }
        corelock_release(SQ_LOCK(i));
    }
}
