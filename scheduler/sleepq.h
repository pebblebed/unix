/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Sleep queues: lock class sleepq, concurrency/LOCKORDER. The one
 * lock held across a context switch (PLAN.md, "Blocking across CPUs";
 * concurrency/INVARIANTS.md, "Sleep queue"). A blocker takes its
 * channel's lock, tests, inserts itself, records the lock's index in
 * ccb.block_lock and calls schedule(SCHED_BLOCK) still holding it; the
 * thread switched to serves the lock's next ticket after publishing
 * BLOCKED (scheduler/loop.lean, finish).
 *
 * The queues (sleepq.c, emitted from scheduler/sleepq.lean; PLAN.md
 * decisions 12 and 15): one doubly linked list per lock of the threads
 * blocked on channels hashing to it, each thread carrying its channel.
 * The proofs (scheduler/sleepq_inv.lean): the lists are well formed and a
 * queued thread's sq_idx names its list; every wake finds its thread
 * BLOCKED; a queued thread whose mark is set has a kick in flight for it;
 * a wait returns a reason, never 0. The wait is the futex's shape
 * for every client: under the lock, a word is compared with the
 * value the caller saw (a kernel word, or a user word read through
 * the non-faulting access site), and the thread blocks only if it
 * is unchanged, so a waker that stores to the word and then takes
 * the lock to wake either finds the sleeper queued or made it see
 * the new value (no lost wakeup, under x86-TSO because the waker's
 * acquire is a read-modify-write that drains its store). A wait ends
 * by a wake on the channel, by its callout (time/callout.c) or by a
 * signal's sender, the last two through sleepq_kick, which sets the
 * thread's mark by a read-modify-write and then looks for it under
 * the lock its sq_idx names, again if a requeue moved it between the
 * read and the lock, and takes it off only if a mark is still set (a
 * later wait cleared it: the kick was for a wait that has ended); the
 * sleeper sets sq_idx by a
 * read-modify-write under the lock and only then tests the marks, so
 * of the two at least one sees the other (the one fenced store-load
 * pair of the design, named in scheduler/INVARIANTS.md). */
#pragma once
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "concurrency/corelock.h"

struct thread;

/* Locks are 1..NSLEEPQ; 0 means no lock. Instances are hashed by wait
 * channel; two are nested only by sleepq_requeue, in index order. */
#define NSLEEPQ 32
extern struct corelock sleepq_lock[NSLEEPQ + 1];

static inline struct corelock *SQ_LOCK(uint64_t i) { return &sleepq_lock[i]; }

/* A wait channel: two words, compared whole. Kernel objects use
 * their address and a small tag; a futex uses the space and the
 * address of its word. */
struct wchan {
    uint64_t a;
    uint64_t b;
};

static inline bool wchan_eq(struct wchan x, struct wchan y) { return x.a == y.a && x.b == y.b; }

/* The channel's lock, 1..NSLEEPQ. Trusted; the proofs use only that it
 * is a function of the channel into the locks. */
static inline uint64_t sleepq_index(struct wchan c)
{
    uint64_t h = (c.a >> 4) * 0x9E3779B97F4A7C15ull + c.b * 0xC2B2AE3D27D4EB4Full;
    return (h >> 40) % NSLEEPQ + 1;
}

/* How a wait ended. */
#define SLEEPQ_WOKEN   1               /* sleepq_wake or sleepq_requeue's wake share */
#define SLEEPQ_TIMEOUT 2               /* the callout fired first */
#define SLEEPQ_INTR    3               /* a signal is pending for the thread */
#define SLEEPQ_AGAIN   4               /* the word was not the expected value: not queued */
#define SLEEPQ_FAULT   5               /* the user word could not be read: not queued */

#define SLEEPQ_UNINTERRUPTIBLE 1       /* flags: a pending signal does not end or refuse the wait
                                          (a kick still wakes it, and the caller tests again); the
                                          one flag, so flags is 0 or this */

/* Block the calling thread on c until woken, timed out (ticks > 0:
 * at least that many ticks, 0: no timeout) or, unless flags say
 * otherwise, interrupted by a pending signal. If word
 * is not NULL it is a kernel word compared with expected under the
 * lock, SLEEPQ_AGAIN if it differs; sleepq_wait_user compares the
 * 32-bit user word at uaddr instead, read through the non-faulting
 * site with the thread's space installed, SLEEPQ_FAULT if it is not
 * readable. Thread context, no lock held. */
struct futex_check {
    const uint64_t *edits;
    uint64_t saved;
    bool stale;
};

struct futex_batch {
    struct futex_check check;
    uint64_t addr;
    uint32_t expected;
    struct space **drops;
    unsigned count;
};

uint64_t sleepq_wait_any(struct wchan c, const uint64_t *word, uint64_t uaddr, uint64_t expected, uint64_t ticks,
                         uint64_t flags, struct futex_check *check);
static inline uint64_t sleepq_wait(struct wchan c, const uint64_t *word, uint64_t expected, uint64_t ticks,
                                   uint64_t flags)
{
    return sleepq_wait_any(c, word, 0, expected, ticks, flags, NULL);
}
static inline uint64_t sleepq_wait_user(struct wchan c, uint64_t uaddr, uint32_t expected, uint64_t ticks, struct futex_check *check)
{
    return sleepq_wait_any(c, NULL, uaddr, expected, ticks, 0, check);
}

/* Wake up to n threads blocked on c, oldest first; the number woken.
 * Any context but a stub; no sleepq lock held. */
uint64_t sleepq_wake_mask(struct wchan c, uint64_t n, uint32_t mask);
static inline uint64_t sleepq_wake(struct wchan c, uint64_t n)
{
    return sleepq_wake_mask(c, n, 0);
}

/* The locked forms for a caller that must change a kernel word and
 * wake under one section: take c's lock, store, wake, release. */
void sleepq_acquire(struct wchan c);
void sleepq_release(struct wchan c);
uint64_t sleepq_wake_mask_locked(struct wchan c, uint64_t n, uint32_t mask);
static inline uint64_t sleepq_wake_locked(struct wchan c, uint64_t n)
{
    return sleepq_wake_mask_locked(c, n, 0);
}

/* Wake up to nwake threads blocked on c and move up to nmove more to
 * d (they wake on d from now on); the count woken plus moved. Both
 * locks are taken, in index order. For c == d, count up to nmove sleepers
 * left on c after the wakes, leaving their waits and marks in place.
 * On a move between channels a thread whose mark is set (a
 * timeout's or a signal's kick is in flight for it) is not moved: its
 * wait is ended there with the mark it has, and it counts as one of
 * the moved (PLAN.md, X12a (ii)). */
uint64_t sleepq_requeue(struct wchan c, struct wchan d, uint64_t nwake, uint64_t nmove, struct futex_batch *batch);

/* End t's wait, if it is in one, with reason SLEEPQ_TIMEOUT or
 * SLEEPQ_INTR: the mark is set first, then t is unqueued and woken
 * if it is found queued. From a callout's function (on the timer
 * thread, unmasked, outside the callout lock) or from a signal's
 * sender. Its loop goes round only when the thread's index changed
 * between its read and its lock: at most twice while the mark stays
 * set, a requeue leaving a marked thread where it is. */
void sleepq_kick(struct thread *t, uint64_t reason);
