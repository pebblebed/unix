/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Turnstiles: the sleep queue of a contended adaptive lock
 * (concurrency/INVARIANTS.md, "Turnstile", "Priority is lent";
 * PLAN.md, "Wait queues", "Lending"). Every thread owns one,
 * allocated with it (threads/thread_alloc.c, which also recycles it
 * when the thread is reaped). A lock names its active turnstile in
 * l->ts; the first blocker donates its own, later blockers keep
 * theirs, and a woken thread whose turnstile the lock is using
 * leaves with the best remaining sleeper's, whose own becomes the
 * lock's. The queue is by priority level, first in first out within
 * a level; a wake takes the head of the best level. turnstile.c is
 * generated from lendlock.lean (PLAN.md, "G8"); the queue's
 * invariant is turnstile2*.lean's, of that family's program. The
 * chain lock, SQ_LOCK(adaptive_chain(l)), is held by the callers
 * (adaptive.c) and across the blocker's switch. */
#pragma once
#include <stdint.h>
#include "threads/thread.h"
#include "concurrency/adaptive.h"

struct turnstile {
    struct adaptive *sobj;      /* the lock this turnstile is active for; NULL inactive */
    /* A FIFO for each level, through t->tsnext and t->tsprev; a
     * thread on one has its level in t->tspri. Level 0 is the best. */
    struct thread *head[LEND_LEVELS], *tail[LEND_LEVELS];
    uint64_t waiters;           /* how many are queued, all levels */
};

#define TURNSTILE_NONE ((struct turnstile *)0)

/* Chain lock held, preemption off, interrupts on. Enrol the current
 * thread on l: name the lock in ts_on, count the enrolment, give
 * back what l lends it (lend_return), read its effective priority
 * (lend_epri), queue at that level, lend it down the chain of owners
 * (lend_walk), record the chain in ccb.block_lock and block; the
 * thread switched to serves the chain lock after publishing BLOCKED.
 * Returns after the wake, chain lock not held, preemption count 0.
 * b is the chain as the caller computed it; it is computed again
 * here and b reused for the base priority. */
void turnstile_block(struct adaptive *l, uint64_t b);

/* Chain lock held. The caller gives back what l lends it; then pop
 * the best sleeper of l, the oldest at its level, hand it a
 * turnstile, lend it the best level left if sleepers remain, and
 * wake it (it is BLOCKED: adaptive.lean, wake_finds_blocked).
 * Returns 1 if more threads remain enrolled or l's record still
 * lends, so that the caller leaves the lock's flag set and the
 * thread lent to gives back in its own release. */
uint64_t turnstile_wakeone(struct adaptive *l);

/* Chain lock of l held. The best waiting level of l if it is better
 * (lower) than p, else p. */
uint64_t turnstile_best(struct adaptive *l, uint64_t p);

/* Chain lock of l held; t asleep on l. Move t to the back of level
 * p; nothing if it is queued there already. */
void turnstile_change_pri(struct adaptive *l, struct thread *t, uint64_t p);

/* Chain lock of l held; the caller enrolled on l and queued at level p.
 * Lend p, or l's best waiting level if that is better, to l's owner
 * (to the thread l's record lends to, if l is free); if that thread
 * is itself asleep on a lock, raise it there and go on from that
 * lock, hand over hand in ascending chain index, holding at most one
 * chain lock beside l's. Returns with l's chain lock held and no
 * other. */
void lend_walk(struct adaptive *l, uint64_t p);

/* Blocks taken so far, for the boot harness (threads/thread_alloc.c). */
extern uint64_t turnstile_blocks;
