/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Turnstiles: the sleep queue of a contended adaptive lock
 * (concurrency/INVARIANTS.md, "Turnstile"; PLAN.md, "Wait queues").
 * Every thread owns one, allocated with it (threads/thread_alloc.c,
 * which also recycles it when the thread is reaped). A lock
 * names its active turnstile in l->ts; the first blocker donates its
 * own, later blockers keep theirs, and a woken thread leaves with
 * the next best's, whose own becomes the lock's. The queue is by
 * priority level, first in first out within a level, and the best
 * level is woken first. The functions are concurrency/lendlock2.c's,
 * generated from lendlock2.lean (the lending lock, PEB-1099). The
 * chain lock, SQ_LOCK(b) for the lock's chain b, is held by the
 * callers (the lock's acquire and release) and across the blocker's
 * switch. */
#pragma once
#include <stdint.h>
#include "threads/thread.h"
#include "concurrency/adaptive.h"

struct turnstile {
    struct adaptive *sobj;      /* the lock this turnstile is active for; NULL inactive */
    uint64_t waiters;           /* how many are on the lists below */
    /* A list of blocked threads for each priority level, through
     * t->tsnext and t->tsprev; a lower index is a better level.
     * Guard: the chain lock. */
    struct thread *lhead[LEND_LEVELS];
    struct thread *ltail[LEND_LEVELS];
};

#define TURNSTILE_NONE ((struct turnstile *)0)

/* Chain lock b of l held; the caller lost its re-test of l's owner
 * word under it. Gives back what l lent the caller, enrols the
 * current thread on l's turnstile at its effective level, lends
 * that level along the holders (lend_walk, lendlock2.h), records
 * the chain in ccb.block_lock and blocks; the thread switched to
 * serves the chain lock after publishing BLOCKED. Returns after the
 * wake, chain lock not held. */
void turnstile_block(struct adaptive *l, uint64_t b);

/* Chain lock held. Gives back what l lent the caller (the
 * releaser). Pops the first thread of the best waiting level, hands
 * it a turnstile, lends it the best level still waiting and wakes
 * it. Returns 1 if more threads remain enrolled or l still lends,
 * so that the releaser leaves the lock's waiters word set. */
uint64_t turnstile_wakeone(struct adaptive *l);

/* Blocks taken so far, for the boot harness (threads/thread_alloc.c). */
extern uint64_t turnstile_blocks;
