/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Turnstiles: the sleep queue of a contended adaptive lock
 * (concurrency/INVARIANTS.md, "Turnstile"; PLAN.md, "Wait queues").
 * Every thread owns one, allocated with it (threads/thread_alloc.c,
 * which also recycles it when the thread is reaped). A lock
 * names its active turnstile in l->ts; the first blocker donates its
 * own, later blockers keep theirs, and a woken thread leaves with
 * the next best's, whose own becomes the lock's. The queue is by
 * priority level, first in first out within a level, and the best
 * level is woken first. The functions are concurrency/gatelock2.c's,
 * generated from gatelock2.lean (the hand-off lock, PEB-1144, whose
 * turnstile is lendlock2.lean's, PEB-1099). The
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

/* Chain lock b of l held; the caller lost its re-take of l's gate
 * word under it, and has stored in its lost word whether it had
 * lost the gate before. Gives back what l lent the caller, enrols the
 * current thread on l's turnstile at its effective level, lends
 * that level along the holders (lend_walk, gatelock2.h), records
 * the chain in ccb.block_lock and blocks; the thread switched to
 * serves the chain lock after publishing BLOCKED. Returns after the
 * wake, chain lock not held. */
void turnstile_block(struct adaptive *l, uint64_t b);

/* Chain lock held; hg: whether the caller (the releaser) still holds
 * l's gate. Gives back what l lent the caller. Without the gate it
 * tries once to take it back; losing that, it pops nobody, lends
 * along the chain from the gate's thread (lend_walk at NPRIO) and
 * returns 1. With the gate: pops the first thread of the best
 * waiting level, hands it a turnstile, lends it the best level
 * still waiting, hands it the gate if it has lost (else frees the
 * gate) and wakes it; no sleeper, it frees the gate. Returns 1 if
 * more threads remain enrolled or l still lends, so that the
 * releaser leaves the lock's waiters word set. */
uint64_t turnstile_wakeone(struct adaptive *l, uint64_t hg);

/* Blocks taken so far, for the boot harness (threads/thread_alloc.c). */
extern uint64_t turnstile_blocks;
