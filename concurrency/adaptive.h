/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The adaptive lock: mutual exclusion above the scheduler core, holder
 * preemptible, waiters spin while the holder runs and block on the
 * lock's turnstile otherwise (concurrency/INVARIANTS.md, "Adaptive
 * lock"; PLAN.md, "Locks", "Wait queues", "Blocking across CPUs").
 * Implemented by adaptive.c, generated from adaptive.lean, which
 * proves mutual exclusion and no lost wakeups, under SC and x86-TSO.
 * Never taken in interrupt context, while masked, or holding a core
 * lock, and only by a thread: the owner word is the holder's id and
 * THREAD_NONE is free, so a caller whose ccb.current is still
 * THREAD_NONE (before the scheduler is up) must not take one. Lock class and rank: registered
 * per instance in concurrency/LOCKORDER. */
#pragma once
#include <stdint.h>
#include "threads/thread.h"

struct turnstile;

struct adaptive {
    struct thread *owner; /* the holder, THREAD_NONE free; CAS to take, exchange to release */
    struct turnstile *ts; /* the active turnstile while any thread is blocked here, else
                             TURNSTILE_NONE; written under the chain lock (turnstile.lean) */
    uint64_t waiters;    /* 1 while a thread may be blocked on the turnstile; set under the
                            chain lock before a blocker's re-test, cleared under it by a
                            waker that found nobody left */
};

#define ADAPTIVE_INIT { THREAD_NONE, 0, 0 }

void adaptive_acquire(struct adaptive *l);
void adaptive_release(struct adaptive *l);
