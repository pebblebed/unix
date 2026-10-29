/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Sleep-queue locks: lock class sleepq, concurrency/LOCKORDER. The one
 * lock held across a context switch (PLAN.md, "Blocking across CPUs";
 * concurrency/INVARIANTS.md, "Sleep queue"). A blocker takes its
 * channel's lock, tests, inserts itself, records the lock's index in
 * ccb.block_lock and calls schedule(SCHED_BLOCK) still holding it; the
 * thread switched to serves the lock's next ticket after publishing
 * BLOCKED (scheduler/loop.lean, finish). The queues themselves are
 * PLAN.md's open "Wait queues" decision; only the locks exist yet. */
#pragma once
#include <stdint.h>
#include "concurrency/corelock.h"

/* Locks are 1..NSLEEPQ; 0 means no lock. Instances are hashed by wait
 * channel and never nested. */
#define NSLEEPQ 16
extern struct corelock sleepq_lock[NSLEEPQ + 1];

static inline struct corelock *SQ_LOCK(uint64_t i) { return &sleepq_lock[i]; }
