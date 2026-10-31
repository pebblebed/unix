/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The per-CPU run queue under its core lock: a FIFO per priority
 * level, heads and tails indexed by q * NPRIO + p, links in the thread.
 * scheduler/INVARIANTS.md "Run queue", "Conservation". Implemented by
 * runqueue.c, generated from runqueue.lean, which proves that a thread
 * is on at most one FIFO, that RUNNABLE means on a FIFO, that the pop
 * takes the oldest thread at the highest non-empty priority, and that
 * every lock section is bounded by SECTION_MAX model steps. */
#pragma once
#include <stdint.h>
#include "threads/thread.h"
#include "concurrency/corelock.h"
#include "scheduler/ccb.h"

/* Heads, tails and the lock live in ccb[q] (scheduler/ccb.h); the
 * generated code indexes heads and tails by q*NPRIO+p through RQ_HEAD
 * and RQ_TAIL. Lock class rq, concurrency/LOCKORDER. */

/* Lock held. Append t at level p of queue q. */
void runqueue_insert(uint64_t q, struct thread *t, uint64_t p);
/* Lock held. Pop the head of the lowest non-empty level of queue q,
 * or 0. */
struct thread *runqueue_take(uint64_t q);

/* Take queue q's lock, insert t at level p, make it RUNNABLE. t is
 * WAKING (from a wake-list drain) or RUNNING on this CPU (a yield). q
 * is this CPU's stealable or pinned queue (sched_enqueue_home picks). */
void sched_enqueue(uint64_t q, struct thread *t, uint64_t p);
/* Take queue q's lock, pop its best thread and claim it (RUNNABLE ->
 * RUNNING); THREAD_NONE if empty. q is this CPU's pinned or stealable queue, or
 * another CPU's stealable queue when stealing. */
struct thread *sched_pick(uint64_t q);
