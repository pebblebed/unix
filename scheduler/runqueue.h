/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The per-CPU run queue under its core lock: a list per priority
 * level, doubly linked, heads and tails indexed by q * NPRIO + p, links
 * and membership words (qof, qlv) in the thread.
 * scheduler/INVARIANTS.md "Run queue", "Conservation". Implemented by
 * runqueue.c, generated from runqueue2.lean, whose proofs
 * (runqueue2_thm.lean, runqueue2_bound.lean, runqueue2_tso.lean) are
 * that a thread is on at most one list, that RUNNABLE means on a list,
 * popped or being moved, that the pop takes the oldest thread at the
 * highest non-empty priority, that a requeue which returns 1 leaves
 * its thread on the list of the level asked, and that every lock
 * section is bounded by SECTION_MAX model steps. */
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
/* Lock held, t on a list of queue q (t->qof == q + 1). Unlink t from
 * its level, wherever in the level it stands. */
void runqueue_remove(uint64_t q, struct thread *t);

/* Take queue q's lock, insert t at level p, make it RUNNABLE. t is
 * WAKING (from a wake-list drain) or RUNNING on this CPU (a yield). q
 * is this CPU's stealable or pinned queue (sched_enqueue_home picks). */
void sched_enqueue(uint64_t q, struct thread *t, uint64_t p);
/* Take queue q's lock, pop its best thread and claim it (RUNNABLE ->
 * RUNNING); THREAD_NONE if empty. q is this CPU's pinned or stealable queue, or
 * another CPU's stealable queue when stealing. */
struct thread *sched_pick(uint64_t q);

/* Move t to level p of the run queue it is on, if it is on one: for a
 * RUNNABLE thread whose effective priority changed (concurrency/
 * INVARIANTS.md, "Priority is lent"). Returns 1 if t now stands at
 * level p of its queue (it was moved, to the tail of the level, or
 * stood there already and keeps its place), 0 if nothing was done:
 * t was on no list (running, blocked, or on its way to a queue, whose
 * enqueue reads its effective priority afresh), or left its queue
 * between the first look and the lock. Called with no rq lock held
 * and at most two sleepq locks, in ascending index (LOCKORDER: rq is
 * innermost). The first look at t->qof is unlocked and any value it
 * returns is right; nothing is written before the second, under the
 * lock. */
uint64_t sched_requeue(struct thread *t, uint64_t p);
