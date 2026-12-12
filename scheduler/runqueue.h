/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The per-CPU run queue under its core lock: a list per priority
 * level, doubly linked, heads and tails indexed by q * NPRIO + p, links
 * and membership words (qof, qlv) in the thread.
 * scheduler/INVARIANTS.md "Run queue", "Conservation". All of it is
 * runqueue3.c's, generated from runqueue3.lean: the pop and the pick,
 * limited by level since Linear PEB-726, and the enqueue and the
 * requeue below. Its proofs (runqueue3_thm.lean, runqueue3_bound.lean,
 * runqueue3_tso.lean) are that a thread is on at most one list, that
 * RUNNABLE means on a list, popped or being moved, and that every
 * lock section is bounded; that the pop takes the head of the best
 * level's list that is not empty among the levels it scans, in the
 * scheduler's program, is scheduler/root_live4.lean's (pick_best,
 * pick_within, pick_none). */
#pragma once
#include <stdint.h>
#include "threads/thread.h"
#include "concurrency/corelock.h"
#include "scheduler/ccb.h"

/* Heads, tails and the lock live in ccb[q] (scheduler/ccb.h); the
 * generated code indexes heads and tails by q*NPRIO+p through RQ_HEAD
 * and RQ_TAIL. Lock class rq, concurrency/LOCKORDER. */

/* Lock held. Pop the head of the lowest non-empty level of queue q
 * among the levels 0 to lw, or 0. lw is NPRIO - 1 for a pop with no
 * limit. */
struct thread *runqueue_take(uint64_t q, uint64_t lw);

/* Take queue q's lock, pop its best thread and claim it (RUNNABLE ->
 * RUNNING); THREAD_NONE if empty. q is this CPU's pinned or stealable queue, or
 * another CPU's stealable queue when stealing. */
struct thread *sched_pick(uint64_t q, uint64_t lw);

/* The limit of a pass of schedule: the worst level it may pick at.
 * NPRIO - 1 if cur is the CPU's idle thread idl or the pass was not
 * entered with SCHED_YIELD (the thread blocks); else cur's level, its
 * base or a better level lent to it (lend_epri), read with no lock.
 * A thread that stays runnable gives its CPU to a thread of its own
 * level or a better one and to no other (strict priority; the round
 * among equals stands). scheduler/whole4_limit.lean, limit_is. */
uint64_t sched_pick_limit(struct thread *cur, struct thread *idl, uint64_t st);

/* The third family (runqueue3.c, generated from runqueue3.lean;
 * PLAN.md, G8o): the entry and the requeue that read a thread's level
 * under the queue's lock, for a kernel that lends priority. Since
 * G8p (PLAN.md) sched_enqueue_home calls sched_enqueue_lent; since
 * the lending switch (PEB-1099) the lending record calls
 * sched_relevel after every change of a thread's counts
 * (concurrency/lend_prims.h, lend_changed), as the boot test's
 * requeue exercise does. The pop and the pick above are
 * theirs too. A thread's level is its base (t->prio) or a better one
 * lent to it, as its lending counts say (concurrency/lend.h,
 * lend_epri); t->qof names the queue from the enqueue's exchange until
 * the pop clears it, the requeue's move included, so that a lender
 * who reads 0 has nothing to mend. Proved (runqueue3_lent_step.lean,
 * lent_queued; runqueue3_tso.lean): a thread whose qof names a queue
 * stands at its level whenever no CPU is inside a requeue or an
 * enqueue of it. */

/* Lock held, t->qof == q + 1, t on no list. Append t at level p. */
void runqueue_link(uint64_t q, struct thread *t, uint64_t p);
/* Lock held, t on a list of queue q. Unlink t; t->qof stays. */
void runqueue_unlink(uint64_t q, struct thread *t);
/* Take queue q's lock, name q in t->qof by an exchange, read t's
 * level, link it there, make it RUNNABLE. t is WAKING (from a
 * wake-list drain) or RUNNING on this CPU (a yield). q is this CPU's
 * stealable or pinned queue (sched_enqueue_home picks). */
void sched_enqueue_lent(uint64_t q, struct thread *t);
/* For a RUNNABLE thread whose effective priority changed
 * (concurrency/INVARIANTS.md, "Priority is lent"): if t is on a run
 * queue, take that queue's lock, look again, read t's level and move
 * t to it if it stands elsewhere (to the tail of the level; a thread
 * that stands there already keeps its place). Returns 1 if t now
 * stands at the level read, 0 if nothing was done and nothing
 * written: t was on no list (running, blocked, or on its way to a
 * queue, whose enqueue reads its level afresh), or left its queue
 * between the first look and the lock. Called with no rq lock held
 * and at most two sleepq locks, in ascending index (LOCKORDER: rq is
 * innermost). The first look at t->qof is unlocked and any value it
 * returns is right; nothing is written before the second, under the
 * lock. */
uint64_t sched_requeue_lent(struct thread *t);   /* called by lender_requeue alone (lender_prims.h) */
/* The most loans a thread may have taken back in one stay on a run
 * queue (thread.h, qback): the requeue counts each move to a worse
 * level under the queue's lock and panics past this (Linear
 * PEB-1099, S6; the owner's decision of 2026-12-03). Each such move
 * puts the thread at the tail of its level, behind peers that never
 * yield. The figure is the owner's, of 2026-12-09: 1, per wait for a
 * CPU. It is a theorem of the lock the kernel runs, the hand-off
 * lock since its switch (Linear PEB-1144, 2026-12-09; concurrency/
 * gatelock2_waive.lean, backs_once: others take a loan back from a
 * thread at most once while it takes no step, and a thread on a run
 * queue takes none), under sequential consistency, of the model the
 * C is printed from. A boot whose exercise makes loans by hand is
 * set apart (lender_prims.h, lend_back_panic). */
#define LEND_BACK_MAX UINT64_C(1)
/* What a change of t's lending counts owes the scheduler: the body of
 * lend_changed for a kernel that lends. self is not 0 when t is the
 * caller's own running thread: its CPU is marked to reschedule
 * (need_resched), the pass that follows enqueuing it at its level;
 * any other thread is requeued, and one found on no queue has the
 * CPU it runs on looked at (sched_mark_runner, lender_prims.h).
 * Preemption off (the caller holds a chain lock). */
void sched_relevel(struct thread *t, uint64_t self);
