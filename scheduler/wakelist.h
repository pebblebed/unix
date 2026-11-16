/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The per-CPU wake list: push-only, drained in batches, intrusive.
 * The only scheduler structure a stub writes. concurrency/INVARIANTS.md
 * "Wake list"; scheduler/INVARIANTS.md "Stub wake is safe and bounded"
 * and "Wake lists are drained". Implemented by wakelist.c, generated
 * from wakebatch.lean, which proves that a thread is on at most one
 * list, remainder or drainer's chain, and that a drain makes at most
 * DRAIN_BATCH threads runnable and leaves the rest where the next
 * pass finds them. */
#pragma once
#include <stdint.h>
#include "threads/thread.h"
#include "scheduler/ccb.h"

/* A link word that has been exchanged in but not yet written. Neither
 * a thread nor THREAD_NONE: the address of a record that is no thread
 * (scheduler/ccb.c). PENDING in wakelist.lean. */
extern struct thread wakelist_pending;
#define WAKE_LINK_PENDING (&wakelist_pending)

/* Heads live in ccb[c].wake_head (scheduler/ccb.h): pushed with one
 * atomic exchange by any CPU, drained with one by the owning CPU. */

/* Publish t, which the caller has just moved BLOCKED -> WAKING with
 * thread_wake, on CPU d's list. Lock-free and straight-line; call it
 * only from a stub or with preemption disabled, so the drainer's wait
 * for the link word is bounded. */
void wakelist_push(struct thread *t, struct ccb *d);

/* The most threads one pass's drain makes runnable: the model's
 * DRAIN_BATCH (scheduler/wakebatch.lean), so that a masked pass is
 * bounded by it and not by THREADS_MAX. Proposed (PLAN.md, X12b), the
 * owner's to change: a larger batch is a longer masked pass (a trip
 * is 41 + 53 n model steps on n CPUs), a smaller one more passes
 * before the last of a storm of wakes runs. */
#define DRAIN_BATCH 16

/* Take the remainder this CPU's last pass left (ccb.wake_rest), or
 * its whole list when there is none, make at most DRAIN_BATCH threads
 * of it RUNNABLE on their home queues (sched_enqueue_home: the
 * RUNNABLE store under the queue lock), leave the rest as the
 * remainder, and ask for another pass (wakelist_rearm) when a
 * remainder is left or was found. Called by the scheduler on entry,
 * masked. */
void wakelist_drain(void);
