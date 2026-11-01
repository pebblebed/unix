/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The per-CPU wake list: push-only, drain-all, intrusive. The only
 * scheduler structure a stub writes. concurrency/INVARIANTS.md "Wake
 * list"; scheduler/INVARIANTS.md "Stub wake is safe and bounded".
 * Implemented by wakelist.c, generated from wakelist.lean, which
 * proves that a thread is on at most one list and that every push is
 * drained exactly once. */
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

/* Take this CPU's whole list and make every thread on it RUNNABLE on
 * its home queue (sched_enqueue_home: the RUNNABLE store under the
 * queue lock). Called by the scheduler on entry, with preemption
 * disabled. */
void wakelist_drain(void);
