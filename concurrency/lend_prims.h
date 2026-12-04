/* Copyright 2026 Pebblebed Management Company, LLC. */
/* What the generated lending code calls: the place of Solaris's
 * thread_change_epri, called under the lending lock's chain lock
 * after thread t's counts moved. lend.lean gives it no effect; what
 * it owes the scheduler is sched_relevel (scheduler/runqueue.h,
 * runqueue3.c, emitted): a queued thread is moved to the level its
 * counts now say, under its run queue's lock, and the caller's own
 * running thread marks its CPU to reschedule (PLAN.md, "Lending",
 * (d); PEB-1099). The caller holds its lock's chain lock and, in a
 * walk, the chain lock of one hop: the run-queue lock is taken
 * under at most those two (concurrency/LOCKORDER, RQ_UNDER_LENT).
 * Nothing calls lend.c until the lending switch. */
#pragma once
#include "threads/thread.h"
#include "threads/thread_prims.h"
#include "scheduler/runqueue.h"

static inline void lend_changed(struct thread *t)
{
    sched_relevel(t, t == thread_self());
}
