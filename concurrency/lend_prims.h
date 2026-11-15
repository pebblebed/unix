/* Copyright 2026 Pebblebed Management Company, LLC. */
/* What the generated lending code calls: the place of Solaris's
 * thread_change_epri, called under the lending lock's chain lock
 * after thread t's counts moved. lend.lean gives it no effect on the
 * words it models. Trusted (arch/x86_64/INVARIANTS.md): it reads t's
 * effective priority from the counts and has the scheduler move t to
 * that level if t is RUNNABLE on a run queue (PLAN.md, "Lending",
 * (d); scheduler/runqueue.h, sched_requeue, whose contract is its
 * caller's here: no run queue lock held, at most two sleepq locks,
 * ascending). A thread that is running, blocked or on its way to a
 * queue is left alone: sched_enqueue_home reads the counts afresh
 * (scheduler/sched.c). The level is read before the queue's lock is
 * taken, so two lenders on different chains can leave a RUNNABLE
 * thread at the staler of their two answers until its next enqueue;
 * owed: the read under the queue's lock (PLAN.md, "G8"). */
#pragma once
#include "threads/thread.h"
#include "concurrency/lend.h"
#include "scheduler/runqueue.h"

static inline void lend_changed(struct thread *t)
{
    (void)sched_requeue(t, lend_epri(t, t->prio));
}
