/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Trusted primitives for callout.c (generated from callout.lean): the
 * mask (intr.c, proved in intr.lean), the per-CPU control blocks and
 * cpu_id, the core lock (concurrency/corelock.c, proved and inlined
 * in callout.lean's program), panic, and the locks' storage. In the
 * model `intr_disable`/`intr_restore` are primitives that change no
 * modelled word: what the mask gives (the caller stays on its CPU for
 * the section) is this file's and callout_glue.c's to keep, and
 * time/INVARIANTS.md says so. A callout's function is a primitive
 * too: its effect is its caller's (sched_wake, sleepq_kick).
 * preempt_disable and preempt_enable (corelock_prims.h) are primitives
 * that change no modelled word: the pass takes a second count under
 * the lock, before its release, and gives it back after it has
 * cleared callout_running, so the timer thread is not switched away
 * from between naming a callout there and clearing the word. Trusted:
 * that a thread with the count above 0 keeps its CPU (an interrupt's
 * exit does not schedule, and the wake inside the function leaves
 * need-resched for the pass's own preempt_enable). */
#pragma once
#include <stdint.h>
#include "arch/x86_64/hal/intr.h"
#include "concurrency/corelock.h"
#include "concurrency/corelock_prims.h"
#include "scheduler/sched.h"
#include "scheduler/ccb.h"
#include "threads/thread_prims.h"
#include "lib/panic.h"

/* One list lock per CPU (class callout, concurrency/LOCKORDER);
 * defined in callout_glue.c. */
extern struct corelock callout_lock[MAX_CPUS];

/* The callout whose function a CPU's timer thread is at, or NULL
 * (callout.lean's `crun`): exchanged by that CPU's pass, read by a
 * cancel under the list's lock; defined in callout_glue.c. A pointer
 * compared, never followed. */
extern struct callout *callout_running[MAX_CPUS];

/* The pass's cursor on a CPU's list (callout.lean's `cscan`): the
 * next callout its timer thread will examine, NULL when the pass is
 * whole. Written and read under the list's lock only. And the hint
 * (`cmin`): no later than the deadline of any callout the pass is
 * past, CALLOUT_NEVER when there is none; written under the lock,
 * read under it and, without it, by the tick stub. Both defined in
 * callout_glue.c, zero at boot: the first tick's stub then posts, and
 * the first pass sets the hint. */
extern struct callout *callout_scan[MAX_CPUS];
extern uint64_t callout_min[MAX_CPUS];

/* The timer thread's handling pass (generated). */
void callout_run_due(void);
