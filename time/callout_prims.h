/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Trusted primitives for callout.c (generated from callout.lean): the
 * mask (intr.c, proved in intr.lean), the per-CPU control blocks and
 * cpu_id, the core lock (concurrency/corelock.c, proved and inlined
 * in callout.lean's program), panic, and the locks' storage. In the
 * model `intr_disable`/`intr_restore` are primitives that change no
 * modelled word: what the mask gives (the caller stays on its CPU for
 * the section) is this file's and callout_glue.c's to keep, and
 * time/INVARIANTS.md says so. A callout's function is a primitive
 * too: its effect is its caller's (sched_wake, sleepq_kick). */
#pragma once
#include <stdint.h>
#include "arch/x86_64/hal/intr.h"
#include "concurrency/corelock.h"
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

/* The timer thread's handling pass (generated). */
void callout_run_due(void);
