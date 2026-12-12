/* Copyright 2026 Pebblebed Management Company, LLC. */
/* What the generated scheduler loop (loop.c, from loop.lean) calls.
 * The proved modules it composes: sched_pick and sched_pick_limit
 * (runqueue3.c),
 * sched_enqueue_home (sched.c, over runqueue3.c), wakelist_drain
 * (wakelist.c) and corelock_serve (corelock.c); the trusted
 * primitives: cpu_id (threads/thread_prims.h), ctx_switch (axiom in
 * arch/x86_64/INVARIANTS.md), smp_online (a plain read of the online
 * count) and SQ_LOCK (scheduler/sleepq.h). SCHED_YIELD, SLICE_TICKS
 * and THREAD_BLOCKED are the named constants the model prints. */
#pragma once
#include "threads/thread.h"
#include "threads/thread_prims.h"
#include "scheduler/ccb.h"
#include "scheduler/runqueue.h"
#include "scheduler/wakelist.h"
#include "scheduler/sleepq.h"
#include "concurrency/corelock.h"
#include "arch/x86_64/hal/ctx.h"
#include "arch/x86_64/hal/smp.h"
