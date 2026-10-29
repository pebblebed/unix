/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Trusted primitives for wakelist.c: the model's `Expr.cpu`, shared
 * with thread.c, and sched_enqueue_home, the C spelling of the drain's
 * RUNNABLE store (wakelist.lean, `drain`; scheduler/sched.c). */
#pragma once
#include "threads/thread_prims.h"
#include "scheduler/sched.h"
