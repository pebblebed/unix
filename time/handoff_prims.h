/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Trusted primitives for handoff.c: the mask (intr.c, proved in
 * intr.lean), the scheduler's block and stub wake, and cpu_id. In the
 * model (handoff.lean) `mask`/`unmask` set the mask, `block` makes
 * the thread blocked, and the stub's wake makes a blocked thread
 * runnable; that these do so is the scheduler's business
 * (scheduler/INVARIANTS.md). */
#pragma once
#include "arch/x86_64/hal/intr.h"
#include "scheduler/sched.h"
#include "threads/thread_prims.h"
