/* Copyright 2026 Pebblebed Management Company, LLC. */
/* What the generated turnstile code calls: the scheduler's block path
 * and wake, which lendlock.lean abstracts to their effect on the
 * thread state and the chain lock (sched_block publishes BLOCKED and
 * serves SQ_LOCK(ccb.block_lock) in schedule and sched_finish,
 * scheduler/loop.lean), the harness counter, the lending record
 * (lend.c) and, for the walk, the chain locks and adaptive_chain. */
#pragma once
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "threads/thread.h"
#include "threads/thread_prims.h"
#include "scheduler/ccb.h"
#include "scheduler/sched.h"
#include "arch/x86_64/hal/intr.h"
#include "concurrency/lend.h"
#include "concurrency/adaptive_prims.h"

static inline void sched_block(void)
{
    bool was = intr_disable();
    schedule(SCHED_BLOCK);
    intr_set(was);
}

static inline void turnstile_count(void)
{
    __atomic_fetch_add(&turnstile_blocks, 1, __ATOMIC_RELAXED);
}
