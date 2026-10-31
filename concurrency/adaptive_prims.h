/* Copyright 2026 Pebblebed Management Company, LLC. */
/* What the generated adaptive lock calls. The proved modules: the chain
 * locks (corelock.c on scheduler/sleepq.h's table) and the turnstile
 * (turnstile.c, trusted until turnstile.lean; PLAN.md). The
 * primitives: cpu_id, pause, and adaptive_chain, the hash from a lock
 * to its chain, any function of the address (adaptive.lean takes
 * l % NCHAIN + 1 in the model). */
#pragma once
#include <stdint.h>
#include "threads/thread.h"
#include "threads/thread_prims.h"
#include "scheduler/ccb.h"
#include "scheduler/sleepq.h"
#include "concurrency/corelock.h"
#include "concurrency/turnstile.h"
#include "arch/x86_64/hal/cpu_prims.h"

static inline uint64_t adaptive_chain(struct adaptive *l)
{
    return ((uint64_t)l >> 4) % NSLEEPQ + 1;
}
