/* Copyright 2026 Pebblebed Management Company, LLC. */
/* What the generated adaptive lock calls. The proved modules: the chain
 * locks (corelock.c on scheduler/sleepq.h's table) and the turnstile
 * (turnstile.c, trusted until turnstile.lean; PLAN.md). The
 * primitives: cpu_id, pause, and adaptive_chain, the map from a lock
 * to its chain, any function of the lock (adaptive.lean takes
 * l % NCHAIN + 1 in the model). The C takes the lock's class first
 * and its address within the class's band of chains, so chain
 * indexes ascend with the classes (adaptive.h, enum adaptive_class). */
#pragma once
#include <stdint.h>
#include "threads/thread.h"
#include "threads/thread_prims.h"
#include "scheduler/ccb.h"
#include "scheduler/sleepq.h"
#include "concurrency/corelock.h"
#include "concurrency/turnstile.h"
#include "arch/x86_64/hal/cpu_prims.h"

_Static_assert(NSLEEPQ >= ADAPTIVE_NCLASS, "a chain for each adaptive class");
#define ADAPTIVE_BAND (NSLEEPQ / ADAPTIVE_NCLASS)

static inline uint64_t adaptive_chain(struct adaptive *l)
{
    return l->cls * ADAPTIVE_BAND + ((uint64_t)l >> 4) % ADAPTIVE_BAND + 1;
}
