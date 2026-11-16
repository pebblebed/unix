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

/* The classes are NSLEEPQ exactly since the tmpfs's (2026-11-16,
 * PLAN.md, w2b): sixteen classes, sixteen chains, a band of one, and
 * the next class fails the assert below. The two ways on. Share a
 * class between locks no thread holds two of, as the tmpfs's name
 * lock and its nodes' locks do: the checker (lockorder.c) then
 * panics on the nesting, and LOCKORDER's row says both. Or raise
 * NSLEEPQ (scheduler/sleepq.h), which touches: the three tables it
 * sizes (scheduler/sleepq_prims.h: sleepq_lock, sq_head, sq_tail,
 * each NSLEEPQ + 1 words or locks); sleepq_index's modulus, so which
 * queue a wait channel hashes to; lockorder.c's test that a core
 * lock is a sleep queue's, by the table's bounds; and the band here.
 * No proof fixes sixteen: scheduler/sleepq.lean's test has NQ := 2
 * queues and concurrency/adaptive.lean's NCHAIN := 2 chains, each
 * theorem being of every queue below its constant, and INTR_OFF_MAX
 * has no term in NSLEEPQ. What is not proved either way is the
 * hash's spread, and that a chain index is in 1..NSLEEPQ
 * (arch/x86_64/INVARIANTS.md, the adaptive lock's entry: read). */
_Static_assert(NSLEEPQ >= ADAPTIVE_NCLASS, "a chain for each adaptive class");
#define ADAPTIVE_BAND (NSLEEPQ / ADAPTIVE_NCLASS)

static inline uint64_t adaptive_chain(struct adaptive *l)
{
    return l->cls * ADAPTIVE_BAND + ((uint64_t)l >> 4) % ADAPTIVE_BAND + 1;
}
