/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The core lock: a ticket spin lock held with preemption disabled.
 * concurrency/INVARIANTS.md, "Core lock". Implemented by corelock.c,
 * generated from corelock.lean, which proves mutual exclusion. */
#pragma once
#include <stdint.h>

struct corelock {
    uint64_t next;      /* next ticket to hand out */
    uint64_t owner;     /* ticket currently served */
};

#define CORELOCK_INIT { 0, 0 }

void corelock_acquire(struct corelock *l);
void corelock_release(struct corelock *l);
/* The release's lock half: serve the next ticket and keep the
 * preemption reference. For the sleep-queue lock a blocker holds
 * across the switch, served by the thread switched to inside the
 * scheduler, whose own preemption reference covers it (PLAN.md,
 * "Blocking across CPUs"; scheduler/loop.lean, finish). */
void corelock_serve(struct corelock *l);
