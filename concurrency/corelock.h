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
