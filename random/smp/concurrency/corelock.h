/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The host's stand-in for concurrency/corelock.h, for random_smp.c
 * alone (random/Makefile, `smp`): the same ticket lock, the same
 * fields, on host threads, with no preemption to turn off. */
#pragma once
#include <stdint.h>

struct corelock {
    uint64_t next;      /* next ticket to hand out */
    uint64_t owner;     /* ticket currently served */
};

#define CORELOCK_INIT { 0, 0 }

void corelock_acquire(struct corelock *l);
void corelock_release(struct corelock *l);
