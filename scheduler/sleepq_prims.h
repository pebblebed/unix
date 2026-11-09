/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Trusted primitives for sleepq.c, the sleep queues emitted from
 * scheduler/sleepq.lean: the queues' storage, zero-initialised (every
 * lock free and every list empty, the state the proofs start from); the
 * wait's block, the model's schedule(SCHED_BLOCK) call with interrupts
 * off around it; and its callout's function, which kicks the sleeper
 * with SLEEPQ_TIMEOUT. Included by sleepq.c alone. */
#pragma once
#include <stdbool.h>
#include "scheduler/sleepq.h"
#include "scheduler/sched.h"
#include "scheduler/ccb.h"
#include "threads/thread.h"
#include "threads/thread_prims.h"
#include "proc/proc.h"
#include "time/callout.h"
#include "arch/x86_64/hal/intr.h"
#include "arch/x86_64/hal/user.h"

struct corelock sleepq_lock[NSLEEPQ + 1];

/* The heads and tails, index 1..NSLEEPQ, under the lock of the same
 * index. */
static struct thread *sq_head[NSLEEPQ + 1];
static struct thread *sq_tail[NSLEEPQ + 1];

static inline void sleepq_block(void)
{
    bool was = intr_disable();
    schedule(SCHED_BLOCK);                           /* the lock is served after BLOCKED is published */
    intr_set(was);
}

static void sleepq_timer_fn(void *arg)
{
    sleepq_kick((struct thread *)arg, SLEEPQ_TIMEOUT);
}
