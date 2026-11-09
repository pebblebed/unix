/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The poll wait queue (scheduler/pollwait.h). Trusted C over the
 * sleep queue; its guarantee is the pipe's (no lost wakeup) with one
 * channel for every poll. */
#include "scheduler/pollwait.h"
#include "scheduler/sleepq.h"

static uint64_t seq;                    /* counted up under the channel's lock by poll_notify */

static struct wchan chan(void) { return (struct wchan){ (uint64_t)&seq, 0 }; }

uint64_t poll_seq(void)
{
    return __atomic_load_n(&seq, __ATOMIC_ACQUIRE);
}

void poll_notify(void)
{
    struct wchan c = chan();
    sleepq_acquire(c);
    seq++;
    (void)sleepq_wake_locked(c, ~UINT64_C(0));
    sleepq_release(c);
}

uint64_t poll_wait(uint64_t expected, uint64_t ticks)
{
    return sleepq_wait(chan(), &seq, expected, ticks, 0);
}
