/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Tick: the arch-independent half of the timer interrupt. In the stub,
 * masked: count, give the scheduler its tick (slice accounting,
 * need-resched), and hand off to the timer thread if a callout is due
 * (time/callout.c, through the proved handoff.c). That is the whole
 * stub, per time/INVARIANTS.md. */
#include "time/tick.h"
#include "time/callout.h"
#include "scheduler/sched.h"

/* One count across all CPUs (each CPU's own is in its CCB). RMW, so
 * CPUs do not lose each other's increments. */
static uint64_t ticks;

void callout_tick_stub(void);

void tick_stub(void)
{
    __atomic_fetch_add(&ticks, 1, __ATOMIC_RELAXED);
    sched_tick();
    callout_tick_stub();
}

uint64_t ticks_read(void)
{
    return __atomic_load_n(&ticks, __ATOMIC_RELAXED);
}
