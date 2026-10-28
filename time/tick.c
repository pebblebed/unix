/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Tick: the arch-independent half of the timer interrupt. In the stub,
 * masked: count, and give the scheduler its tick (slice accounting,
 * need-resched). Callouts and the timer thread come later. */
#include "time/tick.h"
#include "scheduler/sched.h"

/* One count across all CPUs (each CPU's own is in its CCB). RMW, so
 * CPUs do not lose each other's increments. */
static uint64_t ticks;

void tick_stub(void)
{
    __atomic_fetch_add(&ticks, 1, __ATOMIC_RELAXED);
    sched_tick();
}

uint64_t ticks_read(void)
{
    return __atomic_load_n(&ticks, __ATOMIC_RELAXED);
}
