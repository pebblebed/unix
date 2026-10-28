/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Tick: the arch-independent half of the timer interrupt. In the stub,
 * masked: count, and give the scheduler its tick (slice accounting,
 * need-resched). Callouts and the timer thread come later. */
#include "time/tick.h"
#include "scheduler/sched.h"

static volatile uint64_t ticks;

void tick_stub(void)
{
    ticks++;
    sched_tick();
}

uint64_t ticks_read(void)
{
    return ticks;
}
