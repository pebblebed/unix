/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from time/tick.lean by `lake build tick_gen`. Do not
 * edit. The Lean file holds the tick stub's bookkeeping, the proof
 * that the count is written by the stub's fetch-and-add alone
 * (`write_where`), and time/tick_gen.lean the printer that produced
 * this text. sched_tick and callout_tick_stub are the model's
 * primitives (time/tick_prims.h). Per time/INVARIANTS.md the stub
 * counts, gives the scheduler its tick (slice accounting,
 * need-resched) and hands off to the timer thread if a callout is
 * due; that is the whole stub.
 */
#include <stdint.h>
#include "time/tick.h"
#include "time/tick_prims.h"

/* One count across all CPUs (each CPU's own is in its CCB). RMW, so
 * CPUs do not lose each other's increments. */
static uint64_t ticks;

void tick_stub(void);
uint64_t ticks_read(void);

void tick_stub(void)
{
    (void)__atomic_fetch_add(&ticks, 1, __ATOMIC_RELAXED);
    sched_tick();
    callout_tick_stub();
}

uint64_t ticks_read(void)
{
    uint64_t t;
    t = __atomic_load_n(&ticks, __ATOMIC_RELAXED);
    return t;
}
