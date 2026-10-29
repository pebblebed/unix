/* Copyright 2026 Pebblebed Management Company, LLC. */
#pragma once
#include <stdint.h>

/* The architecture-independent half of the timer interrupt. Called by
 * the arch timer stub, masked, on the interrupted context. Per
 * time/INVARIANTS.md it counts, calls the scheduler's tick entry, and
 * wakes the timer thread if a callout is due. */
void tick_stub(void);

/* Ticks since boot, summed over CPUs' timers: with N CPUs online it
 * advances N per period T. Each CPU's own count is ccb[c].ticks.
 * A single aligned 64-bit load is atomic on x86_64. */
uint64_t ticks_read(void);
