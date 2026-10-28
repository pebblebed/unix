/* Copyright 2026 Pebblebed Management Company, LLC. */
#pragma once
#include <stdint.h>

/* The architecture-independent half of the timer interrupt. Called by
 * the arch timer stub, masked, on the interrupted context. Per
 * time/INVARIANTS.md it counts, calls the scheduler's tick entry, and
 * wakes the timer thread if a callout is due. Until a scheduler
 * exists it counts. */
void tick_stub(void);

/* Ticks since boot on this CPU. Readable from thread context; a
 * single aligned 64-bit load is atomic on x86_64. */
uint64_t ticks_read(void);
