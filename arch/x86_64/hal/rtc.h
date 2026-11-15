/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The CMOS real-time clock (hal/rtc.c). Trusted; axiom in
 * arch/x86_64/INVARIANTS.md. */
#pragma once
#include <stdint.h>

/* The clock's date and time as seconds since 1970, read once: on the
 * boot CPU, interrupts masked, before smp_start. The conversion is
 * time/epoch.c's epoch_seconds (emitted, proved). */
uint64_t rtc_read_epoch(void);
