/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The epoch (time/epoch.c, emitted from time/epoch.lean;
 * time/INVARIANTS.md, "Wall clock"). */
#pragma once
#include <stdint.h>

/* The CMOS clock's raw register bytes (seconds, minutes, hours, day
 * of the month, month, year of the century, status register B) to
 * seconds since 1970-01-01 00:00:00 UTC, the century 2000. A valid
 * date gives POSIX's seconds of it (time/epoch.lean,
 * `epoch_calendar`); any bytes give some number below 2^40. */
uint64_t epoch_seconds(uint64_t sec, uint64_t mnt, uint64_t hr, uint64_t mday, uint64_t mon,
                       uint64_t yr, uint64_t regb);

/* Seconds since 1970 at the boot CPU's tick zero: written once on the
 * boot CPU before smp_start (arch/x86_64/boot/start.c), read only
 * after. CLOCK_REALTIME is this plus the boot CPU's ticks. */
extern uint64_t boot_epoch;
