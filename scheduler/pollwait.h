/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The poll wait (files/calls.c, sys_poll and sys_select): one shared
 * sleep-queue channel every pollable object wakes when its readiness
 * may have changed, so a poll or select that finds nothing ready
 * sleeps until an event instead of re-checking each tick. A waiter
 * reads the sequence word before it scans the descriptors, scans,
 * and, finding nothing, sleeps comparing the word, so a change
 * between its scan and its sleep is seen (the pipe's no-lost-wakeup
 * shape, files/pipe.c; scheduler/INVARIANTS.md). One queue for every
 * poll, woken by any event: it wakes more waiters than a queue per
 * file would (devices/INVARIANTS.md, files/INVARIANTS.md), which a
 * per-file wait list is the refinement of (PLAN.md, item 16).
 * poll_notify takes only the channel's sleep-queue lock, which ranks
 * below every object lock (concurrency/LOCKORDER), so any layer may
 * call it after releasing its own lock. */
#pragma once
#include <stdint.h>

/* The sequence to read before a scan. */
uint64_t poll_seq(void);
/* An event may have changed some object's readiness: count the
 * sequence up and wake every poll waiter. No object lock held. */
void poll_notify(void);
/* Sleep until poll_notify, the tick budget (ticks, 0 none) or a
 * signal, unless the sequence already moved past expected. Returns
 * the sleep queue's reason (scheduler/sleepq.h). Thread context. */
uint64_t poll_wait(uint64_t expected, uint64_t ticks);
