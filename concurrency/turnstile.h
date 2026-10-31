/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Turnstiles: the sleep queue of a contended adaptive lock
 * (concurrency/INVARIANTS.md, "Turnstile"; PLAN.md, "Wait queues").
 * Every thread owns one turnstile, allocated with it. The first thread
 * to block on a lock donates its turnstile to the lock and links it on
 * the lock's chain; later blockers push theirs on the active
 * turnstile's free list; a woken thread takes one back. Chains are the
 * sleepq locks' table (scheduler/sleepq.h): chain b is guarded by
 * SQ_LOCK(b), the one lock held across the switch.
 *
 * Trusted C for now: the structure proof is turnstile.lean, the next
 * module (PLAN.md); adaptive.lean abstracts these two functions to
 * their effect on the enrolment word and the thread state. Axiom line
 * in arch/x86_64/INVARIANTS.md. */
#pragma once
#include <stdint.h>
#include "concurrency/adaptive.h"

/* Chain lock held, preemption off, interrupts on. Enrol the current
 * thread on l's turnstile, record the chain in ccb.block_lock and
 * block; the thread switched to serves the chain lock after
 * publishing BLOCKED. Returns after the wake, chain lock not held,
 * preemption count 0. */
void turnstile_block(struct adaptive *l, uint64_t b);

/* Chain lock held. Pop the oldest thread enrolled on l, hand it a
 * turnstile and wake it (it is BLOCKED: adaptive.lean,
 * wake_finds_blocked). Returns 1 if more threads remain enrolled. */
uint64_t turnstile_wakeone(struct adaptive *l, uint64_t b);

/* Blocks taken so far, for the boot harness. */
extern uint64_t turnstile_blocks;
