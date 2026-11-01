/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Turnstiles: the sleep queue of a contended adaptive lock
 * (concurrency/INVARIANTS.md, "Turnstile"; PLAN.md, "Wait queues").
 * Every thread owns one, allocated with it (turnstile_born). A lock
 * names its active turnstile in l->ts; the first blocker donates its
 * own, later blockers keep theirs, and a woken head leaves with the
 * next head's, whose own becomes the lock's. turnstile.c is generated
 * from turnstile.lean, which holds the structure's invariant. The
 * chain lock, SQ_LOCK(b) for the lock's chain b, is held by the
 * callers (adaptive.c) and across the blocker's switch. */
#pragma once
#include <stdint.h>
#include "threads/thread.h"
#include "concurrency/adaptive.h"

struct turnstile {
    struct adaptive *sobj;      /* the lock this turnstile is active for; NULL inactive */
    struct thread *head, *tail; /* FIFO of blocked threads through t->tsnext */
    uint64_t waiters;           /* how many are on the FIFO */
};

#define TURNSTILE_NONE ((struct turnstile *)0)

/* The turnstile thread t was born with; sched.c installs it as t->ts
 * at creation. The table is threads/thread_table.c. */
struct turnstile *turnstile_born(const struct thread *t);

/* Chain lock held, preemption off, interrupts on. Enrol the current
 * thread on l's turnstile, record the chain in ccb.block_lock and
 * block; the thread switched to serves the chain lock after
 * publishing BLOCKED. Returns after the wake, chain lock not held,
 * preemption count 0. */
void turnstile_block(struct adaptive *l, uint64_t b);

/* Chain lock held. Pop the oldest thread enrolled on l, hand it a
 * turnstile and wake it (it is BLOCKED: adaptive.lean,
 * wake_finds_blocked). Returns 1 if more threads remain enrolled. */
uint64_t turnstile_wakeone(struct adaptive *l);

/* Blocks taken so far, for the boot harness. */
extern uint64_t turnstile_blocks;
