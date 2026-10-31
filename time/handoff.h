/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The stub-to-thread handoff: the pending flag protocol of
 * concurrency/INVARIANTS.md ("No lost interrupts"), implemented by
 * handoff.c, generated from handoff.lean, which proves that the
 * thread is never blocked with a post pending and blocks only under
 * the mask with the flag clear. The thread must be pinned to the
 * posting stub's CPU (scheduler/INVARIANTS.md, "Pinned threads"). */
#pragma once
#include <stdint.h>

struct thread;

/* The stub side: set the flag, stub-wake thread t onto this CPU.
 * Masked, in a stub. */
void handoff_post(uint64_t *flag, struct thread *t);

/* The thread side: forever, handle while posted, then block under the
 * mask if still clear. Never returns. */
void handoff_loop(uint64_t *flag, void (*handle)(void *), void *arg);
