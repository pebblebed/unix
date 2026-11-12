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

/* The stub side: set the flag's pending bit and, if t is waiting in
 * handoff_loop, stub-wake it onto this CPU. A thread blocked inside
 * its handler (on a lock, say) is left to whoever it waits for; the
 * post stays in the flag for the loop's next exchange. Masked, in a
 * stub. *flag is the protocol's alone: one bit pending, one bit
 * waiting; start it at 0. */
void handoff_post(uint64_t *flag, struct thread *t);

/* The thread side: forever, handle while posted, then under the mask,
 * if still clear, mark itself waiting, block, and clear the mark.
 * handle may block. Never returns. */
void handoff_loop(uint64_t *flag, void (*handle)(void *), void *arg);
