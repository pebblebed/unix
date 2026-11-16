/* Copyright 2026 Pebblebed Management Company, LLC. */
/* What threads/thread_life.c (generated from thread_life.lean) is
 * written over: the zombie list's head, the reaper's list and its
 * flag (storage in thread_alloc_unit.c), the scheduler's entry, the mask,
 * thread_free (thread_alloc.c, generated) and the panic of a
 * thread_exit that came back. Axioms in arch/x86_64/INVARIANTS.md
 * ("threads/thread_alloc_unit.c").
 *
 * thread_zombies    exited threads not yet taken by the reaper,
 *                   through reap_next; pushed by one exchange of
 *                   this head, the link stored after (a thread
 *                   between the two is RUNNING, and thread_reap
 *                   reads a link only of a thread it read BLOCKED);
 *                   taken whole by exchange.
 * thread_reaping    the list a pass of thread_reap took and has not
 *                   finished; written only under thread_reap_busy.
 * thread_reap_busy  1 while a thread is inside thread_reap. */
#pragma once
#include <stdint.h>
#include "threads/thread.h"
#include "threads/thread_prims.h"
#include "scheduler/ccb.h"
#include "scheduler/sched.h"
#include "arch/x86_64/hal/intr.h"
#include "lib/panic.h"

extern struct thread *thread_zombies;
extern struct thread *thread_reaping;
extern uint64_t thread_reap_busy;

/* schedule(SCHED_BLOCK) returned to a thread that had exited. It
 * does not (scheduler/loop.c: a blocker that is not idle switches),
 * and the lifetime proof does not rest on that: the model puts a
 * thread that gets here in a loop, exited and never recycled. */
static inline void thread_exit_returned(void)
{
    panic("exited thread %lu ran again", thread_tid(this_ccb()->current));
}
