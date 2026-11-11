/* Copyright 2026 Pebblebed Management Company, LLC. */
/* What the generated lending code calls: the place of Solaris's
 * thread_change_epri, called under the lending turnstile's chain
 * lock after thread t's counts moved. lend.lean gives it no effect.
 * It does nothing yet: reading an effective priority from the counts
 * and requeueing a RUNNABLE thread under its run queue's lock come
 * with the callers (PLAN.md, "Lending", (d)). */
#pragma once
#include "threads/thread.h"

static inline void lend_changed(struct thread *t)
{
    (void)t;
}
