/* Copyright 2026 Pebblebed Management Company, LLC. */
/* What threads/thread_alloc.c (generated from thread_alloc.lean) is
 * written over: the cache's lock, head and count (storage in
 * thread_alloc_unit.c), the making and the resetting of a unit, the
 * test of whether the caller may block, the name a record is given,
 * and the bad path. Axioms in arch/x86_64/INVARIANTS.md
 * ("threads/thread_alloc_unit.c").
 *
 * thread_cache_head  the cached units, through reap_next (which is
 *                    the zombie list's while a record is out of the
 *                    cache); under thread_cache_lock.
 * thread_cache_free  their number; under the lock. */
#pragma once
#include <stdint.h>
#include <stdbool.h>
#include "threads/thread.h"
#include "concurrency/corelock.h"
#include "lib/panic.h"

extern struct corelock thread_cache_lock;
extern struct thread *thread_cache_head;

/* A fresh unit, in nobody else's hands, or THREAD_NONE when memory is
 * short. It takes the slab's lock and the stack cache's: only a
 * caller that may block calls it (thread_alloc.c calls it under
 * thread_may_block(); thread_cache_init at boot, from a thread). */
struct thread *thread_unit_new(void);

/* Zero a unit's record, keeping its turnstile, stack and frames;
 * panics if the turnstile is in use. To the model nothing: it writes
 * no word of the cache. */
void thread_unit_reset(struct thread *t);

/* Generated (thread_alloc.c). */
void thread_cache_push(struct thread *t);
struct thread *thread_cache_pop(void);

/* A record handed out is given its tid. To the model nothing. */
static inline void thread_unit_name(struct thread *t)
{
    t->tid = thread_next_tid();
}

/* thread_alloc found the cache empty and could not, or might not,
 * make a unit. In the model a no-op on a live path (the test's
 * callers go on with no record); here it stops. */
static inline void thread_cache_empty(void)
{
    panic("thread cache empty");
}
