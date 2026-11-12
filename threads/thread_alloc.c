/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from threads/thread_alloc.lean by `lake build thread_alloc_gen`.
 * Do not edit. The Lean files hold the thread cache's protocol, the
 * proofs that a record is handed out once and is not on the cache
 * while it is out, that the count is the list and that thread_alloc
 * makes a unit only for a caller that may block
 * (thread_alloc_step.lean), and the printer that produced this text.
 * The lock is the core lock (concurrency/corelock.lean), inlined in
 * the proofs and called here. Making a unit, resetting one, the
 * storage and the reaper's loop are thread_alloc_unit.c and
 * thread_alloc_prims.h, trusted.
 */
#include <stdint.h>
#include "threads/thread.h"
#include "threads/thread_alloc_prims.h"
#include "concurrency/corelock.h"

void thread_cache_push(struct thread *t);
struct thread * thread_cache_pop(void);
struct thread * thread_alloc(void);
void thread_free(struct thread *t);

void thread_cache_push(struct thread *t)
{
    struct thread *h;
    uint64_t nf;
    corelock_acquire(&thread_cache_lock);
    h = thread_cache_head;
    t->reap_next = h;
    thread_cache_head = t;
    nf = thread_cache_free;
    thread_cache_free = nf + 1;
    corelock_release(&thread_cache_lock);
}

struct thread * thread_cache_pop(void)
{
    struct thread *t;
    struct thread *h;
    uint64_t nf;
    corelock_acquire(&thread_cache_lock);
    t = thread_cache_head;
    if (t != THREAD_NONE) {
        h = t->reap_next;
        thread_cache_head = h;
        t->reap_next = THREAD_NONE;
        nf = thread_cache_free;
        thread_cache_free = nf - 1;
    }
    corelock_release(&thread_cache_lock);
    return t;
}

struct thread * thread_alloc(void)
{
    struct thread *t;
    uint64_t mb;
    t = thread_cache_pop();
    if (t == THREAD_NONE) {
        mb = thread_may_block();
        if (mb != 0) {
            /* refill */
            t = thread_unit_new();
        }
    }
    if (t == THREAD_NONE) {
        thread_cache_empty();
    }
    thread_unit_name(t);
    return t;
}

void thread_free(struct thread *t)
{
    thread_unit_reset(t);
    thread_cache_push(t);
    (void)__atomic_fetch_add(&thread_reaped, 1, __ATOMIC_ACQ_REL);
}
