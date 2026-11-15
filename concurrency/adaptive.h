/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The adaptive lock: mutual exclusion above the scheduler core, holder
 * preemptible, waiters spin while the holder runs and block on the
 * lock's turnstile otherwise (concurrency/INVARIANTS.md, "Adaptive
 * lock"; PLAN.md, "Locks", "Wait queues", "Blocking across CPUs").
 * Implemented by adaptive.c, generated from adaptive.lean, which
 * proves mutual exclusion and no lost wakeups, under SC and x86-TSO.
 * Never taken in interrupt context, while masked, or holding a core
 * lock, and only by a thread: the owner word is the holder's id and
 * THREAD_NONE is free, so a caller whose ccb.current is still
 * THREAD_NONE (before the scheduler is up) must not take one. Lock class and rank: registered
 * per instance in concurrency/LOCKORDER. Under LOCKORDER_CHECK, on by
 * default, the link binds every caller of the two functions below to
 * concurrency/lockorder.c's checks of that order, which then call
 * these; adaptive.c is built as emitted (concurrency/lockorder.h). */
#pragma once
#include <stdint.h>
#include "threads/thread.h"

struct turnstile;

/* The adaptive classes, in the order concurrency/LOCKORDER gives
 * them: by layer, outermost first, then by rank. A thread that holds
 * a lock of one class takes only locks of later classes (kva and
 * space, of one rank, never nest), so a thread asleep on one lock
 * while it holds another sleeps on the later class's. A lock's chain
 * index follows its class (adaptive_prims.h, adaptive_chain), which
 * carries that order to the sleepq locks of the turnstile chains:
 * what lending's walk needs to take them hand over hand (PLAN.md,
 * "Lending", (b)). A new class is added here and in LOCKORDER
 * together. */
enum adaptive_class {
    ADAPTIVE_PROC,      /* proc 0 */
    ADAPTIVE_MM,        /* proc 1 */
    ADAPTIVE_FD,        /* files 0 */
    ADAPTIVE_FS,        /* files 1 */
    ADAPTIVE_FILE,      /* files 2 */
    ADAPTIVE_PIPE,      /* files 3 */
    ADAPTIVE_KVA,       /* vm 0 */
    ADAPTIVE_SPACE,     /* vm 0 */
    ADAPTIVE_SLAB,      /* memory_management 0 */
    ADAPTIVE_FRAME,     /* memory_management 1 */
    ADAPTIVE_TTY,       /* devices 0 */
    ADAPTIVE_DEMO,      /* arch 0 */
    ADAPTIVE_NCLASS
};

struct adaptive {
    struct thread *owner; /* the holder, THREAD_NONE free; CAS to take, exchange to release */
    struct turnstile *ts; /* the active turnstile while any thread is blocked here, else
                             TURNSTILE_NONE; written under the chain lock (turnstile.lean) */
    uint64_t waiters;    /* 1 while a thread may be blocked on the turnstile or the record
                            below lends; set under the chain lock before a blocker's
                            re-test, cleared under it by a waker that found nobody left
                            and the record lending to nobody */
    uint64_t cls;        /* its enum adaptive_class; set at initialisation, never written */
    /* The lending record (concurrency/lend.h). It is the lock's and
     * not its turnstile's: a turnstile is a thread's, here only while
     * threads sleep on the lock, and the record can lend after the
     * last of them is woken, to a thread on its way to take the lock
     * (concurrency/lendlock.lean). Guard: the lock's chain lock. */
    struct thread *inheritor; /* the thread the lock's sleepers lend to; THREAD_NONE nobody */
    uint64_t epri;            /* the level lent; a lower number is higher */
};

#define ADAPTIVE_INIT(cls) { THREAD_NONE, 0, 0, (cls), THREAD_NONE, 0 }
/* No lock: thread.ts_on of a thread that sleeps on none. */
#define ADAPTIVE_NONE ((struct adaptive *)0)

void adaptive_acquire(struct adaptive *l);
void adaptive_release(struct adaptive *l);
