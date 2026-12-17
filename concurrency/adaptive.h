/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The adaptive lock: mutual exclusion above the scheduler core, holder
 * preemptible, waiters spin while the holder runs and block on the
 * lock's turnstile otherwise, lending the holder their priority
 * (concurrency/INVARIANTS.md, "Adaptive lock", "Priority is lent";
 * PLAN.md, "Locks", "Wait queues", "Blocking across CPUs").
 * Implemented by gatelock2.c, generated from gatelock2.lean (the
 * hand-off lock, since the switch of PEB-1144: a gate word a thread
 * takes before it may try the owner word, handed by a release to a
 * waiter that has lost), whose family proves mutual exclusion, the
 * waiter's bounds and the counts of loans under sequential
 * consistency; what is not proved of it, and what of the previous
 * lock's x86-TSO theorems does not carry, is in
 * concurrency/INVARIANTS.md.
 * Never taken in interrupt context, while masked, or holding a core
 * lock, and only by a thread: the owner word is the holder's id and
 * THREAD_NONE is free, so a caller whose ccb.current is still
 * THREAD_NONE (before the scheduler is up) must not take one. Lock class and rank: registered
 * per instance in concurrency/LOCKORDER. The link binds every caller of
 * the two functions below to concurrency/lockorder.c's checks of that
 * order, which then call these; gatelock2.c is built as emitted
 * (concurrency/lockorder.h). */
#pragma once
#include <stdint.h>
#include "threads/thread.h"

struct turnstile;

/* The adaptive classes, in the order concurrency/LOCKORDER gives
 * them: by layer, outermost first, then by rank. A thread that holds
 * a lock of one class takes only locks of later classes (equal-rank
 * pairs — pipe/unixname, tmpfs/tmpnode, kva/space — never nest), so
 * a thread asleep on one lock while it holds another sleeps on the
 * later class's. A lock's chain index is its class's plus one
 * (gatelock2.c, adaptive_chain; gatelock2.h), which carries that
 * order to the sleepq locks of the turnstile chains: the walk that
 * lends takes a second chain lock only above its own (gatelock2.c,
 * adaptive_chain_asleep). A new class is added here and in LOCKORDER
 * together. */
enum adaptive_class {
    ADAPTIVE_PROC,      /* proc 0 */
    ADAPTIVE_MM,        /* proc 1 */
    ADAPTIVE_FD,        /* files 0 */
    ADAPTIVE_FS,        /* files 1 */
    ADAPTIVE_FILE,      /* files 2 */
    ADAPTIVE_PIPE,      /* files 3 */
    ADAPTIVE_UNIXNAME,  /* files 3 */
    ADAPTIVE_EPOLL,     /* files 4 */
    ADAPTIVE_MOUNT,     /* files 5 */
    ADAPTIVE_FUSE,      /* files 6 */
    ADAPTIVE_TMPFS,     /* files 7 */
    ADAPTIVE_TMPNODE,   /* files 7 */
    ADAPTIVE_BLK,       /* files 8 */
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
    struct thread *gate;  /* the gate: the thread that may next try the owner word,
                             THREAD_NONE free; taken by CAS, handed by a release to a
                             waiter that has lost, freed by exchange (gatelock2.c) */
    struct turnstile *ts; /* the active turnstile while any thread is blocked here, else
                             TURNSTILE_NONE; written under the chain lock */
    uint64_t waiters;    /* 1 while a thread may be blocked on the turnstile or the lock
                            lends; set under the chain lock before a blocker's re-test,
                            cleared under it by a waker that found nobody left */
    uint64_t cls;        /* its enum adaptive_class; set at initialisation, never written */
    /* The lending record (concurrency/lend.h). Guard: this lock's
     * chain lock. Written by lend.c alone, called by gatelock2.c. */
    struct thread *inheritor; /* the thread this lock lends to; THREAD_NONE nobody */
    uint64_t epri;            /* the level it lends; a lower number is higher */
};

/* How every lock is born: free, its gate free, no turnstile, no
 * waiter, lending to nobody. The lending record's theorems begin from that record
 * (concurrency/lend.lean's initial state), and a lock whose
 * inheritor word held anything else would give back a level nobody
 * lent. tools/adaptiveinit.py, in every build, checks that each
 * object of this type, or of a type that holds one, is initialised
 * by this macro in the source, and that no other text writes a
 * whole lock or its record's two words. */
#define ADAPTIVE_INIT(cls) { THREAD_NONE, THREAD_NONE, 0, 0, (cls), THREAD_NONE, 0 }

void adaptive_acquire(struct adaptive *l);
void adaptive_release(struct adaptive *l);
