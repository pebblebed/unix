/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Cross-calls: one CPU asks a set of others to each run a handler in
 * interrupt context and acknowledge, and waits for every
 * acknowledgement (concurrency/INVARIANTS.md, "Cross-call" and
 * "Cross-calls (the Solaris discipline)"). Trusted C until the
 * protocol is proved (PLAN.md, proof backlog); the handlers are the
 * enumerated set in arch/x86_64/INVARIANTS.md. */
#pragma once
#include <stdint.h>
#include "scheduler/ccb.h"

/* The handlers. Each is bounded, takes no lock, blocks nowhere and
 * initiates no cross-call (root INVARIANTS.md, "Stub"). */
enum xcall_op {
    XCALL_TLB_FLUSH,        /* tlb_flush_local_run(arg, arg2): vm's shootdown of a run of pages */
    XCALL_TEST_COUNT,       /* xcall_count_slot[this cpu]++: the boot exercise's busy threads,
                               concurrently with everything else */
    XCALL_TEST_READ,        /* xcall_test_slot[this cpu] = *(uint64_t *)arg: the shootdown exercise */
    XCALL_SPACE_LEAVE,      /* if this CPU has space arg loaded, load the kernel space: vm/space.c's
                               space_evict, before a destroy */
};

/* A request: on the initiator's stack for the duration of the call.
 * next[c] links it on CPU c's mailbox, so one request is on every
 * target's mailbox at once. */
struct xcall {
    enum xcall_op op;
    uint64_t arg;
    uint64_t arg2;
    uint64_t pending;                /* targets that have not acknowledged */
    struct xcall *next[MAX_CPUS];
};

/* Run op(arg) on every CPU in the set cpus (bit c for CPU c): on this
 * CPU directly, if it is in the set, and on each other member that is
 * online through its mailbox and the cross-call IPI. Returns after
 * every member has run it, with acquire ordering after each member's
 * release, so the caller observes the handlers' effects. Any context:
 * preemption is disabled for the duration, and while waiting this CPU
 * drains its own mailbox, so two CPUs calling each other at once both
 * complete, masked or not. */
void xcall2(enum xcall_op op, uint64_t arg, uint64_t arg2, uint64_t cpus);
static inline void xcall(enum xcall_op op, uint64_t arg, uint64_t cpus) { xcall2(op, arg, 0, cpus); }

/* Drain this CPU's mailbox and run each request's handler, then
 * acknowledge it. The cross-call stub's body; also run by a waiting
 * initiator. Masked, or with preemption disabled. */
void xcall_drain(void);

/* Per-CPU words for the two test handlers. */
extern uint64_t xcall_test_slot[MAX_CPUS];   /* the shootdown exercise's reads: one writer at a time */
extern uint64_t xcall_count_slot[MAX_CPUS];  /* the count op's, incremented by every round of every thread */
