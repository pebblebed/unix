/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Cross-calls: one CPU asks a set of others to each run a handler in
 * interrupt context and acknowledge, and waits for every
 * acknowledgement (concurrency/INVARIANTS.md, "Cross-call" and
 * "Cross-calls (the Solaris discipline)"). The protocol, xcall_issue,
 * xcall_poll and xcall_drain, is concurrency/xcall.c, generated from
 * xcall2.lean and proved there and in the modules beside it; the handlers are the enumerated set in
 * arch/x86_64/INVARIANTS.md (concurrency/xcall_handlers.c, trusted). */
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
 * target's mailbox at once. op, arg and arg2 are written before the
 * first push and read by a target before it acknowledges; done counts
 * acknowledgements, and the acknowledgement is a target's last access
 * to the request (xcall2.lean, no_use_after_return). */
struct xcall {
    enum xcall_op op;
    uint64_t arg;
    uint64_t arg2;
    uint64_t done;                   /* targets that have acknowledged */
    struct xcall *next[MAX_CPUS];
};

/* An empty mailbox and the end of a chain; and the link of a request
 * that is on a mailbox with its link not yet written, which is no
 * request's address. */
#define XCALL_NONE         ((struct xcall *)0)
#define XCALL_LINK_PENDING ((struct xcall *)1)

/* The protocol on a request the caller owns: push it onto each online
 * member of cpus but this CPU, with interrupts masked from each
 * exchange to its link's store (xcall_irq.lean: unmasked, two CPUs
 * calling each other can each take the cross-call interrupt there and
 * wait on the other for ever), send each the cross-call IPI, run the
 * handler here if this CPU is a member, and wait, draining this CPU's
 * mailbox, until every push is acknowledged. Preemption is off for
 * the call. */
void xcall_issue(struct xcall *r, enum xcall_op op, uint64_t arg, uint64_t arg2, uint64_t cpus);

/* Run op(arg, arg2) on every CPU in the set cpus (bit c for CPU c): on
 * this CPU directly, if it is in the set, and on each other member that
 * is online through its mailbox and the cross-call IPI. Returns after
 * every member has run it, with acquire ordering after each member's
 * acknowledgement, so the caller observes the handlers' effects. Any
 * context that holds no core lock (concurrency/INVARIANTS.md,
 * "Cross-calls": a target that waits for the caller's core lock with
 * interrupts masked never takes the interrupt): while waiting this
 * CPU drains its own mailbox, so two CPUs calling each other at once
 * both complete, masked or not. Adaptive locks may be held. The
 * request is this frame's, which is what the proof's "an agent's
 * request is its own" stands for: preemption is off while it is
 * published, and nothing reads it after xcall_issue returns. */
static inline void xcall2(enum xcall_op op, uint64_t arg, uint64_t arg2, uint64_t cpus)
{
    struct xcall req;
    xcall_issue(&req, op, arg, arg2, cpus);
}
static inline void xcall(enum xcall_op op, uint64_t arg, uint64_t cpus) { xcall2(op, arg, 0, cpus); }

/* Drain this CPU's mailbox and run each request's handler, then
 * acknowledge it. The cross-call stub's body, called masked. */
void xcall_drain(void);

/* The same drain as a waiting initiator runs it, from xcall_issue with
 * preemption disabled: masked from before its exchange to the end of
 * the chain it took (concurrency/xcall2.lean, `poll`). */
void xcall_poll(void);

/* Per-CPU words for the two test handlers. */
extern uint64_t xcall_test_slot[MAX_CPUS];   /* the shootdown exercise's reads: one writer at a time */
/* The flush handler's runs for a run of a user half (its base below
 * USER_TOP), on every CPU together, since boot: one for each member
 * of a space's set a shootdown reached, the initiator included.
 * Atomic; for a test to read (files/mem.h, MEM_GETTOUCH). */
extern uint64_t xcall_user_flushes;
extern uint64_t xcall_count_slot[MAX_CPUS];  /* the count op's, incremented by every round of every thread */
