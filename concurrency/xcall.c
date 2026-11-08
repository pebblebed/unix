/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Cross-calls; concurrency/xcall.h. Trusted.
 *
 * The mailbox is the wake list's protocol (scheduler/wakelist.lean)
 * over a request with one link per CPU: the initiator marks the link
 * PENDING, exchanges the request into the target's head, and stores
 * the old head in the link; the drainer exchanges the head out and
 * walks its private chain, waiting on a link that still reads PENDING,
 * which is one store by one CPU that is not preemptible meanwhile.
 * The drainer reads the link before it acknowledges, because the
 * acknowledgement that brings pending to zero lets the initiator
 * return and the request vanish with its stack frame. */
#include <stdbool.h>
#include "concurrency/xcall.h"
#include "concurrency/corelock_prims.h"
#include "arch/x86_64/hal/mmu.h"
#include "arch/x86_64/hal/smp.h"
#include "vm/space.h"
#include "arch/x86_64/hal/cpu_prims.h"
#include "threads/thread_prims.h"
#include "lib/panic.h"

#define XCALL_PENDING ((struct xcall *)1)

uint64_t xcall_test_slot[MAX_CPUS];
uint64_t xcall_count_slot[MAX_CPUS];

static void xcall_run(enum xcall_op op, uint64_t arg, uint64_t arg2)
{
    uint64_t me = cpu_id();
    switch (op) {
    case XCALL_TLB_FLUSH:
        tlb_flush_local_run(arg, arg2);
        break;
    case XCALL_TEST_COUNT:
        /* The stub may interrupt a waiting initiator's own drain on
         * this CPU, so the increment is atomic. */
        __atomic_fetch_add(&xcall_count_slot[me], 1, __ATOMIC_RELAXED);
        break;
    case XCALL_TEST_READ:
        xcall_test_slot[me] = *(volatile uint64_t *)arg;
        break;
    case XCALL_SPACE_LEAVE:
        if (ccb[me].space == (struct space *)arg)
            space_switch(&kernel_space);     /* masked, or preemption disabled: the initiator's own */
        break;
    }
    ccb[me].xcalls++;
}

void xcall_drain(void)
{
    uint64_t me = cpu_id();
    struct xcall *r = __atomic_exchange_n(&ccb[me].xcall_head, (struct xcall *)0, __ATOMIC_ACQ_REL);
    while (r != 0) {
        struct xcall *n;
        while ((n = __atomic_load_n(&r->next[me], __ATOMIC_ACQUIRE)) == XCALL_PENDING)
            pause();
        xcall_run(r->op, r->arg, r->arg2);
        __atomic_fetch_sub(&r->pending, 1, __ATOMIC_RELEASE);   /* r may be gone after this */
        r = n;
    }
}

void xcall2(enum xcall_op op, uint64_t arg, uint64_t arg2, uint64_t cpus)
{
    struct xcall req;
    preempt_disable();                       /* stay here; the push windows stay short */
    uint64_t me = cpu_id();
    uint64_t online = smp_online();
    uint64_t others = cpus & ~(UINT64_C(1) << me) & ((UINT64_C(1) << online) - 1);
    req.op = op;
    req.arg = arg;
    req.arg2 = arg2;
    req.pending = (uint64_t)__builtin_popcountll(others);
    for (uint64_t t = 0; t < online; t++) {
        if (!(others & (UINT64_C(1) << t)))
            continue;
        req.next[t] = XCALL_PENDING;
        struct xcall *old = __atomic_exchange_n(&ccb[t].xcall_head, &req, __ATOMIC_ACQ_REL);
        __atomic_store_n(&req.next[t], old, __ATOMIC_RELEASE);
    }
    for (uint64_t t = 0; t < online; t++)
        if (others & (UINT64_C(1) << t))
            smp_send_xcall(&ccb[t]);
    if (cpus & (UINT64_C(1) << me))
        xcall_run(op, arg, arg2);
    while (__atomic_load_n(&req.pending, __ATOMIC_ACQUIRE) != 0) {
        xcall_drain();
        pause();
    }
    preempt_enable();
}
