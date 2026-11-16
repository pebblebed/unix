/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The cross-call handlers; concurrency/xcall.h. Trusted: the
 * enumeration in arch/x86_64/INVARIANTS.md. The protocol that calls
 * them is concurrency/xcall.c, generated from xcall.lean. */
#include "concurrency/xcall.h"
#include "concurrency/xcall_prims.h"
#include "arch/x86_64/hal/mmu.h"
#include "arch/x86_64/boot/layout.h"
#include "vm/space.h"

uint64_t xcall_test_slot[MAX_CPUS];
uint64_t xcall_count_slot[MAX_CPUS];
uint64_t xcall_user_flushes;

void xcall_run(enum xcall_op op, uint64_t arg, uint64_t arg2)
{
    uint64_t me = cpu_id();
    switch (op) {
    case XCALL_TLB_FLUSH:
        tlb_flush_local_run(arg, arg2);
        if (arg < USER_TOP)                  /* a count, for a test to read (files/mem.h) */
            __atomic_fetch_add(&xcall_user_flushes, 1, __ATOMIC_RELAXED);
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
        space_leave((struct space *)arg);    /* emitted, vm/space_switch.c; masked, or preemption
                                              * disabled: the initiator's own */
        break;
    }
    ccb[me].xcalls++;
}
