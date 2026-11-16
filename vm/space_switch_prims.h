/* Copyright 2026 Pebblebed Management Company, LLC. */
/* vm/space_switch_prims.h: what the emitted vm/space_switch.c names
 * that is not emitted, each a `prim` or a call's text in
 * vm/space_switch.lean. Trusted; arch/x86_64/INVARIANTS.md,
 * "vm/space_switch.c", has the lines.
 *
 *   intr_disable(), intr_set(was)   the mask's two ends (hal/intr.h):
 *                     the model's `intr_off` and `intr_on`, and its
 *                     `masked` pcs between them.
 *   this_ccb(), ccb_index(me)       this CPU's control block and its
 *                     index (threads/thread_prims.h, scheduler/
 *                     ccb.h). The caller has
 *                     preemption off or interrupts masked, so the
 *                     CPU read before the mask is the CPU that
 *                     masks.
 *   me->space         ccb.space: this CPU's alone, read and written
 *                     plainly inside the mask; the handler's read is
 *                     masked or with preemption off.
 *   the locked OR and AND of bit `me` of a mask   one cell of the
 *                     model's `cpus`, exchanged; kernel_cpus is the
 *                     model's `join_kernel`, which no theorem reads.
 *   write_cr3(root)   the root load (hal/mmu_prims.h): the model's
 *                     store of `cr3[me]`.
 *   xcall(XCALL_SPACE_LEAVE, S, members)   concurrency/xcall.c: to
 *                     the model, a push to each member but this
 *                     CPU, the handler here if this CPU is one, and
 *                     the wait until no target owes.
 *   space_destroy(S)  vm/space_vm.c, emitted from vm/space.lean.
 *
 * The two flags below are for test-only kernels (the root Makefile's
 * build/widen/ and build/widen-unmasked/; PLAN.md, v7d and v7c2):
 * neither is defined in the shipped kernel, where this header adds
 * nothing to the emitted text. Under them the emitted text is
 * compiled again with three of its primitives replaced, by macros
 * that read the switch's own locals (`T`, `old`, `me`, `bit`,
 * `was`):
 *
 *   SPACE_SWITCH_WIDEN     after the root load, v7b's delay (PLAN.md,
 *     v7b, "FORCED") on a switch away from a user space with
 *     interrupts on at entry. A switch into another user space
 *     whose old space's count reached zero during the delay met
 *     another CPU's eviction there (the last put's own leave is
 *     into the kernel space): counted, and printed after the
 *     unmask. Before the leave, this CPU's bit must still be in the
 *     old mask: only this CPU clears it, so gone means a handler's
 *     nested switch left the space inside this one, and the leave
 *     would write a space whose destroy may have run (v7b's second
 *     window): a panic.
 *   SPACE_SWITCH_UNMASKED  the mask off: `was` is the flag as it
 *     stands and nothing is masked or restored, the switch as
 *     before v7b's mend. `make widen-bites` expects the boot test's
 *     eviction case to fail on it. */
#ifndef VM_SPACE_SWITCH_PRIMS_H
#define VM_SPACE_SWITCH_PRIMS_H

#include <stdbool.h>
#include <stdint.h>
#include "arch/x86_64/hal/intr.h"
#include "arch/x86_64/hal/mmu_prims.h"
#include "concurrency/xcall.h"
#include "scheduler/ccb.h"
#include "threads/thread_prims.h"
#include "vm/space.h"

#ifdef SPACE_SWITCH_WIDEN
#include "devices/console/console.h"
#include "lib/panic.h"

#define SPACE_SWITCH_WIDEN_SPIN 20000
static uint64_t widen_met;
/* This CPU's switch met an eviction in its delay: set inside the
 * switch, taken (an exchange: a stub's nested switch may take it
 * first, and then prints it) after the unmask. */
static bool widen_met_here[MAX_CPUS];

static inline void space_switch_widen_load(struct space *T, struct space *old, struct ccb *me,
                                           uint64_t bit, bool was)
{
    write_cr3(T->root);
    bool met = false;
    if (was && old != 0 && old != T && old != &kernel_space)
        for (volatile uint64_t i = 0; i < SPACE_SWITCH_WIDEN_SPIN; i++) {
            __builtin_ia32_pause();
            met |= T != &kernel_space && __atomic_load_n(&old->refs, __ATOMIC_ACQUIRE) == 0;
        }
    if (old != 0 && old != T && !(__atomic_load_n(&old->cpus, __ATOMIC_ACQUIRE) & bit))
        panic("space_switch: cpu %lu left space %lx inside its switch from it; the leave would write a space "
              "perhaps destroyed", ccb_index(me), (uint64_t)old);
    if (met)
        __atomic_store_n(&widen_met_here[ccb_index(me)], true, __ATOMIC_RELAXED);
}

static inline void space_switch_widen_unmask(bool was, struct ccb *me)
{
#ifndef SPACE_SWITCH_UNMASKED
    intr_set(was);
#else
    (void)was;
#endif
    if (__atomic_exchange_n(&widen_met_here[ccb_index(me)], false, __ATOMIC_RELAXED))
        printk("widen: eviction %lu met the switch's window on cpu %lu\n",
               __atomic_add_fetch(&widen_met, 1, __ATOMIC_RELAXED), ccb_index(me));
}

/* From here on the names are the emitted text's. */
#define write_cr3(root) space_switch_widen_load(T, old, me, bit, was)
#define intr_set(w) space_switch_widen_unmask((w), me)
#ifdef SPACE_SWITCH_UNMASKED
#define intr_disable() intr_enabled()
#endif

#else
#ifdef SPACE_SWITCH_UNMASKED
#error "SPACE_SWITCH_UNMASKED is for the widened test kernel alone"
#endif
#endif

#endif
