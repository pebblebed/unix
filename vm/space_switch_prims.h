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
 *   space_destroy(S)  vm/space_vm.c, emitted from vm/space.lean. */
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

#endif
