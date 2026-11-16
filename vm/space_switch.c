/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from vm/space_switch.lean by `lake build space_switch_gen`.
 * Do not edit. The Lean file holds the address-space switch, the
 * eviction's handler, the eviction and the last put as programs;
 * vm/space_switch_thm.lean the theorems of this text, an instruction
 * a step, each CPU a thread level and an interrupt level: when
 * space_evict(S) has returned no CPU is in S's mask, has S's root
 * loaded or recorded, or is inside a switch to or from S, so
 * space_destroy's check does not panic (evicted, mask_empty,
 * check_dead), on every run in which a stub starts only outside the
 * switch's masked stretch; vm/space_switch_masked.lean bounds that
 * stretch. The mask's read and the cross-call are call texts whose
 * models are in the Lean file; the primitives and the test-only
 * flags are vm/space_switch_prims.h. What stays trusted:
 * arch/x86_64/INVARIANTS.md, "vm/space_switch.c".
 */
#include <stdbool.h>
#include <stdint.h>
#include "vm/space.h"
#include "arch/x86_64/hal/mmu.h"
#include "vm/space_switch_prims.h"

void space_switch(struct space *T);
void space_leave(struct space *arg);
void space_evict(struct space *S);
void space_put(struct space *S);

void space_switch(struct space *T)
{
    struct ccb *me;
    uint64_t bit;
    bool was;
    struct space *old;
    me = this_ccb();
    bit = UINT64_C(1) << ccb_index(me);
    was = intr_disable();
    old = me->space;
    __atomic_fetch_or(&kernel_cpus, bit, __ATOMIC_SEQ_CST);
    __atomic_fetch_or(&T->cpus, bit, __ATOMIC_SEQ_CST);
    me->space = T;
    write_cr3(T->root);
    if (old != 0 && old != T) {
        __atomic_fetch_and(&old->cpus, ~bit, __ATOMIC_SEQ_CST);
    }
    intr_set(was);
}

void space_leave(struct space *arg)
{
    struct ccb *me;
    struct space *cur;
    me = this_ccb();
    cur = me->space;
    if (cur == arg) {
        space_switch(&kernel_space);
    }
}

void space_evict(struct space *S)
{
    uint64_t members;
    members = __atomic_load_n(&S->cpus, __ATOMIC_ACQUIRE);
    xcall(XCALL_SPACE_LEAVE, (uint64_t)S, members);
}

void space_put(struct space *S)
{
    uint64_t n;
    n = __atomic_fetch_sub(&S->refs, 1, __ATOMIC_ACQ_REL);
    if (n == 1) {
        space_evict(S);
        space_destroy(S);
    }
}
