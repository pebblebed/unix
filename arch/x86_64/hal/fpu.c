/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from arch/x86_64/hal/fpu_lazy.lean (and fpu_entry.lean) by
 * `lake build fpu_gen`. Do not edit. The Lean files hold the entry
 * and return code as a program with these four bodies in it, the
 * proof that it refines the program that loads at every return
 * (lazy_refines), and the proof that that one is hal/fpu.lean's
 * machine: a thread in ring 3 has its own registers, on whichever
 * CPU, whatever ran between (user_registers_lazy).
 */
#include <stdint.h>
#include "arch/x86_64/hal/fpu.h"
#include "arch/x86_64/hal/fpu_prims.h"

void fpu_user_entered(void);
void fpu_user_return(struct thread *self);
void fpu_area_init(void *area);
void fpu_area_copy(void *dst, const void *src);

void fpu_user_entered(void)
{
    fpu_fxsave(fpu_area_of(this_ccb()->current));
}

void fpu_user_return(struct thread *self)
{
    struct thread *o;
    uint64_t f;
    o = fpu_owner[cpu_id()].t;
    f = *fpu_mark(self);
    if (o == self && f == cpu_id() + 1) {
        /* this CPU's registers are the thread's */
    } else {
        fpu_owner[cpu_id()].t = self;
        fpu_fxrstor(fpu_area_of(self));
        *fpu_mark(self) = cpu_id() + 1;
    }
}

void fpu_area_init(void *area)
{
    struct thread *self;
    self = thread_self();
    fpu_mark_clear(self);
    fpu_image_reset(area);
}

void fpu_area_copy(void *dst, const void *src)
{
    struct thread *self;
    self = thread_self();
    fpu_mark_clear(self);
    fpu_image_copy(dst, src);
}
