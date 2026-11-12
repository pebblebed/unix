/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from arch/x86_64/hal/fpu_defer.lean (and fpu_lazy.lean) by
 * `lake build fpu_gen`. Do not edit. The Lean files hold these four
 * bodies in the scheduler loop's own program, with fpu_sync before
 * its switch; the proof that a thread in ring 3 has its own registers
 * and the CPU no other thread's, though nothing is saved at the entry
 * from ring 3 (user_registers_defer, no_other_in_ring3); that a kernel
 * read of a thread's area reads its state (read_is_state); and that a
 * thread that is not running has its state in its area
 * (off_cpu_saved; under x86-TSO, fpu_defer_tso.lean).
 */
#include <stdbool.h>
#include <stdint.h>
#include "arch/x86_64/hal/fpu.h"
#include "arch/x86_64/hal/fpu_prims.h"

void fpu_sync(struct thread *t);
void fpu_user_return(struct thread *self);
void fpu_area_init(void *area);
void fpu_area_copy(void *dst, const void *src);

void fpu_sync(struct thread *t)
{
    bool was;
    uint64_t sf;
    struct thread *so;
    was = intr_disable();
    so = fpu_owner[cpu_id()].t;
    sf = fpu_mark_peek(t);
    if (so == t && sf == cpu_id() + 1) {
        fpu_fxsave(fpu_area_of(t));
    }
    intr_set(was);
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
    fpu_sync(self);
    fpu_mark_clear(self);
    fpu_image_reset(area);
}

void fpu_area_copy(void *dst, const void *src)
{
    struct thread *self;
    self = thread_self();
    fpu_sync(self);
    fpu_mark_clear(self);
    fpu_image_copy(dst, src);
}
