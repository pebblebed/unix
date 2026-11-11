/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from arch/x86_64/hal/fpu_entry.lean by `lake build fpu_gen`.
 * Do not edit. The Lean file holds the entry and return code as a
 * program with these four bodies in it, and the proof that every
 * state it reaches is a state of hal/fpu.lean's machine: a thread in
 * ring 3 has its own registers, on whichever CPU, whatever ran
 * between (user_registers_prog).
 */
#include <stdint.h>
#include "arch/x86_64/hal/fpu.h"
#include "arch/x86_64/hal/fpu_prims.h"

void fpu_user_entered(void);
void fpu_user_return(struct thread *t);
void fpu_area_init(void *area);
void fpu_area_copy(void *dst, const void *src);

void fpu_user_entered(void)
{
    fpu_fxsave(fpu_area_of(this_ccb()->current));
}

void fpu_user_return(struct thread *t)
{
    fpu_fxrstor(fpu_area_of(t));
}

void fpu_area_init(void *area)
{
    fpu_image_reset(area);
}

void fpu_area_copy(void *dst, const void *src)
{
    fpu_image_copy(dst, src);
}
