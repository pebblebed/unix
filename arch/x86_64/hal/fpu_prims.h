/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The trusted primitives of hal/fpu.c, which is generated from
 * hal/fpu_entry.lean. Each is the C a `call` of that program names;
 * what the proof takes each to do to the model's words (`reg[c]`, CPU
 * c's x87, SSE and MXCSR state as one value; `area[t]`, thread t's
 * save area as one value) is beside it. The hardware facts are axiom
 * lines of arch/x86_64/INVARIANTS.md ("hal/fpu_prims.h").
 *
 *   fpu_fxsave(a)     FXSAVE64: area := reg of the executing CPU. The
 *                     model's load of reg and store of the area are
 *                     this one instruction; it runs masked, so the
 *                     CPU is the one the thread entered on.
 *   fpu_fxrstor(a)    FXRSTOR64: reg of the executing CPU := area.
 *                     Faults in ring 0 only on a reserved MXCSR bit,
 *                     which no area holds (fpu_image.c cuts what
 *                     rt_sigreturn brings; every other image was
 *                     written by FXSAVE64).
 *   fpu_area_of(t)    t's area, t->fpu; never NULL for a thread that
 *                     crosses to or from ring 3 (threads/thread_alloc.c
 *                     gives every thread its frame), checked.
 *   fpu_image_reset(a), fpu_image_copy(d, s)
 *                     the bytes of an area: the reset image, or
 *                     another area's, by memcpy (hal/fpu_image.c).
 */
#pragma once
#include <stddef.h>
#include <stdint.h>
#include "arch/x86_64/hal/fpu.h"
#include "scheduler/ccb.h"
#include "threads/thread.h"
#include "threads/thread_prims.h"
#include "lib/panic.h"

static inline void fpu_fxsave(void *area)
{
    __asm__ volatile ("fxsave64 %0" : "=m"(*(uint8_t (*)[FPU_AREA_SIZE])area) : : "memory");
}

static inline void fpu_fxrstor(const void *area)
{
    __asm__ volatile ("fxrstor64 %0" : : "m"(*(const uint8_t (*)[FPU_AREA_SIZE])area) : "memory");
}

static inline void *fpu_area_of(struct thread *t)
{
    if (t->fpu == NULL)
        panic("thread %lu crosses to or from ring 3 with no fpu area", thread_tid(t));
    return t->fpu;
}

void fpu_image_reset(void *area);
void fpu_image_copy(void *dst, const void *src);
