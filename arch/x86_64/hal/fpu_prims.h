/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The trusted primitives of hal/fpu.c, which is generated from
 * hal/fpu_defer.lean. Each is the C a `call` of that program names;
 * what the proof takes each to do to the model's words (`reg[c]`, CPU
 * c's x87, SSE and MXCSR state as one value; `area[t]`, thread t's
 * save area as one value) is beside it. The hardware facts are axiom
 * lines of arch/x86_64/INVARIANTS.md ("hal/fpu_prims.h").
 *
 *   fpu_fxsave(a)     FXSAVE64: area := reg of the executing CPU. The
 *                     model's load of reg and store of the area are
 *                     this one instruction; it runs masked (fpu_sync's
 *                     intr_disable), so the CPU is the one whose owner
 *                     word and whose index the test just read.
 *   fpu_fxrstor(a)    FXRSTOR64: reg of the executing CPU := area.
 *                     Faults in ring 0 only on a reserved MXCSR bit,
 *                     which no area holds (fpu_image.c refuses any
 *                     rt_sigreturn image with a reserved MXCSR bit;
 *                     every other image was written by FXSAVE64 or
 *                     is the reset image).
 *   fpu_area_of(t)    t's area, t->fpu; never NULL for a thread that
 *                     crosses to or from ring 3 (threads/thread_alloc.c
 *                     gives every thread its frame), checked.
 *   fpu_image_reset(a), fpu_image_copy(d, s)
 *                     the bytes of an area: the reset image, or
 *                     another area's, by memcpy (hal/fpu_image.c).
 *   thread_self()     (threads/thread_prims.h) the thread running
 *                     this code, the model's `self`: ccb.current
 *                     read with interrupts masked.
 *   fpu_owner[c].t    the model's owner[c]: the thread CPU c's
 *                     registers were last loaded from; a word per
 *                     CPU on a line of its own, zero at boot. Only
 *                     compared, never followed: the thread it names
 *                     may have ended.
 *   fpu_mark(t)       the model's fcpu[t], a word in t's area frame
 *                     past the image (the frame is a page, the image
 *                     512 bytes): the CPU the area was last loaded
 *                     on, plus one, or 0.
 *   fpu_mark_peek(t)  fcpu[t] read in fpu_sync, which is handed any
 *                     thread schedule switches from: 0, "loaded on no
 *                     CPU", for a thread with no area (a CPU's idle)
 *                     and for no thread, so the save's test fails and
 *                     no area is touched; the mark otherwise.
 *   fpu_mark_clear(t) fcpu[t] := 0. A thread with no area (a CPU's
 *                     idle, which never returns to ring 3) has no
 *                     mark, and the call does nothing: fpu_area_init
 *                     is called from such a context at boot, on a
 *                     start block.
 */
#pragma once
#include <stddef.h>
#include <stdint.h>
#include "arch/x86_64/hal/fpu.h"
#include "arch/x86_64/hal/intr.h"
#include "arch/x86_64/hal/page.h"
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

struct fpu_owner_slot {
    _Alignas(64) struct thread *t;
};
extern struct fpu_owner_slot fpu_owner[MAX_CPUS];

#define FPU_MARK_OFFSET FPU_AREA_SIZE
_Static_assert(FPU_MARK_OFFSET % sizeof(uint64_t) == 0 &&
               FPU_MARK_OFFSET + sizeof(uint64_t) <= PAGE_SIZE, "the mark is in the area's frame");

static inline uint64_t *fpu_mark(struct thread *t)
{
    return (uint64_t *)((uint8_t *)fpu_area_of(t) + FPU_MARK_OFFSET);
}

static inline uint64_t fpu_mark_peek(struct thread *t)
{
    if (t == NULL || t->fpu == NULL)
        return 0;
    return *fpu_mark(t);
}

static inline void fpu_mark_clear(struct thread *t)
{
    if (t != NULL && t->fpu != NULL)
        *fpu_mark(t) = 0;
}
