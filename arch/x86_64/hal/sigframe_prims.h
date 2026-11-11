/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The trusted side of the emitted hal/sigframe.c (hal/sigframe.lean
 * names each by the text of its call): the sizes, and the fill.
 * RT_SIGFRAME_SIZE is sizeof(struct rt_sigframe) (hal/signal.c
 * asserts it); SIGFRAME_MAX is the buffer the caller of
 * signal_frame_put gives it, and holds any placement: the frame, up
 * to 15 and 8 bytes of alignment, and the image. signal_frame_fill
 * composes the frame at buf and the thread's floating-point image at
 * buf + (fp - fr); it is given fr and fp as numbers, for the frame's
 * own fields, and touches no user memory. It is called with
 * fr + RT_SIGFRAME_SIZE + 8 <= fp and fp + FPU_AREA_SIZE - fr <=
 * SIGFRAME_MAX (sigframe.lean, frame_layout). */
#pragma once
#include <stdint.h>
#include "arch/x86_64/hal/fpu.h"

struct trap_frame;
struct thread;
struct signal_delivery;

#define RT_SIGFRAME_SIZE 440
#define SIGFRAME_MAX (RT_SIGFRAME_SIZE + 16 + 64 + FPU_AREA_SIZE)
_Static_assert(SIGFRAME_MAX == 1032, "sigframe.lean's SIGFRAME_MAX");
_Static_assert(FPU_AREA_SIZE == 512, "sigframe.lean's FPU_AREA_SIZE");

void signal_frame_fill(uint8_t *buf, const struct trap_frame *f, const struct thread *t,
                       const struct signal_delivery *d, uint64_t fr, uint64_t fp);

/* The emitted placement and copy (sigframe.c): the frame's user
 * address, never 0, with the frame and the image written at it; or
 * 0, with nothing a handler could be entered through, when the
 * placement below sp would wrap or end above USER_TOP or the write
 * faults. buf is SIGFRAME_MAX bytes of the caller's. */
uint64_t signal_frame_put(uint64_t sp, uint8_t *buf, const struct trap_frame *f, const struct thread *t,
                          const struct signal_delivery *d);
