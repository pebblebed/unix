/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from arch/x86_64/hal/sigframe.lean by `lake build
 * sigframe_gen`. Do not edit. The Lean file holds the placement of a
 * signal's frame below a stack pointer ring 3 chose, the proof that
 * no subtraction in it wraps and that the range copied out is below
 * that pointer, inside the user half and inside the kernel buffer
 * (frame_within, frame_layout), and the printer that produced this
 * text. x - (x) % (64) is x rounded down to 64. The fill is
 * hal/sigframe_prims.h (hal/signal.c).
 */
#include <stdint.h>
#include "arch/x86_64/hal/sigframe_prims.h"
#include "arch/x86_64/hal/user.h"
#include "arch/x86_64/hal/fpu.h"
#include "arch/x86_64/boot/layout.h"

uint64_t signal_frame_put(uint64_t sp, uint8_t *buf, const struct trap_frame *f, const struct thread *t, const struct signal_delivery *d);

uint64_t signal_frame_put(uint64_t sp, uint8_t *buf, const struct trap_frame *f, const struct thread *t, const struct signal_delivery *d)
{
    uint64_t left;
    uint64_t ret;
    uint64_t a;
    uint64_t fp;
    uint64_t b;
    uint64_t fr;
    uint64_t end;
    uint64_t u;
    uint64_t len;
    ret = 0;
    if (FPU_AREA_SIZE - 1 < sp) {
        a = sp - FPU_AREA_SIZE;
        fp = a - (a) % (64);
        if (RT_SIGFRAME_SIZE - 1 < fp) {
            b = fp - RT_SIGFRAME_SIZE;
            b = b - (b) % (16);
            if (7 < b) {
                fr = b - 8;
                end = fp + FPU_AREA_SIZE;
                if (end < USER_TOP + 1) {
                    signal_frame_fill(buf, f, t, d, fr, fp);
                    u = fr;
                    len = end - fr;
                    left = uaccess_copy_out((void *)u, buf, len);
                    if (left == 0) {
                        ret = fr;
                    }
                }
            }
        }
    }
    return ret;
}
