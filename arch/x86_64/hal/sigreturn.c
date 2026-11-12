/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from arch/x86_64/hal/sigreturn.lean by `lake build
 * sigreturn_gen`. Do not edit. The Lean file holds rt_sigreturn's
 * rewriting of a thread's ring-3 frame from a context the user
 * wrote, the proof that whatever that context holds the frame gets
 * an instruction pointer below USER_TOP, ring 3's selectors, and
 * flags with IF set, IOPL 0 and nothing but the ten flags ring 3
 * may set itself (restore_user), that a refused context changes
 * nothing (write_checked), and the printer that produced this text.
 * (raw) % (2 * F) - (raw) % (F) is raw & F. The reads and writes are
 * hal/sigreturn_prims.h (hal/signal.c).
 */
#include <stdbool.h>
#include <stdint.h>
#include "arch/x86_64/hal/sigreturn_prims.h"

bool signal_frame_restore(struct trap_frame *f, const uint8_t *uc, uint64_t *mask);

bool signal_frame_restore(struct trap_frame *f, const uint8_t *uc, uint64_t *mask)
{
    uint64_t rip;
    uint64_t raw;
    uint64_t ret;
    uint64_t fl;
    uint64_t cs;
    uint64_t ss;
    ret = 0;
    rip = sigctx_rip(uc);
    if (rip < USER_TOP) {
        raw = sigctx_rflags(uc);
        fl = RFLAGS_USER;
        fl = fl + (raw) % (2 * RFLAGS_CF) - (raw) % (RFLAGS_CF);
        fl = fl + (raw) % (2 * RFLAGS_PF) - (raw) % (RFLAGS_PF);
        fl = fl + (raw) % (2 * RFLAGS_AF) - (raw) % (RFLAGS_AF);
        fl = fl + (raw) % (2 * RFLAGS_ZF) - (raw) % (RFLAGS_ZF);
        fl = fl + (raw) % (2 * RFLAGS_SF) - (raw) % (RFLAGS_SF);
        fl = fl + (raw) % (2 * RFLAGS_TF) - (raw) % (RFLAGS_TF);
        fl = fl + (raw) % (2 * RFLAGS_DF) - (raw) % (RFLAGS_DF);
        fl = fl + (raw) % (2 * RFLAGS_OF) - (raw) % (RFLAGS_OF);
        fl = fl + (raw) % (2 * RFLAGS_AC) - (raw) % (RFLAGS_AC);
        fl = fl + (raw) % (2 * RFLAGS_ID) - (raw) % (RFLAGS_ID);
        cs = USER_CS;
        ss = USER_SS;
        sigctx_regs(f, uc);
        sigctx_enter(f, rip, fl, cs, ss);
        sigctx_mask(uc, mask);
        ret = 1;
    }
    return ret != 0;
}
