/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from arch/x86_64/hal/sigreturn.lean by `lake build
 * sigreturn_gen`. Do not edit. The Lean file holds rt_sigreturn's
 * rewriting of a thread's ring-3 frame from a context the user
 * wrote, the proof that whatever that context holds the frame gets
 * an instruction pointer below USER_TOP, ring 3's selectors, and
 * flags with IF set, IOPL 0 and of the context's nothing but the
 * ten flags of Linux's FIX_EFLAGS (restore_user), that a refused
 * context changes nothing (write_checked), and the printer that
 * produced this text. (x) % (2 * F) - (x) % (F) is x & F, and
 * x - (x) % (4) is x & ~3. The reads and writes are
 * hal/sigreturn_prims.h (hal/signal.c).
 */
#include <stdbool.h>
#include <stdint.h>
#include "arch/x86_64/hal/sigreturn_prims.h"

bool signal_frame_restore(struct trap_frame *f, const uint8_t *uc, uint64_t *mask);

bool signal_frame_restore(struct trap_frame *f, const uint8_t *uc, uint64_t *mask)
{
    uint64_t rip;
    uint64_t ucs;
    uint64_t uss;
    uint64_t ucf;
    uint64_t raw;
    uint64_t cur;
    uint64_t ret;
    uint64_t strict;
    uint64_t fl;
    uint64_t cs;
    uint64_t ss;
    ret = 0;
    rip = sigctx_rip(uc);
    ucs = sigctx_cs(uc);
    uss = sigctx_ss(uc);
    ucf = sigctx_uc_flags(uc);
    strict = (ucf) % (2 * UC_STRICT_RESTORE_SS) - (ucf) % (UC_STRICT_RESTORE_SS);
    if (rip < USER_TOP && ucs - (ucs) % (4) == USER_CS - 3 && (strict == 0 || uss - (uss) % (4) == USER_SS - 3)) {
        raw = sigctx_rflags(uc);
        cur = sigctx_frame_rflags(f);
        fl = RFLAGS_USER;
        fl = fl + (raw) % (2 * RFLAGS_CF) - (raw) % (RFLAGS_CF);
        fl = fl + (raw) % (2 * RFLAGS_PF) - (raw) % (RFLAGS_PF);
        fl = fl + (raw) % (2 * RFLAGS_AF) - (raw) % (RFLAGS_AF);
        fl = fl + (raw) % (2 * RFLAGS_ZF) - (raw) % (RFLAGS_ZF);
        fl = fl + (raw) % (2 * RFLAGS_SF) - (raw) % (RFLAGS_SF);
        fl = fl + (raw) % (2 * RFLAGS_TF) - (raw) % (RFLAGS_TF);
        fl = fl + (raw) % (2 * RFLAGS_DF) - (raw) % (RFLAGS_DF);
        fl = fl + (raw) % (2 * RFLAGS_OF) - (raw) % (RFLAGS_OF);
        fl = fl + (raw) % (2 * RFLAGS_RF) - (raw) % (RFLAGS_RF);
        fl = fl + (raw) % (2 * RFLAGS_AC) - (raw) % (RFLAGS_AC);
        fl = fl + (cur) % (2 * RFLAGS_ID) - (cur) % (RFLAGS_ID);
        fl = fl + (cur) % (2 * RFLAGS_NT) - (cur) % (RFLAGS_NT);
        cs = USER_CS;
        ss = USER_SS;
        sigctx_regs(f, uc);
        sigctx_enter(f, rip, fl, cs, ss);
        sigctx_mask(uc, mask);
        ret = 1;
    }
    return ret != 0;
}
