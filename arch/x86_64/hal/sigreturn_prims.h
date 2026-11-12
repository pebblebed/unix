/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The trusted side of the emitted hal/sigreturn.c (hal/sigreturn.lean
 * names each by the text of its call): the numbers, and the reads of
 * the user's context and the writes of the thread's frame, which are
 * hal/signal.c's. uc is the kernel's copy of the ucontext
 * (SIGFRAME_UC_LEN bytes), never user memory.
 *
 *   sigctx_rip, sigctx_rflags   the copy's rip and eflags.
 *   sigctx_regs(f, uc)          the sixteen general registers, from
 *                               the copy to the frame; no other word
 *                               of the frame.
 *   sigctx_enter(f, rip, fl, cs, ss)
 *                               the frame's rip, rflags, cs and ss as
 *                               given, and the frame marked to leave
 *                               by the interrupt return. Called with
 *                               what sigreturn.lean's restore_user
 *                               says of the four.
 *   sigctx_mask(uc, mask)       *mask = the copy's uc_sigmask.
 */
#pragma once
#include <stdbool.h>
#include <stdint.h>
#include "arch/x86_64/hal/user.h"
#include "arch/x86_64/boot/layout.h"

struct trap_frame;

/* The flags ring 3 may set by sigreturn, as it may by popf: the
 * arithmetic flags, TF, DF, AC and ID. IF stays set, IOPL 0, and the
 * rest clear. */
#define RFLAGS_CF UINT64_C(0x1)
#define RFLAGS_PF UINT64_C(0x4)
#define RFLAGS_AF UINT64_C(0x10)
#define RFLAGS_ZF UINT64_C(0x40)
#define RFLAGS_SF UINT64_C(0x80)
#define RFLAGS_TF UINT64_C(0x100)
#define RFLAGS_DF UINT64_C(0x400)
#define RFLAGS_OF UINT64_C(0x800)
#define RFLAGS_AC UINT64_C(0x40000)
#define RFLAGS_ID UINT64_C(0x200000)

_Static_assert((RFLAGS_CF | RFLAGS_PF | RFLAGS_AF | RFLAGS_ZF | RFLAGS_SF | RFLAGS_TF | RFLAGS_DF |
                RFLAGS_OF | RFLAGS_AC | RFLAGS_ID) == UINT64_C(0x240dd5), "the ten flags");
_Static_assert(RFLAGS_CF == 1 && RFLAGS_PF == 4 && RFLAGS_AF == 16 && RFLAGS_ZF == 64 && RFLAGS_SF == 128 &&
               RFLAGS_TF == 256 && RFLAGS_DF == 1024 && RFLAGS_OF == 2048 && RFLAGS_AC == 262144 &&
               RFLAGS_ID == 2097152, "sigreturn.lean's flags");
_Static_assert(RFLAGS_USER == 514, "sigreturn.lean's RFLAGS_USER");
_Static_assert(USER_CS == 35 && USER_SS == 27, "sigreturn.lean's selectors");
_Static_assert(USER_TOP == UINT64_C(1) << 47, "sigreturn.lean's USER_TOP");

uint64_t sigctx_rip(const uint8_t *uc);
uint64_t sigctx_rflags(const uint8_t *uc);
void sigctx_regs(struct trap_frame *f, const uint8_t *uc);
void sigctx_enter(struct trap_frame *f, uint64_t rip, uint64_t fl, uint64_t cs, uint64_t ss);
void sigctx_mask(const uint8_t *uc, uint64_t *mask);
