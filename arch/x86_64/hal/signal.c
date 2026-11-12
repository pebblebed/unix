/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The signal frame (hal/signal.h). Trusted; axiom in
 * arch/x86_64/INVARIANTS.md ("hal/signal.c"), but for the frame's
 * placement and its copy to user memory (hal/sigframe.c, from
 * hal/sigframe.lean) and for what rt_sigreturn makes of a context
 * the user wrote (hal/sigreturn.c, from hal/sigreturn.lean), which
 * are emitted. The layouts are
 * Linux's for x86_64 (arch/x86/include/uapi/asm/sigcontext.h,
 * ucontext.h; syscall/ABI.md), because the handler and the libc's
 * restorer are Linux binaries' code. */
#include <stdbool.h>
#include <stdint.h>
#include "arch/x86_64/hal/signal.h"
#include "arch/x86_64/hal/sigframe_prims.h"
#include "arch/x86_64/hal/sigreturn_prims.h"
#include "arch/x86_64/hal/trap.h"
#include "arch/x86_64/hal/user.h"
#include "arch/x86_64/hal/fpu.h"
#include "arch/x86_64/boot/layout.h"
#include "threads/thread.h"
#include "syscall/syscall.h"
#include "lib/string.h"

#define REDZONE 128                     /* the SysV ABI's, below rsp */


#define UC_SIGCONTEXT_SS       2             /* UC_STRICT_RESTORE_SS: hal/sigreturn_prims.h */
#define SS_ONSTACK 1
#define SS_DISABLE 2

struct sigcontext {
    uint64_t r8, r9, r10, r11, r12, r13, r14, r15;
    uint64_t rdi, rsi, rbp, rbx, rdx, rax, rcx, rsp, rip, eflags;
    uint16_t cs, gs, fs, ss;
    uint64_t err, trapno, oldmask, cr2;
    uint64_t fpstate;
    uint64_t reserved1[8];
};

struct ucontext {
    uint64_t flags;
    uint64_t link;
    uint64_t ss_sp;
    int32_t ss_flags;
    int32_t pad;
    uint64_t ss_size;
    struct sigcontext mc;
    uint64_t sigmask;
};
_Static_assert(sizeof(struct ucontext) == SIGFRAME_UC_LEN, "the ucontext rt_sigreturn reads");

struct siginfo {
    int32_t signo, err, code, pad;
    union {
        uint64_t addr;                  /* si_addr, for a fault */
        struct {
            uint32_t pid, uid;          /* si_pid and si_uid, for a sent signal */
        } kill;
    } f;
    uint8_t rest[128 - 24];
};
_Static_assert(sizeof(struct siginfo) == 128, "siginfo");

struct rt_sigframe {
    uint64_t pretcode;
    struct ucontext uc;
    struct siginfo info;
};

_Static_assert(sizeof(struct rt_sigframe) == RT_SIGFRAME_SIZE, "the frame hal/sigframe.lean places");
_Static_assert(USER_TOP == UINT64_C(1) << 47, "sigframe.lean's USER_TOP");

/* Compose the frame at buf and the image at buf + (fp - fr), for
 * the emitted signal_frame_put (hal/sigframe.c), which has placed
 * them: fr + sizeof(struct rt_sigframe) + 8 <= fp and the image ends
 * within SIGFRAME_MAX bytes of fr (hal/sigframe.lean, frame_layout).
 * Kernel memory only. */
void signal_frame_fill(uint8_t *buf, const struct trap_frame *f, const struct thread *t,
                       const struct signal_delivery *d, uint64_t fr, uint64_t fp)
{
    memset(buf, 0, SIGFRAME_MAX);
    struct rt_sigframe *s = (struct rt_sigframe *)buf;
    s->pretcode = d->restorer;
    s->uc.flags = UC_SIGCONTEXT_SS | UC_STRICT_RESTORE_SS;
    s->uc.ss_sp = d->alt_sp;
    s->uc.ss_size = d->alt_size;
    s->uc.ss_flags = d->alt_size == 0 ? SS_DISABLE : d->alt_active ? SS_ONSTACK : 0;
    struct sigcontext *m = &s->uc.mc;
    m->r8 = f->r8; m->r9 = f->r9; m->r10 = f->r10; m->r11 = f->r11;
    m->r12 = f->r12; m->r13 = f->r13; m->r14 = f->r14; m->r15 = f->r15;
    m->rdi = f->rdi; m->rsi = f->rsi; m->rbp = f->rbp; m->rbx = f->rbx;
    m->rdx = f->rdx; m->rax = f->rax; m->rcx = f->rcx; m->rsp = f->rsp;
    m->rip = f->rip; m->eflags = f->rflags;
    m->cs = USER_CS; m->ss = USER_SS;
    m->err = d->error; m->trapno = d->trapno; m->oldmask = d->oldmask; m->cr2 = d->addr;
    m->fpstate = fp;
    s->uc.sigmask = d->oldmask;
    s->info.signo = (int32_t)d->sig;
    s->info.code = d->code;
    if (d->addr != 0) {
        s->info.f.addr = d->addr;
    } else {                                         /* a sent signal, or a fault at 0: both words 0 */
        s->info.f.kill.pid = d->pid;
        s->info.f.kill.uid = d->uid;
    }
    fpu_area_copy(buf + (fp - fr), t->fpu);          /* the live registers, saved first (fpu_sync) */
}

bool signal_frame_push(struct trap_frame *f, struct thread *t, const struct signal_delivery *d)
{
    if (d->handler >= USER_TOP)
        return false;
    /* Any value: the placement below it, its check against wrap and
     * the user half, and the copy out are signal_frame_put's. */
    uint64_t sp = d->on_alt ? d->alt_sp + d->alt_size : f->rsp - REDZONE;
    uint8_t buf[SIGFRAME_MAX];
    uint64_t fr = signal_frame_put(sp, buf, f, t, d);
    if (fr == 0)
        return false;
    fpu_area_init(t->fpu);                           /* the handler starts with the reset state, as Linux's does */

    f->rip = d->handler;
    f->rsp = fr;
    f->rdi = d->sig;
    f->rsi = fr + __builtin_offsetof(struct rt_sigframe, info);
    f->rdx = fr + __builtin_offsetof(struct rt_sigframe, uc);
    f->rax = 0;
    f->rflags &= ~(RFLAGS_DF | RFLAGS_TF);
    f->cs = USER_CS;
    f->ss = USER_SS;
    f->vector = 0;                                   /* not FRAME_SYSCALL: leave by iretq */
    return true;
}

uint64_t signal_frame_sp(const struct trap_frame *f)
{
    return f->rsp;
}

uint64_t signal_frame_fpstate(const uint8_t *uc)
{
    struct ucontext u;
    memcpy(&u, uc, sizeof u);
    return u.mc.fpstate;
}

/* rt_sigreturn's reads and writes, for the emitted
 * signal_frame_restore (hal/sigreturn.c, from hal/sigreturn.lean),
 * which decides what the frame's privileged words become. */
static struct ucontext uc_copy(const uint8_t *uc)
{
    struct ucontext u;
    memcpy(&u, uc, sizeof u);
    return u;
}

uint64_t sigctx_rip(const uint8_t *uc)
{
    return uc_copy(uc).mc.rip;
}

uint64_t sigctx_rflags(const uint8_t *uc)
{
    return uc_copy(uc).mc.eflags;
}

uint64_t sigctx_cs(const uint8_t *uc)
{
    return uc_copy(uc).mc.cs;
}

uint64_t sigctx_ss(const uint8_t *uc)
{
    return uc_copy(uc).mc.ss;
}

uint64_t sigctx_uc_flags(const uint8_t *uc)
{
    return uc_copy(uc).flags;
}

uint64_t sigctx_frame_rflags(const struct trap_frame *f)
{
    return f->rflags;
}

void sigctx_regs(struct trap_frame *f, const uint8_t *uc)
{
    struct ucontext u = uc_copy(uc);
    const struct sigcontext *m = &u.mc;
    f->r8 = m->r8; f->r9 = m->r9; f->r10 = m->r10; f->r11 = m->r11;
    f->r12 = m->r12; f->r13 = m->r13; f->r14 = m->r14; f->r15 = m->r15;
    f->rdi = m->rdi; f->rsi = m->rsi; f->rbp = m->rbp; f->rbx = m->rbx;
    f->rdx = m->rdx; f->rax = m->rax; f->rcx = m->rcx; f->rsp = m->rsp;
}

void sigctx_enter(struct trap_frame *f, uint64_t rip, uint64_t fl, uint64_t cs, uint64_t ss)
{
    f->rip = rip;
    f->rflags = fl;
    f->cs = cs;
    f->ss = ss;
    f->vector = 0;                                   /* leave by iretq: rcx and r11 are the context's */
}

void sigctx_mask(const uint8_t *uc, uint64_t *mask)
{
    *mask = uc_copy(uc).sigmask;
}
