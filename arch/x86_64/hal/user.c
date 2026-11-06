/* Copyright 2026 Pebblebed Management Company, LLC. */
/* User mode: the C half of the crossings (hal/user.h), the copy
 * primitive's fix-up and the dispatcher's primitives. Trusted; axiom
 * in arch/x86_64/INVARIANTS.md ("hal/user.c").
 *
 * The ring-0 stack. An entry from ring 3 lands on the TSS's rsp0 (an
 * interrupt) or on ccb.kstack_top (a syscall); both are set to the
 * current thread's kernel stack top by user_return_prepare on every
 * return to ring 3, so a thread that was switched out in the kernel
 * and resumed on another CPU finds that CPU's TSS naming its stack
 * before its first instruction in ring 3. Idle never returns to ring
 * 3, so the two are stale only while no thread can enter.
 *
 * The space. A thread's space is set once at creation and loaded
 * lazily: user_return_prepare switches if this CPU has another root
 * loaded. A CPU keeps the last user root it loaded while it runs
 * kernel threads (every root carries the kernel half); space_evict
 * (vm/space.c) takes it back before a destroy.
 *
 * A fault in ring 3 is the thread's own: the handler runs in the
 * thread's context, unmasks and ends the thread. A fault in ring 0
 * is fatal unless it is below USER_TOP at a user-access site, where
 * the copy primitive's return value reports it (root INVARIANTS.md,
 * "Kernel-mode faults"; PLAN.md, item 10's decision). */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "arch/x86_64/hal/user.h"
#include "arch/x86_64/hal/trap.h"
#include "arch/x86_64/hal/cpu_prims.h"
#include "arch/x86_64/hal/intr.h"
#include "arch/x86_64/hal/mmu.h"
#include "arch/x86_64/hal/fpu.h"
#include "arch/x86_64/boot/layout.h"
#include "scheduler/ccb.h"
#include "scheduler/sched.h"
#include "threads/thread.h"
#include "threads/thread_prims.h"
#include "syscall/syscall.h"
#include "syscall/dispatch_prims.h"
#include "proc/proc.h"
#include "concurrency/corelock_prims.h"
#include "vm/kstack.h"
#include "devices/console/console.h"
#include "lib/panic.h"

/* RFLAGS bits the syscall entry needs clear (IA32_FMASK): interrupts
 * off until the frame is built, no single step, string moves upward,
 * and no alignment-check flag, which is SMAP's override. */
#define RFLAGS_TF (UINT64_C(1) << 8)
#define RFLAGS_IF (UINT64_C(1) << 9)
#define RFLAGS_DF (UINT64_C(1) << 10)
#define RFLAGS_AC (UINT64_C(1) << 18)

#define EFER_SCE  (UINT64_C(1) << 0)

#define VECTOR_PF 14

extern void syscall_entry(void);

uint64_t user_exited, user_exit_status, user_killed;

void syscall_init_cpu(void)
{
    wrmsr(IA32_EFER, rdmsr(IA32_EFER) | EFER_SCE);
    /* syscall: CS = STAR[47:32], SS = that + 8 (0x08, 0x10).
     * sysretq: CS = STAR[63:48] + 16 | 3, SS = STAR[63:48] + 8 | 3:
     * with 0x10 that is USER_CS 0x23 and USER_SS 0x1b (hal/gdt.c). */
    wrmsr(IA32_STAR, (UINT64_C(0x10) << 48) | (UINT64_C(0x08) << 32));
    wrmsr(IA32_LSTAR, (uint64_t)syscall_entry);
    wrmsr(IA32_FMASK, RFLAGS_IF | RFLAGS_TF | RFLAGS_DF | RFLAGS_AC);
    /* In the kernel GS_BASE is this CPU's CCB (cpu_set_percpu_base)
     * and KERNEL_GS_BASE is the user's base, zero; every crossing
     * swaps them (hal/user_entry.S, hal/entry.S). */
    wrmsr(IA32_KERNEL_GS_BASE, 0);
}

void syscall_glue(struct trap_frame *f)
{
    f->rax = syscall_dispatch(f->rax, f->rdi, f->rsi, f->rdx, f->r10, f->r8, f->r9);
}

struct trap_frame *user_frame(struct thread *t)
{
    return (struct trap_frame *)((uint8_t *)t->stack + KSTACK_SIZE) - 1;
}

void user_return_prepare(struct trap_frame *f)
{
    if ((f->cs & 3) != 3)
        panic("user_return_prepare: frame cs %lx is not ring 3", f->cs);
    proc_return_to_user(f);                    /* a group exit takes the thread here; a signal
                                                  rewrites f. It may unmask and the thread may
                                                  move, so the CPU is read after it */
    if (f->rip >= USER_TOP) {                  /* iretq or sysretq there would fault in ring 0 */
        intr_set(true);
        printk("user: thread %lu would return to %lx\n", thread_tid(this_ccb()->current), f->rip);
        if (this_ccb()->current->proc != NULL)
            proc_fault_exit(SIGSEGV);
        thread_exit();
    }
    struct ccb *c = this_ccb();
    struct thread *t = c->current;
    if (t->space == 0 || t->stack == 0)
        panic("thread %lu returns to ring 3 with no space or no stack", thread_tid(t));
    if (c->preempt_count != 0)
        panic("thread %lu returns to ring 3 with preemption disabled", thread_tid(t));
    uint64_t top = (uint64_t)t->stack + KSTACK_SIZE;
    tss_set_rsp0(top);
    c->kstack_top = top;
    if (c->space != t->space)
        space_switch(t->space);                /* masked: the entry code's state */
    fpu_user_return(t);                        /* the area to the registers */
    wrmsr(IA32_FS_BASE, t->fs_base);           /* the thread's TLS base (arch_prctl) */
}

void user_fault(struct trap_frame *f)
{
    struct thread *t = this_ccb()->current;
    uint64_t va = read_cr2();                  /* before anything else can fault */
    intr_set(true);                            /* the thread's own context from here */
    uint64_t sig = f->vector == VECTOR_PF ? SIGSEGV : f->vector == 6 ? SIGILL :
                   f->vector == 0 || f->vector == 16 || f->vector == 19 ? SIGFPE :
                   f->vector == 17 ? SIGBUS : SIGSEGV;
    if (t->proc != NULL &&
        proc_fault_signal(sig, f->vector == VECTOR_PF ? va : f->rip, f->error, f->vector, f)) {
        intr_disable();                        /* a handler takes it: back through the entry code */
        return;
    }
    if (f->vector == VECTOR_PF)
        printk("user: thread %lu killed by a page fault at %lx, rip %lx\n", thread_tid(t), va, f->rip);
    else
        printk("user: thread %lu killed by exception %lu (%s), rip %lx\n", thread_tid(t), f->vector,
               trap_exception_name(f->vector), f->rip);
    if (t->proc != NULL)
        proc_fault_exit(sig);                  /* the group dies with the signal */
    __atomic_fetch_add(&user_killed, 1, __ATOMIC_ACQ_REL);
    thread_exit();
}

/* The fix-up table: a user-access site and where its faulting
 * instruction continues (hal/user_entry.S; the section is gathered by
 * boot/kernel.ld). */
struct uaccess_site {
    uint64_t site;
    uint64_t landing;
};
extern const struct uaccess_site uaccess_fixup_start[], uaccess_fixup_end[];

bool uaccess_fixup(struct trap_frame *f)
{
    if (read_cr2() >= USER_TOP)
        return false;
    for (const struct uaccess_site *s = uaccess_fixup_start; s < uaccess_fixup_end; s++) {
        if (s->site == f->rip) {
            f->rip = s->landing;
            return true;
        }
    }
    return false;
}

/* --- The copies: the sites with the thread's space installed ------- */

uint64_t uaccess_copy_in_raw(void *dst, const void *src, uint64_t n);
uint64_t uaccess_copy_out_raw(void *dst, const void *src, uint64_t n);

/* The thread's own user half, on this CPU, for the duration: the
 * same lazy install as the return to ring 3, held by preemption off
 * so the CPU does not change under the copy. A thread with no space
 * (the boot exercise's kernel thread probing a space it loaded
 * itself) keeps what the CPU has. */
static void uaccess_enter(void)
{
    preempt_disable();
    struct thread *t = this_ccb()->current;
    if (t->space != 0 && this_ccb()->space != t->space)
        space_switch(t->space);
}

static void uaccess_leave(void)
{
    preempt_enable();
}

uint64_t uaccess_copy_in(void *dst, const void *src, uint64_t n)
{
    uaccess_enter();
    uint64_t left = uaccess_copy_in_raw(dst, src, n);
    uaccess_leave();
    return left;
}

uint64_t uaccess_copy_out(void *dst, const void *src, uint64_t n)
{
    uaccess_enter();
    uint64_t left = uaccess_copy_out_raw(dst, src, n);
    uaccess_leave();
    return left;
}

/* --- write's primitive (syscall/dispatch_prims.h) ------------------ */

uint64_t sys_write_user(uint64_t p, uint64_t n)
{
    char buf[SYS_WRITE_MAX + 1];
    uint64_t left = uaccess_copy_in(buf, (const void *)p, n);
    if (left != 0)
        return left;
    buf[n] = 0;
    printk("%s", buf);
    return 0;
}

/* sys_exit and the process primitives are proc/proc.c's. */
