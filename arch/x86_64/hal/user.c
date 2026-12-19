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
 * The space. A thread's space is set at creation, by exec, and
 * cleared when it leaves its group (proc.c), and is loaded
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
#include "arch/x86_64/hal/uaccess_wrap_prims.h"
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
#include "files/sock.h"
#include "files/fuse.h"
#include "syscall/dispatch_prims.h"
#include "proc/proc.h"
#include "concurrency/corelock_prims.h"
#include "vm/kstack.h"
#include "vm/space.h"
#include "devices/console/console.h"
#include "lib/panic.h"

/* RFLAGS bits the syscall entry needs clear (IA32_FMASK): interrupts
 * off until the frame is built, no single step, string moves upward,
 * no alignment-check flag, which is SMAP's override, and no
 * nested-task flag: ring 3 can set NT with popfq, and an iretq made
 * with NT set faults in ring 0 (a call that leaves by the interrupt
 * return, into a signal's handler or a new image; user/t_sigret.c's
 * "nt" panicked the kernel before this). Linux masks it likewise. */
#define RFLAGS_TF (UINT64_C(1) << 8)
#define RFLAGS_IF (UINT64_C(1) << 9)
#define RFLAGS_DF (UINT64_C(1) << 10)
#define RFLAGS_NT (UINT64_C(1) << 14)
#define RFLAGS_AC (UINT64_C(1) << 18)

#define EFER_SCE  (UINT64_C(1) << 0)

#define VECTOR_PF 14
#define PF_ERR_WRITE (UINT64_C(1) << 1)   /* the page fault's error code: the access was a write, */
#define PF_ERR_FETCH (UINT64_C(1) << 4)   /* an instruction fetch */

extern void syscall_entry(void);

uint64_t user_exited, user_exit_status, user_killed;

void syscall_init_cpu(void)
{
    wrmsr(IA32_EFER, rdmsr(IA32_EFER) | EFER_SCE);
    /* syscall: CS = STAR[47:32], SS = that + 8 (0x08, 0x10).
     * sysretq: CS = STAR[63:48] + 16, SS = STAR[63:48] + 8. Intel
     * sets both RPLs to 3; AMD does not set SS's, and an interrupt
     * from ring 3 would save SS 0x18, which its iretq faults on. So
     * the base has RPL 3 itself: with 0x13 (the kernel data selector
     * 0x10 | 3) both vendors load USER_CS 0x23 and USER_SS 0x1b
     * (hal/gdt.c). */
    wrmsr(IA32_STAR, (UINT64_C(0x13) << 48) | (UINT64_C(0x08) << 32));
    wrmsr(IA32_LSTAR, (uint64_t)syscall_entry);
    wrmsr(IA32_FMASK, RFLAGS_IF | RFLAGS_TF | RFLAGS_DF | RFLAGS_NT | RFLAGS_AC);
    /* In the kernel GS_BASE is this CPU's CCB (cpu_set_percpu_base)
     * and KERNEL_GS_BASE is the user's base, zero; every crossing
     * swaps them (hal/user_entry.S, hal/entry.S). */
    wrmsr(IA32_KERNEL_GS_BASE, 0);
}

void syscall_glue(struct trap_frame *f)
{
    thread_self()->sys_nr = f->rax + 1;        /* the number, for a restart (proc/signal.c) */
    thread_self()->io_progress = 0;
    thread_self()->sys_serial++;               /* which call: a frame read is one call's (files/netdev_glue.c) */
    bool reading = f->rax == SYS_read || f->rax == SYS_readv;
    f->rax = syscall_dispatch(f->rax, f->rdi, f->rsi, f->rdx, f->r10, f->r8, f->r9);
    /* A readv can fault between vectors. Finish any staged receive
     * here, after the last vector, even on that path. */
    if (reading && thread_self()->sock_serial == thread_self()->sys_serial)
        f->rax = inet_read_done(f->rax);
    if (reading && thread_self()->fuse_npages)
        fuse_read_done();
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
        printk("user: thread %lu would return to %lx\n", thread_tid(thread_self()), f->rip);
        if (thread_self()->proc != NULL)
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
    fpu_user_return(t);                        /* the area to the registers, unless they are live */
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
    uint64_t answer = SPACE_FAULT_NO;
    if (f->vector == VECTOR_PF && t->space && va < USER_TOP) {
        uint64_t page = va & ~(PAGE_SIZE - 1);
        uint64_t kind = ((f->error & PF_ERR_WRITE) ? SPACE_FAULT_WRITE : 0) |
                        ((f->error & PF_ERR_FETCH) ? SPACE_FAULT_EXEC : 0);
        answer = space_fault(t->space, page, kind);
        if ((answer == SPACE_FAULT_ABSENT || answer == SPACE_FAULT_NOMEM ||
             (answer == SPACE_FAULT_NO && (kind & SPACE_FAULT_WRITE))) && t->proc)
            answer = proc_fault(t->proc->mm, page, kind);
        else if (answer == SPACE_FAULT_NO)
            answer = SPACE_FAULT_DENIED;
        if (answer == SPACE_FAULT_BUS)
            sig = SIGBUS;
    }
    if (answer == SPACE_FAULT_OK || answer == SPACE_FAULT_INTERRUPTED) {
        intr_disable();                        /* the page is the thread's now (copy-on-write), or the
                                                  fault was stale: the instruction runs again */
        return;
    }
    if (answer == SPACE_FAULT_NOMEM) {
        /* A write the program may make, and no frame for its page:
         * the process dies with SIGKILL, which no handler takes, as
         * under the reference kernel's OOM killer (PLAN.md, m5). The
         * fault took nothing; the exit gives back what the process
         * holds. */
        printk("user: thread %lu killed: no frame for its write at %lx, rip %lx\n", thread_tid(t), va, f->rip);
        if (t->proc != NULL)
            proc_fault_exit(SIGKILL);
        __atomic_fetch_add(&user_killed, 1, __ATOMIC_ACQ_REL);
        thread_exit();
    }
    if (t->proc != NULL &&
        proc_fault_signal(sig, f->vector == VECTOR_PF ? va : f->rip, f->error, f->vector, answer == SPACE_FAULT_DENIED, f)) {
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

/* The fix-up table's walk, uaccess_fixup, is emitted
 * (hal/uaccess_fixup.c, from hal/uaccess_fixup.lean: its answer is
 * hal/uaccess.lean's `fixup` over the table). */

/* --- The copies: the sites with the thread's space installed ------- */

/* uaccess_copy_in and uaccess_copy_out are emitted
 * (hal/uaccess_wrap.c, from hal/uaccess_wrap.lean); these are what
 * they call around the raw routines (hal/uaccess_wrap_prims.h). */

/* The thread's own user half, on this CPU, for the duration: the
 * same lazy install as the return to ring 3, held by preemption off
 * so the CPU does not change under the copy. A thread of a group
 * with no space has left the group (proc.c clears it at the leave):
 * a copy then is a bug, named. A thread with no space and no group
 * (the boot exercise's kernel thread probing a space it loaded
 * itself) keeps what the CPU has. */
void uaccess_enter(void)
{
    preempt_disable();
    struct thread *t = this_ccb()->current;
    if (t->space == 0 && t->proc != NULL)
        panic("thread %lu copies user memory after leaving its group",
              thread_tid(t));
    if (t->space != 0 && this_ccb()->space != t->space)
        space_switch(t->space);
}

/* The leave after a copy, and whether a fault it met may be an
 * untouched or a copy-on-write page's to mend and try again: the thread has a space,
 * and the caller did not have preemption off already (then the
 * fault-in, which takes the space's lock, is not ours to call).
 * Read before the leave: preemption is off, the block is this
 * CPU's. */
uint64_t uaccess_leave_retry(void)
{
    struct thread *t = this_ccb()->current;
    bool nested = this_ccb()->preempt_count > 1;
    bool again = t->space != 0 && !nested;
    preempt_enable();
    return again;
}

/* A copy out that faulted may have met a copy-on-write page or an
 * untouched one: the
 * kernel's write faults there as a user's does (CR0.WP), the site's
 * landing reports it, and here, in thread context with preemption on
 * again, the pages are made the thread's own (space_fault_in) for
 * the emitted wrapper to copy once more, whole: its bytes are the
 * caller's and have not changed. A page can be shared again between
 * the two only by a fork of the same space meanwhile, so the tries
 * are few; UACCESS_COW_TRIES bounds them. Called only after
 * uaccess_leave_retry said 1, so the thread has a space. */
uint64_t uaccess_fault_in(void *dst, uint64_t n)
{
    struct thread *t = thread_self();
    return t->proc ? proc_fault_in((uintptr_t)dst, n, SPACE_FAULT_WRITE) :
                     space_fault_in(t->space, (uintptr_t)dst, n, SPACE_FAULT_WRITE, NULL) == SPACE_FAULT_OK;
}

/* A copy in that faulted may have met an untouched page (vm/space.h,
 * space_map_zero): the entry is not present until the page's first
 * touch, and the kernel's read is a touch like a user's. The same
 * as above for a read: each page of the range is given what a read
 * fault gives it, and the emitted wrapper copies once more. A page
 * that is not the program's to read is refused and the copy fails
 * as it did. */
uint64_t uaccess_fault_in_read(const void *src, uint64_t n)
{
    struct thread *t = thread_self();
    return t->proc ? proc_fault_in((uintptr_t)src, n, 0) :
                     space_fault_in(t->space, (uintptr_t)src, n, 0, NULL) == SPACE_FAULT_OK;
}

uint64_t uaccess_file_leave(const void *p, uint64_t n, uint64_t left)
{
    struct copy_attempt *a = this_ccb()->current->copy_attempt;
    if (a) {
        a->addr = (uintptr_t)p;
        a->len = left ? n : 0;
    }
    return uaccess_leave_retry();
}

/* Only an explicit file bracket permits space-only retry. */
static uint64_t retry_copy(uintptr_t p, uint64_t n, uint64_t kind)
{
    struct thread *t = thread_self();
    struct copy_attempt *a = t->copy_attempt;
    if (!a)
        return kind ? uaccess_fault_in((void *)p, n) : uaccess_fault_in_read((void *)p, n);
    return space_fault_in(t->space, p, n, kind, NULL) == SPACE_FAULT_OK;
}

uint64_t uaccess_retry_in(const void *p, uint64_t n) { return retry_copy((uintptr_t)p, n, 0); }
uint64_t uaccess_retry_out(void *p, uint64_t n) { return retry_copy((uintptr_t)p, n, SPACE_FAULT_WRITE); }

/* The file calls' primitives are files/calls.c's; the copies they
 * make go through uaccess_copy_in and uaccess_copy_out above. */

/* sys_exit and the process primitives are proc/proc.c's. */
