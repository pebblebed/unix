/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Signal delivery (proc/INVARIANTS.md; syscall/ABI.md). Trusted C over
 * the HAL's frame (arch/x86_64/hal/signal.h), but for the writes of
 * a thread's mask (proc/sigmask.c, from proc/sigmask.lean: SIGKILL
 * and SIGSTOP are never in one), the choice and taking of a pending
 * signal and a fault's action (proc/sigtake.c, from
 * proc/sigtake.lean) and the setting of the group's fatal signal
 * (proc/sigfatal.c, from proc/sigfatal.lean: the first kept), which
 * are emitted.
 *
 * A signal sent to a group is a bit in the group's pending set
 * (kill; a child's exit when the parent handles SIGCHLD). Nothing
 * happens to it until a thread of the group that does not block it
 * is about to return to ring 3: proc_return_to_user, called by the
 * HAL on every such return, takes the lowest such signal and acts on
 * the group's disposition for it. Ignored: dropped. Default: the
 * group dies with it (the fatal signal becomes `pending`, which
 * every thread sees at its own next return), unless its default is
 * to be ignored. A handler: the HAL writes the frame on the thread's
 * stack, or its alternate stack, and rewrites the ring-3 frame to
 * enter the handler; the thread's mask gains the handler's mask and
 * the signal itself (unless SA_NODEFER), and the frame carries the
 * old mask for rt_sigreturn to restore, and its siginfo the sender
 * the slot beside the pending bit kept (si_code, si_pid; proc.h,
 * struct sigsender). One signal is taken per
 * return; the next is taken when the handler returns. A frame that
 * cannot be written (a bad stack) is SIGSEGV, as on Linux.
 *
 * A fault in ring 3 is a signal for the faulting thread at once
 * (SIGSEGV, SIGILL, SIGFPE, SIGBUS): with a handler and unblocked it
 * is delivered on the fault's own frame, else the group dies.
 *
 * A thread blocked in the kernel is not interrupted by a handler's
 * signal except in the waits that ask (wait4, nanosleep, the
 * terminal's and the pipes' reads look for one with
 * proc_signal_ready or are kicked, and return EINTR or ERESTARTSYS).
 * A call that returned ERESTARTSYS is restarted at the return to
 * ring 3 (the frame's rip back to the syscall instruction, rax the
 * number the entry glue kept in thread->sys_nr) unless a handler is
 * entered without SA_RESTART, when it returns EINTR; one that
 * returned ERESTARTNOHAND (pause, rt_sigsuspend, poll) is restarted
 * unless a handler is entered. SIGKILL cannot be caught, blocked or
 * ignored and is fatal as soon as it is sent.
 *
 * Stop and continue. SIGSTOP, SIGTSTP, SIGTTIN and SIGTTOU taken by
 * default stop the group (proc_stop_group): every thread parks at its
 * return to ring 3 (proc_park_stopped) until SIGCONT, which
 * continues the group as it is sent (proc/proc.c, post_signal) and
 * is then delivered to its handler if it has one, dropped
 * otherwise. A group whose process group is orphaned is not stopped
 * by SIGTSTP, SIGTTIN or SIGTTOU: taken by default, they are dropped
 * (POSIX; Linux's get_signal). SIGSTOP stops it all the same. */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "proc/proc.h"
#include "proc/sigfatal_prims.h"
#include "proc/sigmask_prims.h"
#include "proc/sigtake_prims.h"
#include "syscall/syscall.h"
#include "syscall/dispatch_prims.h"
#include "threads/thread.h"
#include "threads/thread_prims.h"
#include "scheduler/ccb.h"
#include "scheduler/sleepq.h"
#include "concurrency/adaptive.h"
#include "arch/x86_64/hal/intr.h"
#include "arch/x86_64/hal/trap.h"
#include "arch/x86_64/hal/user.h"
#include "arch/x86_64/hal/signal.h"
#include "arch/x86_64/boot/layout.h"
#include "lib/string.h"
#include "lib/panic.h"


static struct thread *me(void) { return thread_self(); }

static bool default_ignored(uint64_t sig)
{
    return sig == SIGCHLD || sig == SIGURG || sig == SIGWINCH || sig == SIGCONT;
}

static bool default_stops(uint64_t sig)
{
    return sig == SIGSTOP || sig == SIGTSTP || sig == SIGTTIN || sig == SIGTTOU;
}

/* Whether a signal sent now would do nothing: proc_lock held. */
bool proc_signal_ignored(struct proc *p, uint64_t sig)
{
    uint64_t h = p->sig[sig - 1].handler;
    return sig != SIGKILL && (h == SIG_IGN || (h == SIG_DFL && default_ignored(sig)));
}

static bool leaving(struct proc *p)
{
    return __atomic_load_n(&p->pending, __ATOMIC_ACQUIRE) != 0 ||
           __atomic_load_n(&p->group_exit, __ATOMIC_ACQUIRE) != 0 ||
           __atomic_load_n(&p->exec_pending, __ATOMIC_ACQUIRE) != 0;
}

bool proc_signal_ready(void)
{
    struct thread *t = me();
    struct proc *p = t->proc;
    if (p == NULL)
        return false;
    return leaving(p) || ((__atomic_load_n(&p->sigpending, __ATOMIC_ACQUIRE) |
                           __atomic_load_n(&t->sigpending, __ATOMIC_ACQUIRE)) & ~t->sigmask) != 0;
}

/* The group dies with sig. */
static void make_fatal(struct proc *p, uint64_t sig)
{
    adaptive_acquire(&proc_lock);
    sig_fatal_set(p, sig);                           /* the first fatal signal kept (proc/sigfatal.c) */
    adaptive_release(&proc_lock);
    proc_wake(p);                                    /* its threads blocked on the channel see it */
}

/* Write the frame for sig with disposition a and enter the handler:
 * true, or false when the frame could not be placed. Thread context. */
static bool enter_handler(struct thread *t, struct trap_frame *f, uint64_t sig, const struct sigact *a,
                          int32_t code, uint32_t pid, uint32_t uid, uint64_t addr, uint64_t error, uint64_t trapno)
{
    bool active = t->alt_size != 0 && f->rsp > t->alt_sp && f->rsp <= t->alt_sp + t->alt_size;
    uint64_t oldmask = t->restore_sigmask ? t->saved_sigmask : t->sigmask;   /* rt_sigsuspend's is restored
                                                                              when the handler returns */
    t->restore_sigmask = 0;
    struct signal_delivery d = {
        .sig = sig, .handler = a->handler, .restorer = a->restorer, .oldmask = oldmask,
        .code = code, .addr = addr, .pid = pid, .uid = uid, .error = error, .trapno = trapno,
        .on_alt = (a->flags & SA_ONSTACK) != 0 && t->alt_size != 0 && !active,
        .alt_sp = t->alt_sp, .alt_size = t->alt_size, .alt_active = active,
    };
    if (!signal_frame_push(f, t, &d))
        return false;
    sigmask_block(t, a->mask, a->flags, sig);
    return true;
}

/* The call in progress, if the frame is a system call's return and
 * the primitive asked for a restart: a handler is about to run (the
 * call returns EINTR, or restarts after the handler when the
 * disposition says SA_RESTART and the code allows it), or no handler
 * is (the call restarts). A restart puts the number back in rax and
 * rip back on the two-byte syscall instruction; the frame pushed for
 * the handler then carries the restart. */
static void restart_call(struct thread *t, struct trap_frame *f)
{
    f->rax = t->sys_nr - 1;
    f->rip -= 2;
}

static void syscall_interrupted(struct thread *t, struct trap_frame *f, bool sa_restart)
{
    if (t->sys_nr == 0)
        return;
    if (f->rax == ERR(ERESTARTSYS)) {
        if (sa_restart)
            restart_call(t, f);
        else
            f->rax = ERR(EINTR);
    } else if (f->rax == ERR(ERESTARTNOHAND)) {
        f->rax = ERR(EINTR);
    }
    t->sleep_deadline = 0;                           /* an interrupted sleep ends with EINTR, not resumed */
    t->sys_nr = 0;
}

static void syscall_no_handler(struct thread *t, struct trap_frame *f)
{
    if (t->sys_nr == 0)
        return;
    if (f->rax == ERR(ERESTARTSYS) || f->rax == ERR(ERESTARTNOHAND))
        restart_call(t, f);
    sigmask_resume(t);                               /* rt_sigsuspend ends with its mask back */
    t->sys_nr = 0;
}

/* Take one deliverable signal of the group for thread t. Which one,
 * the clearing of its bit and what the group's action makes of it
 * are sig_take's (proc/sigtake.c, emitted from proc/sigtake.lean):
 * the lowest the thread does not block, its own before the group's. */
static void take_one(struct thread *t, struct proc *p, struct trap_frame *f)
{
    struct sig_taken tk;
    adaptive_acquire(&proc_lock);
    uint64_t act = sig_take(t, p, &tk);
    adaptive_release(&proc_lock);
    if (act == SIG_TAKE_NONE || act == SIG_TAKE_DROP)
        return;
    uint64_t sig = tk.sig;
    if (act == SIG_TAKE_DEFAULT) {
        if (default_stops(sig) && sig != SIGSTOP && proc_pgrp_orphaned(p))
            return;                                  /* an orphaned group is not stopped by the
                                                        terminal's stop signals (POSIX; Linux) */
        if (default_stops(sig))
            proc_stop_group(p, sig);                 /* the caller parks */
        else
            make_fatal(p, sig);
        return;
    }
    syscall_interrupted(t, f, (tk.a.flags & SA_RESTART) != 0);
    if (!enter_handler(t, f, sig, &tk.a, tk.from.code, tk.from.pid, tk.from.uid, 0, 0, 0))
        make_fatal(p, SIGSEGV);
}

void proc_return_to_user(struct trap_frame *f)
{
    struct thread *t = me();
    struct proc *p = t->proc;
    if (p == NULL)
        return;
    for (;;) {
        if (leaving(p)) {
            intr_set(true);                          /* the thread's own context: it may take locks */
            proc_thread_exit(0);
        }
        if (proc_is_stopped(p)) {
            intr_set(true);
            proc_park_stopped(p);                    /* until SIGCONT or a fatal signal */
            intr_disable();
            continue;
        }
        if (((__atomic_load_n(&p->sigpending, __ATOMIC_ACQUIRE) |
              __atomic_load_n(&t->sigpending, __ATOMIC_ACQUIRE)) & ~t->sigmask) == 0)
            break;
        intr_set(true);
        take_one(t, p, f);
        intr_disable();                              /* back to the entry code's state; the caller reads
                                                        the CPU again: the thread may have moved */
    }
    syscall_no_handler(t, f);                        /* a call left wanting a restart gets one */
}

bool proc_fault_signal(uint64_t sig, uint64_t addr, uint64_t error, uint64_t trapno, bool denied, struct trap_frame *f)
{
    struct thread *t = me();
    struct proc *p = t->proc;
    struct sigact a;
    adaptive_acquire(&proc_lock);
    bool handled = sig_fault_action(t, p, sig, &a) != 0;   /* proc/sigtake.c: a handler's address and
                                                               unblocked; SA_RESETHAND resets it */
    adaptive_release(&proc_lock);
    if (!handled)
        return false;                                /* the caller ends the group with it */
    int32_t code = sig == SIGSEGV ? (denied ? SEGV_ACCERR : SEGV_MAPERR) :
                   sig == SIGBUS && trapno == 14 ? BUS_ADRERR : 0;
    return enter_handler(t, f, sig, &a, code, 0, 0, addr, error, trapno);
}

/* --- sigaltstack and rt_sigreturn (syscall/dispatch_prims.h) -------- */

struct stack_t_abi {
    uint64_t sp;
    int32_t flags;
    int32_t pad;
    uint64_t size;
};
_Static_assert(sizeof(struct stack_t_abi) == STACK_T_LEN, "stack_t");

uint64_t sys_sigaltstack(bool has_new, bool has_old)
{
    struct thread *t = me();
    uint8_t *scratch = t->exec->scratch;
    uint64_t usp = user_frame(t)->rsp;
    bool active = t->alt_size != 0 && usp > t->alt_sp && usp <= t->alt_sp + t->alt_size;
    struct stack_t_abi old = { .sp = t->alt_sp, .size = t->alt_size,
                               .flags = t->alt_size == 0 ? SS_DISABLE : active ? SS_ONSTACK : 0 };
    if (has_new) {
        struct stack_t_abi nw;
        memcpy(&nw, scratch, sizeof nw);
        if (active)
            return ERR(EPERM);
        if (nw.flags & SS_DISABLE) {
            t->alt_sp = t->alt_size = 0;
        } else {
            if (nw.flags != 0)
                return ERR(EINVAL);
            if (nw.size < MINSIGSTKSZ)
                return ERR(ENOMEM);
            if (nw.sp >= USER_TOP || nw.size > USER_TOP - nw.sp)
                return ERR(EFAULT);
            t->alt_sp = nw.sp;
            t->alt_size = nw.size;
        }
    }
    if (has_old)
        memcpy(scratch, &old, sizeof old);
    return 0;
}

uint64_t sys_sigreturn_sp(void)
{
    return signal_frame_sp(user_frame(me()));
}

uint64_t sys_sigreturn_fpstate(void)
{
    return signal_frame_fpstate(me()->exec->scratch);
}

uint64_t sys_rt_sigreturn(void)
{
    struct thread *t = me();
    struct trap_frame *f = user_frame(t);
    uint64_t mask;
    if (!signal_frame_restore(f, t->exec->scratch, &mask))
        return sys_sigreturn_fail();
    sigmask_set(t, mask);                            /* less SIGKILL and SIGSTOP, whatever the frame says */
    t->sys_nr = 0;                                   /* the restored rax is the context's, never a restart */
    return f->rax;                                   /* the dispatcher's result goes to rax: the context's */
}

uint64_t sys_sigreturn_fail(void)
{
    struct proc *p = me()->proc;
    if (p != NULL)
        make_fatal(p, SIGSEGV);                      /* taken at this return to ring 3 */
    return 0;
}

/* --- pause and rt_sigsuspend ------------------------------------------ */

/* Wait on a channel of this thread's own until a signal ends it;
 * the call restarts unless a handler ran (ERESTARTNOHAND), so a
 * signal that is dropped leaves the thread waiting, as on Linux. */
static uint64_t wait_for_signal(void)
{
    struct wchan c = { (uint64_t)me(), 4 };
    for (;;) {
        if (proc_signal_ready())
            return ERR(ERESTARTNOHAND);
        if (sleepq_wait(c, NULL, 0, 0, 0) == SLEEPQ_INTR)
            return ERR(ERESTARTNOHAND);
    }
}

uint64_t sys_pause(void)
{
    return wait_for_signal();
}

/* A mask for the length of a wait (ppoll, pselect6; files/calls.c):
 * set now, the thread's own kept in saved_sigmask for the handler's
 * frame (its oldmask) and for the return to ring 3, which puts it
 * back whether a handler ran or not. rt_sigsuspend's rule. */
void signal_wait_mask(uint64_t mask)
{
    sigmask_wait(me(), mask);
}

/* rt_sigsuspend(set, size): the mask is set for the wait, kept in
 * saved_sigmask for the handler's frame (its oldmask) and for the
 * return, when the handler has run or the call restarts. */
uint64_t sys_rt_sigsuspend(uint64_t setsize)
{
    struct thread *t = me();
    if (setsize != SIGSET_LEN)
        return ERR(EINVAL);
    uint64_t set;
    memcpy(&set, t->exec->scratch, sizeof set);
    sigmask_wait(t, set);
    return wait_for_signal();
}
