/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Signal delivery (proc/INVARIANTS.md; syscall/ABI.md). Trusted C over
 * the HAL's frame (arch/x86_64/hal/signal.h).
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
 * old mask for rt_sigreturn to restore. One signal is taken per
 * return; the next is taken when the handler returns. A frame that
 * cannot be written (a bad stack) is SIGSEGV, as on Linux.
 *
 * A fault in ring 3 is a signal for the faulting thread at once
 * (SIGSEGV, SIGILL, SIGFPE, SIGBUS): with a handler and unblocked it
 * is delivered on the fault's own frame, else the group dies.
 *
 * A thread blocked in the kernel is not interrupted by a handler's
 * signal except in the waits that ask (wait4 and nanosleep look for
 * one with proc_signal_ready and return EINTR); SA_RESTART restarts
 * nothing yet. SIGKILL cannot be caught, blocked or ignored and is
 * fatal as soon as it is sent. */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "proc/proc.h"
#include "syscall/syscall.h"
#include "syscall/dispatch_prims.h"
#include "threads/thread.h"
#include "threads/thread_prims.h"
#include "scheduler/ccb.h"
#include "concurrency/adaptive.h"
#include "arch/x86_64/hal/intr.h"
#include "arch/x86_64/hal/trap.h"
#include "arch/x86_64/hal/user.h"
#include "arch/x86_64/hal/signal.h"
#include "arch/x86_64/boot/layout.h"
#include "lib/string.h"
#include "lib/panic.h"

#define SIGBIT(sig) (UINT64_C(1) << ((sig) - 1))
#define UNBLOCKABLE (SIGBIT(SIGKILL) | SIGBIT(SIGSTOP))

static struct thread *me(void) { return this_ccb()->current; }

static bool default_ignored(uint64_t sig)
{
    return sig == SIGCHLD || sig == SIGURG || sig == SIGWINCH;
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
    if (p->pending == 0)
        p->pending = sig;
    adaptive_release(&proc_lock);
    proc_wake(p);                                    /* its threads blocked on the channel see it */
}

/* Write the frame for sig with disposition a and enter the handler:
 * true, or false when the frame could not be placed. Thread context. */
static bool enter_handler(struct thread *t, struct trap_frame *f, uint64_t sig, const struct sigact *a,
                          int32_t code, uint64_t addr, uint64_t error, uint64_t trapno)
{
    bool active = t->alt_size != 0 && f->rsp > t->alt_sp && f->rsp <= t->alt_sp + t->alt_size;
    struct signal_delivery d = {
        .sig = sig, .handler = a->handler, .restorer = a->restorer, .oldmask = t->sigmask,
        .code = code, .addr = addr, .error = error, .trapno = trapno,
        .on_alt = (a->flags & SA_ONSTACK) != 0 && t->alt_size != 0 && !active,
        .alt_sp = t->alt_sp, .alt_size = t->alt_size, .alt_active = active,
    };
    if (!signal_frame_push(f, t, &d))
        return false;
    uint64_t add = a->mask | ((a->flags & SA_NODEFER) ? 0 : SIGBIT(sig));
    t->sigmask = (t->sigmask | add) & ~UNBLOCKABLE;
    return true;
}

/* Take one deliverable signal of the group for thread t. */
static void take_one(struct thread *t, struct proc *p, struct trap_frame *f)
{
    adaptive_acquire(&proc_lock);
    uint64_t own = t->sigpending & ~t->sigmask;
    uint64_t set = own != 0 ? own : p->sigpending & ~t->sigmask;
    if (set == 0) {
        adaptive_release(&proc_lock);
        return;
    }
    uint64_t sig = (uint64_t)__builtin_ctzll(set) + 1;
    if (own != 0)
        t->sigpending &= ~SIGBIT(sig);
    else
        p->sigpending &= ~SIGBIT(sig);
    struct sigact a = p->sig[sig - 1];
    if (proc_signal_ignored(p, sig)) {
        adaptive_release(&proc_lock);
        return;
    }
    if (a.handler != SIG_DFL && (a.flags & SA_RESETHAND))
        p->sig[sig - 1].handler = SIG_DFL;
    adaptive_release(&proc_lock);
    if (a.handler == SIG_DFL) {
        make_fatal(p, sig);
        return;
    }
    if (!enter_handler(t, f, sig, &a, SI_USER, 0, 0, 0))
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
        if (((__atomic_load_n(&p->sigpending, __ATOMIC_ACQUIRE) |
              __atomic_load_n(&t->sigpending, __ATOMIC_ACQUIRE)) & ~t->sigmask) == 0)
            return;
        intr_set(true);
        take_one(t, p, f);
        intr_disable();                              /* back to the entry code's state; the caller reads
                                                        the CPU again: the thread may have moved */
    }
}

bool proc_fault_signal(uint64_t sig, uint64_t addr, uint64_t error, uint64_t trapno, struct trap_frame *f)
{
    struct thread *t = me();
    struct proc *p = t->proc;
    adaptive_acquire(&proc_lock);
    struct sigact a = p->sig[sig - 1];
    bool handled = a.handler != SIG_DFL && a.handler != SIG_IGN && (t->sigmask & SIGBIT(sig)) == 0;
    if (handled && (a.flags & SA_RESETHAND))
        p->sig[sig - 1].handler = SIG_DFL;
    adaptive_release(&proc_lock);
    if (!handled)
        return false;                                /* the caller ends the group with it */
    int32_t code = sig == SIGSEGV ? ((error & 1) || proc_mm_reserved(p, addr) ? SEGV_ACCERR : SEGV_MAPERR) : 0;
    return enter_handler(t, f, sig, &a, code, addr, error, trapno);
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
    t->sigmask = mask & ~UNBLOCKABLE;
    return f->rax;                                   /* the dispatcher's result goes to rax: the context's */
}

uint64_t sys_sigreturn_fail(void)
{
    struct proc *p = me()->proc;
    if (p != NULL)
        make_fatal(p, SIGSEGV);                      /* taken at this return to ring 3 */
    return 0;
}
