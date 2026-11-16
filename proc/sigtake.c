/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from proc/sigtake.lean by `lake build sigtake_gen`. Do
 * not edit. The Lean files hold the taking of a pending signal,
 * rt_sigaction's change, the sends and a fault's action as a program
 * (sigtake.lean),
 * the proofs that the signal taken is pending and not blocked, the
 * lowest such, the thread's own before the group's, that none is
 * passed over, that a handler is never entered for SIGKILL or SIGSTOP
 * nor an action stored for them, that a send writes the sender's
 * slot only while the signal is not pending, that a fault's signal is
 * handled only for a handler's address and an unblocked signal, never
 * SIGKILL or SIGSTOP, that the first process is given no signal's
 * default action but SIGKILL's and SIGSTOP's, and that every cell
 * touched is a signal's (sigtake_step.lean), and the printer that
 * produced this text. Every function is called with proc_lock held:
 * the proofs take the lock around each, and that the callers in
 * proc/signal.c, proc/sys.c and proc/proc.c do is trusted. The cells
 * are proc/sigtake_prims.h's.
 */
#include <stdint.h>
#include "proc/sigtake_prims.h"

uint64_t sig_take(struct thread *t, struct proc *p, struct sig_taken *out);
uint64_t sig_action_swap(struct proc *p, uint64_t sig, uint64_t has_act, const struct sigact *act, struct sigact *old);
void sig_post_group(struct proc *p, uint64_t sig, struct sigsender from);
void sig_post_thread(struct thread *t, uint64_t sig, uint32_t pid);
uint64_t sig_fault_action(struct thread *t, struct proc *p, uint64_t sig, struct sigact *out);

uint64_t sig_take(struct thread *t, struct proc *p, struct sig_taken *out)
{
    uint64_t pd;
    uint64_t bl;
    uint64_t h;
    uint64_t rh;
    uint64_t ini;
    uint64_t sg;
    uint64_t own;
    uint64_t act;
    uint64_t s;
    sg = 0;
    own = 0;
    act = SIG_TAKE_NONE;
    s = 1;
    while (s < NSIG + 1 && sg == 0) {
        pd = sig_thread_has(t, s);
        bl = sig_blocked(t, s);
        if (pd != 0 && bl == 0) {
            sg = s;
            own = 1;
        } else {
            s = s + 1;
        }
    }
    if (sg == 0) {
        s = 1;
        while (s < NSIG + 1 && sg == 0) {
            pd = sig_group_has(p, s);
            bl = sig_blocked(t, s);
            if (pd != 0 && bl == 0) {
                sg = s;
            } else {
                s = s + 1;
            }
        }
    }
    if (sg != 0) {
        sig_take_sender(sg, out);
        if (own != 0) {
            sig_thread_take(t, sg, out);
        } else {
            sig_group_take(p, sg, out);
        }
        sig_take_action(p, sg, out);
        h = sig_handler(p, sg);
        if (sg != SIGKILL && (h == SIG_IGN || h == SIG_DFL) && (h == SIG_IGN || sg == SIGCHLD || sg == SIGCONT || sg == SIGURG || sg == SIGWINCH)) {
            act = SIG_TAKE_DROP;
        } else {
            if (h == SIG_DFL) {
                act = SIG_TAKE_DEFAULT;
            } else {
                rh = sig_resethand(p, sg);
                if (rh != 0) {
                    sig_handler_reset(p, sg);
                }
                act = SIG_TAKE_HANDLER;
            }
        }
        ini = sig_is_init(p);
        if (ini != 0 && act == SIG_TAKE_DEFAULT && sg != SIGKILL && sg != SIGSTOP) {
            act = SIG_TAKE_DROP;
        }
    }
    return act;
}

uint64_t sig_action_swap(struct proc *p, uint64_t sig, uint64_t has_act, const struct sigact *act, struct sigact *old)
{
    uint64_t r;
    r = ERR(EINVAL);
    if (0 < sig && sig < NSIG + 1) {
        if (has_act != 0 && (sig == SIGKILL || sig == SIGSTOP)) {
        } else {
            sig_action_old(p, sig, old);
            if (has_act != 0) {
                sig_action_put(p, sig, act);
            }
            r = 0;
        }
    }
    return r;
}

void sig_post_group(struct proc *p, uint64_t sig, struct sigsender from)
{
    uint64_t pd;
    pd = sig_group_has(p, sig);
    if (pd == 0) {
        sig_group_from(p, sig, from);
    }
    sig_group_set(p, sig);
}

void sig_post_thread(struct thread *t, uint64_t sig, uint32_t pid)
{
    uint64_t pd;
    pd = sig_thread_has(t, sig);
    if (pd == 0) {
        sig_thread_from(t, sig, pid);
    }
    sig_thread_set(t, sig);
}

uint64_t sig_fault_action(struct thread *t, struct proc *p, uint64_t sig, struct sigact *out)
{
    uint64_t h;
    uint64_t bl;
    uint64_t rh;
    uint64_t hdl;
    hdl = 0;
    sig_action_old(p, sig, out);
    h = sig_handler(p, sig);
    bl = sig_blocked(t, sig);
    if (h != SIG_DFL && h != SIG_IGN && bl == 0) {
        rh = sig_resethand(p, sig);
        if (rh != 0) {
            sig_handler_reset(p, sig);
        }
        hdl = 1;
    }
    return hdl;
}
