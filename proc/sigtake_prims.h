/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The trusted side of the emitted proc/sigtake.c (proc/sigtake.lean
 * names each by the text of its call), and the emitted functions'
 * declarations. Every one is called with proc_lock held.
 *
 * A pending set and a mask are one word, bit sig - 1 for signal sig.
 * The model has a cell per signal; these read and write the one bit,
 * and are called with a signal of 1 to NSIG (sigtake_step.lean,
 * scan_index and taken_index), so no shift is out of range and no
 * array index outside. A pending word is written only under
 * proc_lock (here, and proc/proc.c's sends and cancels); a thread's
 * mask is written by the thread alone (proc/sigmask.c), which is the
 * one running this. */
#pragma once
#include <stdint.h>
#include "proc/proc.h"
#include "threads/thread.h"
#include "syscall/syscall.h"

/* What sig_take made of the signal it took. */
#define SIG_TAKE_NONE    0      /* none deliverable */
#define SIG_TAKE_DROP    1      /* ignored: nothing more to do */
#define SIG_TAKE_DEFAULT 2      /* SIG_DFL, not ignored by default: stop or die */
#define SIG_TAKE_HANDLER 3      /* out->a's handler is to be entered */

struct sig_taken {
    uint64_t sig;               /* the signal taken */
    struct sigsender from;      /* its sender, as the siginfo has it */
    struct sigact a;            /* the action as it was when taken (before SA_RESETHAND's reset) */
};

_Static_assert(NSIG == 64, "sigtake.lean's NSIG + 1 is 65");
_Static_assert(SIGKILL == 9 && SIGSTOP == 19 && SIGCHLD == 17 && SIGCONT == 18 && SIGURG == 23 &&
               SIGWINCH == 28, "sigtake.lean's signals");
_Static_assert(SIG_DFL == 0 && SIG_IGN == 1, "sigtake.lean's handlers");

#define SIG_CELL(sig) (UINT64_C(1) << ((sig) - 1))

static inline uint64_t sig_thread_has(struct thread *t, uint64_t s) { return (t->sigpending & SIG_CELL(s)) != 0; }
static inline uint64_t sig_group_has(struct proc *p, uint64_t s) { return (p->sigpending & SIG_CELL(s)) != 0; }
static inline uint64_t sig_blocked(struct thread *t, uint64_t s) { return (t->sigmask & SIG_CELL(s)) != 0; }
static inline void sig_thread_clear(struct thread *t, uint64_t sg) { t->sigpending &= ~SIG_CELL(sg); }
static inline void sig_group_clear(struct proc *p, uint64_t sg) { p->sigpending &= ~SIG_CELL(sg); }

/* The signal and who sent it: a thread's own was sent by tkill or
 * tgkill (the pid kept beside its bit), the group's as its slot says. */
static inline void sig_take_sender(struct thread *t, struct proc *p, uint64_t sg, uint64_t own,
                                   struct sig_taken *out)
{
    out->sig = sg;
    if (own != 0)
        out->from = (struct sigsender){ SI_TKILL, t->sigfrom[sg - 1] };
    else
        out->from = p->sigfrom[sg - 1];
}

static inline void sig_take_action(struct proc *p, uint64_t sg, struct sig_taken *out) { out->a = p->sig[sg - 1]; }
static inline uint64_t sig_handler(struct proc *p, uint64_t sg) { return p->sig[sg - 1].handler; }
static inline uint64_t sig_resethand(struct proc *p, uint64_t sg) { return (p->sig[sg - 1].flags & SA_RESETHAND) != 0; }
static inline void sig_handler_reset(struct proc *p, uint64_t sg) { p->sig[sg - 1].handler = SIG_DFL; }

/* rt_sigaction's two copies: the action as it is, and the new one. */
static inline void sig_action_old(struct proc *p, uint64_t sig, struct sigact *old) { *old = p->sig[sig - 1]; }
static inline void sig_action_put(struct proc *p, uint64_t sig, const struct sigact *act) { p->sig[sig - 1] = *act; }

/* Emitted (sigtake.c). */
uint64_t sig_take(struct thread *t, struct proc *p, struct sig_taken *out);
uint64_t sig_action_swap(struct proc *p, uint64_t sig, uint64_t has_act, const struct sigact *act,
                         struct sigact *old);
