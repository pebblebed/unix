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
 * proc_lock (here, by the emitted sends, and by proc/proc.c's
 * cancels); a thread's
 * mask is written by the thread alone (proc/sigmask.c), which is the
 * one running this. */
#pragma once
#include <stdint.h>
#include "proc/proc.h"
#include "proc/proc_tree_prims.h"
#include "threads/thread.h"
#include "syscall/syscall.h"

/* What sig_take made of the signal it took. */
#define SIG_TAKE_NONE    0      /* none deliverable */
#define SIG_TAKE_DROP    1      /* ignored, or by default to pid 1: nothing more to do */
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
/* The signal taken. Who sent it is copied by the take that clears it,
 * below: sigtake.lean models the slot as a word (`tf[t * 65 + sig]`, a
 * thread's own, sent by tkill or tgkill; `gf[sig]`, the group's) that
 * the take loads into `fr` before the clear, and sigtake_step.lean's
 * sender_own and sender_group say `fr` is the slot as it is then. */
static inline void sig_take_sender(uint64_t sg, struct sig_taken *out) { out->sig = sg; }

/* The clear of the signal's cell and the copy of its sender's slot,
 * read under proc_lock in the same section. */
static inline void sig_thread_take(struct thread *t, uint64_t sg, struct sig_taken *out)
{
    out->from = (struct sigsender){ SI_TKILL, t->sigfrom[sg - 1].pid, t->sigfrom[sg - 1].uid };
    t->sigpending &= ~SIG_CELL(sg);
}

static inline void sig_group_take(struct proc *p, uint64_t sg, struct sig_taken *out)
{
    out->from = p->sigfrom[sg - 1];
    p->sigpending &= ~SIG_CELL(sg);
}

static inline void sig_take_action(struct proc *p, uint64_t sg, struct sig_taken *out) { out->a = p->sig[sg - 1]; }
static inline uint64_t sig_handler(struct proc *p, uint64_t sg) { return p->sig[sg - 1].handler; }
static inline uint64_t sig_resethand(struct proc *p, uint64_t sg) { return (p->sig[sg - 1].flags & SA_RESETHAND) != 0; }
static inline void sig_handler_reset(struct proc *p, uint64_t sg) { p->sig[sg - 1].handler = SIG_DFL; }
/* Whether the group is the first process, pid 1, which takes no
 * signal by its default action (sigtake_step.lean, init_spared). A
 * group's pid never changes. */
static inline uint64_t sig_is_init(struct proc *p) { return p->pid == INIT_PID; }

/* The sends' halves (sig_post_group, sig_post_thread): the sender
 * noted in the signal's slot, which the emitted send does only while
 * the signal is not pending (sigtake_step.lean, post_group_slot and
 * post_thread_slot), and the bit set. */
static inline void sig_group_from(struct proc *p, uint64_t sig, struct sigsender from) { p->sigfrom[sig - 1] = from; }
static inline void sig_group_set(struct proc *p, uint64_t sig) { p->sigpending |= SIG_CELL(sig); }
static inline void sig_thread_from(struct thread *t, uint64_t sig, uint32_t pid) {
    struct proc *sender = me_proc();
    t->sigfrom[sig - 1] = (struct thread_sender){ pid, sender ? sender->cred.ruid : 0 };
}
static inline void sig_thread_set(struct thread *t, uint64_t sig) { t->sigpending |= SIG_CELL(sig); }

/* rt_sigaction's two copies: the action as it is, and the new one. The
 * first is also a fault's copy of its action (sig_fault_action). */
static inline void sig_action_old(struct proc *p, uint64_t sig, struct sigact *old) { *old = p->sig[sig - 1]; }
static inline void sig_action_put(struct proc *p, uint64_t sig, const struct sigact *act) { p->sig[sig - 1] = *act; }

/* Emitted (sigtake.c). */
uint64_t sig_take(struct thread *t, struct proc *p, struct sig_taken *out);
uint64_t sig_action_swap(struct proc *p, uint64_t sig, uint64_t has_act, const struct sigact *act,
                         struct sigact *old);
void sig_post_group(struct proc *p, uint64_t sig, struct sigsender from);
void sig_post_thread(struct thread *t, uint64_t sig, uint32_t pid);
uint64_t sig_fault_action(struct thread *t, struct proc *p, uint64_t sig, struct sigact *out);
