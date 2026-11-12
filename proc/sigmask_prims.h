/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The trusted side of the emitted proc/sigmask.c (proc/sigmask.lean
 * names each by the text of its call), and the emitted functions'
 * declarations. A thread's mask is its own: read and written by the
 * thread itself (a sender's look at it, to choose whom to kick, is a
 * hint; proc/proc.c). sigmask_put is the only write of t->sigmask
 * after the thread's creation, and is called with a value whose
 * SIGKILL and SIGSTOP bits are clear (sigmask.lean, put_clean). */
#pragma once
#include <stdint.h>
#include "threads/thread.h"
#include "syscall/syscall.h"

#define SIGBIT(sig) (UINT64_C(1) << ((sig) - 1))
_Static_assert(SIGBIT(SIGKILL) == 256 && SIGBIT(SIGSTOP) == 262144, "sigmask.lean's two bits");
/* SA_NODEFER as a 64-bit word, so that its double is no int's overflow. */
#define SA_NODEFER64 UINT64_C(0x40000000)
_Static_assert(SA_NODEFER64 == SA_NODEFER, "sigmask.lean's SA_NODEFER");
_Static_assert(SIG_BLOCK == 0 && SIG_UNBLOCK == 1 && SIG_SETMASK == 2, "sigmask.lean's how");

static inline uint64_t sigmask_get(struct thread *t) { return t->sigmask; }
static inline void sigmask_put(struct thread *t, uint64_t m) { t->sigmask = m; }
static inline uint64_t sigset_or(uint64_t a, uint64_t b) { return a | b; }
static inline uint64_t sigset_minus(uint64_t a, uint64_t b) { return a & ~b; }

/* The mask kept across a wait (rt_sigsuspend, ppoll, pselect6):
 * valid while the flag is set. */
static inline void sigmask_save(struct thread *t, uint64_t old)
{
    t->saved_sigmask = old;
    t->restore_sigmask = 1;
}
static inline uint64_t sigmask_saved_p(struct thread *t) { return t->restore_sigmask != 0; }
static inline uint64_t sigmask_saved(struct thread *t) { return t->saved_sigmask; }
static inline void sigmask_unsave(struct thread *t) { t->restore_sigmask = 0; }

/* Emitted (sigmask.c). */
uint64_t sigmask_clean(uint64_t set);
void sigmask_set(struct thread *t, uint64_t set);
void sigmask_block(struct thread *t, uint64_t amask, uint64_t flags, uint64_t sig);
uint64_t sigmask_how(struct thread *t, uint64_t how, uint64_t set);
void sigmask_wait(struct thread *t, uint64_t set);
void sigmask_resume(struct thread *t);
