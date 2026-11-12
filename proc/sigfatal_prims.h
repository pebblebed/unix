/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The trusted side of the emitted proc/sigfatal.c (proc/sigfatal.lean
 * names each by the text of its call), and the emitted function's
 * declaration. Called with proc_lock held.
 *
 * p->pending is the fatal signal the group is dying with, 0 while it
 * lives. It is written under proc_lock, once, from 0 to a signal
 * (sigfatal.lean, fatal_set and fatal_stays), and read outside the
 * lock by proc/signal.c's leaving() with an acquire load, which the
 * release store here pairs with. */
#pragma once
#include <stdint.h>
#include "proc/proc.h"
#include "syscall/syscall.h"

_Static_assert(NSIG == 64, "sigfatal.lean's NSIG + 1 is 65");

static inline uint64_t sig_fatal_get(struct proc *p) { return p->pending; }
static inline void sig_fatal_put(struct proc *p, uint64_t sig)
{
    __atomic_store_n(&p->pending, sig, __ATOMIC_RELEASE);
}

/* Emitted (sigfatal.c). */
void sig_fatal_set(struct proc *p, uint64_t sig);
