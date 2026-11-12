/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from proc/sigfatal.lean by `lake build sigfatal_gen`. Do
 * not edit. The Lean file holds the setting of a group's fatal signal
 * as a program, the proofs that the word is written only by this
 * store, under proc_lock, while it is 0, and with a signal of 1 to
 * NSIG, so that once set it never changes (fatal_set, fatal_stays),
 * and the printer that produced this text. It is called with
 * proc_lock held: the proof takes the lock around it, and that the
 * caller in proc/signal.c does is trusted. The word is
 * proc/sigfatal_prims.h's.
 */
#include <stdint.h>
#include "proc/sigfatal_prims.h"

void sig_fatal_set(struct proc *p, uint64_t sig);

void sig_fatal_set(struct proc *p, uint64_t sig)
{
    uint64_t pd;
    pd = sig_fatal_get(p);
    if (pd == 0 && 0 < sig && sig < NSIG + 1) {
        sig_fatal_put(p, sig);
    }
}
