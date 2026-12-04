/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The lending lock's C, concurrency/lendlock2.c, generated from
 * concurrency/lendlock2.lean (concurrency/INVARIANTS.md, "The
 * adaptive lock's contract", WHAT THE LENDING FAMILY GUARANTEES;
 * Linear PEB-1099). BUILT AND NOT LINKED until the lending switch:
 * the kernel's lock is adaptive.c and its turnstile turnstile.c,
 * and five functions of lendlock2.c have the names those two and
 * adaptive_prims.h give the kernel (adaptive_acquire,
 * adaptive_release, adaptive_chain, turnstile_block,
 * turnstile_wakeone). Every build compiles lendlock2.c against this
 * header (the root Makefile, `dark`); it does not include
 * adaptive_prims.h, whose adaptive_chain is the present lock's. */
#pragma once
#include <stdint.h>
#include "threads/thread.h"
#include "concurrency/adaptive.h"
#include "concurrency/turnstile.h"
#include "concurrency/lend.h"
#include "scheduler/ccb.h"
#include "scheduler/sleepq.h"
#include "concurrency/corelock.h"
#include "threads/thread_prims.h"
#include "arch/x86_64/hal/cpu_prims.h"

_Static_assert(LEND_LEVELS == NPRIO, "a list for each priority level");

/* No lock: the `on` word of a thread enrolled on none. */
#define ADAPTIVE_NONE ((struct adaptive *)0)

/* Chain lock of l held; p <= NPRIO. The best waiting level of l if
 * it is better than p (a lower number), else p: a scan of the level
 * heads below p. */
uint64_t turnstile_best(struct adaptive *l, uint64_t p);

/* Chain lock of l2 held; o asleep on l2; p < NPRIO. o moves to the
 * back of level p of l2's turnstile; nothing if it is there. */
void turnstile_change_pri(struct adaptive *l2, struct thread *o, uint64_t p);

/* A lock's chain is its class's, counted from 1: lendlock2.lean's
 * `cls + 1`, which is adaptive_prims.h's adaptive_chain while a
 * class has a band of one chain, as it has had since 2026-11-16.
 * ADAPTIVE_CHAIN_END is one more than the last chain: a thread's
 * tchain word names a chain only below it. */
_Static_assert(NSLEEPQ == ADAPTIVE_NCLASS, "one chain a class: a lock's chain is its class + 1");
#define ADAPTIVE_CHAIN_END (ADAPTIVE_NCLASS + 1)

/* By the current thread, enrolled nowhere, on its way to the chain
 * lock of its own lock l: counts the setting-out in its ep word,
 * stores l's chain in its tchain word, returns the chain. */
uint64_t adaptive_chain(struct adaptive *l);

/* l alive (the caller's own lock, or one whose chain it holds with
 * a thread asleep on it). The chain of l's class. */
uint64_t adaptive_chain_of(struct adaptive *l);

/* By a walker enrolled on l, holding l's chain lock. The chain
 * thread o's record names, if it is a chain above l's; else 0. The
 * lock o sleeps on is not read. So a walker takes a second chain
 * lock only above its own. */
uint64_t adaptive_chain_asleep(struct thread *o, struct adaptive *l);

/* Chain lock of l held; the caller enrolled on l at level p. Lends
 * through l's holder, and through a holder that is itself asleep to
 * the holder of the lock that one waits for, while the level is
 * better than what is there. At most one chain lock beside l's is
 * held at a time, above l's, and none on return. */
void lend_walk(struct adaptive *l, uint64_t p);
