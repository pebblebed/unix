/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The lending lock's C, concurrency/lendlock2.c, generated from
 * concurrency/lendlock2.lean (concurrency/INVARIANTS.md, "The
 * adaptive lock's contract", WHAT THE LENDING FAMILY GUARANTEES;
 * Linear PEB-1099). BUILT AND NOT LINKED until the lending switch:
 * the kernel's lock is adaptive.c and its turnstile turnstile.c,
 * and two functions of lendlock2.c have turnstile.c's names
 * (turnstile_block, turnstile_wakeone; concurrency/turnstile.h
 * declares them, with the same types). Every build compiles
 * lendlock2.c against this header (the root Makefile, `dark`). */
#pragma once
#include <stdint.h>
#include "threads/thread.h"
#include "concurrency/adaptive.h"
#include "concurrency/turnstile.h"
#include "concurrency/lend.h"
#include "scheduler/ccb.h"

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

/* Not yet emitted (PEB-1099, the piece after this one): the
 * blocker's walk, and the chain of a live lock. turnstile_block
 * calls both. */
void lend_walk(struct adaptive *l, uint64_t p);
uint64_t adaptive_chain_of(struct adaptive *l);
