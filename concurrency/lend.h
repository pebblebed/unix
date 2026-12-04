/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The lending record: what a thread has been lent, counted
 * (concurrency/INVARIANTS.md, "Lending record"; PLAN.md, "Lending",
 * (a)). A lock names its inheritor and the level it lends
 * (l->inheritor, l->epri), under its chain lock: the record is the
 * lock's own and not its turnstile's, which comes and goes with the
 * sleepers, as the lending lock's statements have it
 * (concurrency/lendlock2.lean: the record's index is the lock's). The
 * parameter is still named ts. A thread counts,
 * for each level p, the records that began to lend it p
 * (t->lent[p]) and those that stopped (t->back[p]); both only grow,
 * by one atomic add each, and t is lent p while they differ. lend.c
 * is generated from lend.lean, which holds the invariant: a
 * record whose words say it lends is counted at every instant. A
 * lower number is a higher priority. The callers are the lending
 * lock's block, wake and walk (concurrency/lendlock2.c), since the
 * lending switch (PEB-1099). */
#pragma once
#include <stdint.h>
#include "threads/thread.h"
#include "concurrency/adaptive.h"
#include "scheduler/ccb.h"

_Static_assert(LEND_LEVELS == NPRIO, "a count for each priority level");

/* Chain lock of ts held; t a thread that will not be recycled while
 * ts lends to it (a lock's owner); p < NPRIO. ts lends level p to t:
 * counted and recorded if it lent to nobody, raised to p (the new
 * level counted before the old is given back) if it lent to t at a
 * lower one. Returns 1; returns 0 and does nothing if ts lends to
 * another thread, which the caller waives first. */
uint64_t lend_inherit(struct adaptive *ts, struct thread *t, uint64_t p);

/* Chain lock of ts held. ts stops lending: its inheritor word is
 * cleared, then its level given back. Nothing if it lends to
 * nobody. */
void lend_waive(struct adaptive *ts);

/* Chain lock of ts held; t a thread. t gives back what ts lends it:
 * as lend_waive if the inheritor is t, nothing otherwise. For a
 * releaser, which cleared the lock's owner word before it took the
 * chain lock: by then another thread may own the lock and ts lend to
 * it, and that loan is not the releaser's to stop. */
void lend_return(struct adaptive *ts, struct thread *t);

/* No lock held. The effective priority of t, whose base is b <=
 * NPRIO: the first level below b at which t's two counts differ, or
 * b. The counts move under the scan, so this is not a snapshot: the
 * result is b or a level lent to t at some instant of the call, and
 * no level lent to t throughout the call is above it
 * (concurrency/lend_scan.lean, scan_bounds, scan_covers). back is
 * read before lent, and the proof needs that order. A caller that
 * must not act on a stale answer reads again under its own lock;
 * lend_changed(t) is called after every change. */
uint64_t lend_epri(struct thread *t, uint64_t b);
