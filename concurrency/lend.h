/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The lending record: what a thread has been lent, counted
 * (concurrency/INVARIANTS.md, "Lending record"; PLAN.md, "Lending",
 * (a)). A turnstile names its inheritor and the level it lends
 * (ts->inheritor, ts->epri), under its chain lock. A thread counts,
 * for each level p, the turnstiles that began to lend it p
 * (t->lent[p]) and those that stopped (t->back[p]); both only grow,
 * by one atomic add each, and t is lent p while they differ. lend.c
 * is generated from lend.lean, which holds the invariant: a
 * turnstile whose words say it lends is counted at every instant. A
 * lower number is a higher priority. Nothing calls these yet: the
 * callers are the adaptive lock's block and release (PLAN.md,
 * "Lending", point 5). */
#pragma once
#include <stdint.h>
#include "threads/thread.h"
#include "concurrency/turnstile.h"
#include "scheduler/ccb.h"

_Static_assert(LEND_LEVELS == NPRIO, "a count for each priority level");

/* Chain lock of ts held; t a thread that will not be recycled while
 * ts lends to it (a lock's owner); p < NPRIO. ts lends level p to t:
 * counted and recorded if it lent to nobody, raised to p (the new
 * level counted before the old is given back) if it lent to t at a
 * lower one. Returns 1; returns 0 and does nothing if ts lends to
 * another thread, which the caller waives first. */
uint64_t lend_inherit(struct turnstile *ts, struct thread *t, uint64_t p);

/* Chain lock of ts held. ts stops lending: its inheritor word is
 * cleared, then its level given back. Nothing if it lends to
 * nobody. */
void lend_waive(struct turnstile *ts);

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
