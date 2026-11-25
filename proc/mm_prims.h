/* Copyright 2026 Pebblebed Management Company, LLC. */
/* What proc/mm.c, generated from proc/mm.lean, calls and does not
 * hold: the record's storage and the copy of the bookkeeping
 * (proc/mm_alloc.c). Trusted; each is a contract of the model
 * (proc/mm.lean's header; arch/x86_64/INVARIANTS.md,
 * "proc/mm_alloc.c"). */
#pragma once
#include "proc/mm.h"

/* A record nobody names: zeroed, so with no space and no
 * bookkeeping, its table of reservations beside it, its lock free,
 * one reference. NULL when memory is short, with nothing kept. */
struct mm *mm_alloc(void);

/* The record given back: one with no reference left, or one mm_alloc
 * gave that nobody else was ever shown. Its space is the caller's to
 * have put. */
void mm_free(struct mm *mm);

/* The bookkeeping's words of mm into n: the break, the mmap area and
 * the reservations. The caller holds mm's lock, and n is a record
 * only the caller names. */
void mm_account_copy(struct mm *n, const struct mm *mm);
