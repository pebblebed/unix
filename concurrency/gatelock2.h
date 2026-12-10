/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The hand-off lock's C, concurrency/gatelock2.c, generated from
 * concurrency/gatelock2.lean (concurrency/INVARIANTS.md, "The
 * adaptive lock's contract", WHAT THE HAND-OFF FAMILY GUARANTEES;
 * Linear PEB-1144): the kernel's adaptive lock since the hand-off
 * switch. Its callers' header is adaptive.h (adaptive_acquire,
 * adaptive_release) and its turnstile's turnstile.h; this one is
 * what gatelock2.c itself is compiled against, with the functions
 * no other object calls. */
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

/* How often a thread that has not lost may find the gate's holder
 * running and pause before it enrols: gatelock2.lean's SPIN_MAX (its
 * page says why 1000 and not 3). */
#define ADAPTIVE_SPIN_MAX 1000

/* Chain lock of l held; p <= NPRIO. The best waiting level of l if
 * it is better than p (a lower number), else p: a scan of the level
 * heads below p. */
uint64_t turnstile_best(struct adaptive *l, uint64_t p);

/* Chain lock of l2 held; o asleep on l2; p < NPRIO. o moves to the
 * back of level p of l2's turnstile; nothing if it is there. */
void turnstile_change_pri(struct adaptive *l2, struct thread *o, uint64_t p);

/* A lock's chain is its class's, counted from 1: lendlock2.lean's
 * `cls + 1`, which gatelock2.lean keeps. Sixteen classes, sixteen chains (the assert below), so
 * chain indexes ascend with the classes (adaptive.h, enum
 * adaptive_class), and the next class fails the assert. The two
 * ways on. Share a class between locks no thread holds two of, as
 * the tmpfs's name lock and its nodes' locks do: the checker
 * (lockorder.c) then panics on the nesting, and LOCKORDER's row
 * says both. Or raise NSLEEPQ (scheduler/sleepq.h), which touches:
 * the three tables it sizes (scheduler/sleepq_prims.h: sleepq_lock,
 * sq_head, sq_tail, each NSLEEPQ + 1 words or locks);
 * sleepq_index's modulus, so which queue a wait channel hashes to;
 * and lockorder.c's test that a core lock is a sleep queue's, by
 * the table's bounds. No proof fixes sixteen: the hand-off lock's
 * theorems are of 3 classes (concurrency/INVARIANTS.md, "Priority
 * is lent": the model's ADAPTIVE_CHAIN_END is 4, this one 17), and
 * INTR_OFF_MAX has no term in NSLEEPQ. ADAPTIVE_CHAIN_END is one
 * more than the last chain: a thread's tchain word names a chain
 * only below it. */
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

/* Chain lock of l held; the caller enrolled on l at level p, or a
 * release that lost its retake of the gate, at p = NPRIO. Lends
 * through l's gate holder (else the thread l's record names), and through a holder that is itself asleep to
 * the holder of the lock that one waits for, while the level is
 * better than what is there. At most one chain lock beside l's is
 * held at a time, above l's, and none on return. */
void lend_walk(struct adaptive *l, uint64_t p);
