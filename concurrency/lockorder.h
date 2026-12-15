/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The lock order checked at run time (concurrency/LOCKORDER; PLAN.md,
 * "The lock order checked at run time", L1; PEB-1129). Trusted C, a
 * permanent part of the kernel (owner decision, 2026-11-28). Nothing
 * proved relies on its adaptive checks; the scheduler's checked bound
 * relies on its returning core paths
 * (arch/x86_64/INVARIANTS.md, "concurrency/lockorder.c").
 *
 * How a call reaches it. The link passes ld.lld
 * --wrap=adaptive_acquire, --wrap=adaptive_release,
 * --wrap=thread_exit, --wrap=user_return_prepare and
 * --wrap=intr_dispatch (the root Makefile, LOCKORDER_LDFLAGS). Every
 * reference to one of those names from another object, emitted C,
 * trusted C and assembly alike, is bound to __wrap_<name> here, and
 * __real_<name> to the definition. The emitted objects
 * (concurrency/gatelock2.o, threads/thread_life.o, hal/trap.o,
 * hal/entry.o) are built from their files as emitted; the wrappers
 * stand outside them. No emitted file changes and no pc of a proved
 * program moves.
 *
 * The set. Each thread keeps, in struct thread's lock_classes
 * (threads/thread.h, at the end of line 2, where no offset that
 * assembly or a proof names moves), the set of adaptive classes it
 * holds, bit c for enum adaptive_class c (concurrency/adaptive.h,
 * already in LOCKORDER's order), and in lock_entries the number of
 * interrupt and exception entries (intr_dispatch) it is inside. Only
 * the thread writes them, or a stub on its CPU while it is current.
 *
 * What panics, naming the classes, the caller and the thread:
 *   - taking a lock of class c holding a class at or after c, or the
 *     other of an equal-rank pair (pipe/unixname, tmpfs/tmpnode,
 *     kva/space), which share a rank and never nest;
 *   - taking or releasing an adaptive lock with interrupts masked,
 *     a stub among those (masked inside an entry; a handler that
 *     unmasks, a fault from ring 3, is the thread's own context and
 *     may), or taking one with no current thread. One exemption,
 *     exact: the boot CPU's bring-up on its idle thread before its
 *     first unmask (arch/x86_64/boot/start.c populates the frame
 *     allocator, the slab and the first arenas so, under their
 *     locks: seven normal-boot sites plus one OOM unwind site of
 *     frame, slab and kva, pinned statically by tools/bringupcheck.py
 *     and restricted at run time to those three classes), told by
 *     boot_cpu_unmasked below. Until then no
 *     interrupt exists, one CPU runs one thread and every lock is
 *     free where it is taken; the other CPUs start after it and are
 *     never exempt;
 *   - releasing a class the thread does not hold;
 *   - returning to ring 3, or exiting, with the set not empty.
 * The lock has no try operation, so there is no failed try to leave
 * the set alone; one added is to set the bit only on success.
 *
 * The core locks (L2). The link also passes --wrap=corelock_acquire,
 * --wrap=corelock_release, --wrap=corelock_serve and
 * --wrap=xcall_issue. A core lock's class is read from its address
 * (lockorder.c, core_class: every instance LOCKORDER registers; one
 * at another address panics), and each CPU keeps the core locks it
 * holds, in the order taken, and their count. A core lock is a CPU's,
 * not a thread's: preemption is off for its section, and the one
 * held across a switch, a sleep queue's, is served on the same CPU.
 * The record is written by its CPU alone, masked. What panics,
 * naming the classes, the caller and the CPU or thread:
 *   - taking a core lock of a class LOCKORDER puts before one this
 *     CPU holds, or of the same class, but for sleepq at an index
 *     above every one held (a requeue nests two, the lower first);
 *   - taking a core lock of any class but the scheduler layer's
 *     with one of the scheduler layer's held (they are leaves:
 *     LOCKORDER, the owner's ruling of 2026-11-15);
 *   - taking a core lock whose (layer, rank) is at or before that of
 *     an adaptive class the thread holds, in the thread's own
 *     context (not masked inside an entry, not before the
 *     scheduler), but for the scheduler layer's classes: a
 *     preemption's, a block's or a wake's run-queue and sleep-queue
 *     locks do not count against what the thread holds. No other
 *     class is exempt;
 *   - taking an adaptive lock with a core lock held on the CPU;
 *   - issuing a cross-call (xcall_issue) with a core lock held;
 *   - taking a run-queue-class lock (a queue's or a pinned queue's)
 *     with more than RQ_UNDER = 1 core lock held on the CPU: the one
 *     is the sleep-queue lock a blocker holds across its pass. The
 *     scheduler's bound on a checked pass counts one trip of the
 *     order check at each of its acquires (scheduler/whole4_pass.lean),
 *     and this is what makes it one (the owner, 2026-11-27: a panic
 *     before a state nobody has read). A LENDER, a CPU inside the
 *     lender's bracket (scheduler/lender_prims.h: masked, its word
 *     ccb.lender set), may take one with RQ_UNDER_LENT = 2 held if
 *     both are sleep-queue locks: its lock's chain and the chain of
 *     the hop its walk stands at (PEB-1099; a pass and a stub never
 *     set the word and keep the one), and panics if its interrupts
 *     are on;
 *   - serving a core lock (the finish of a blocking pass) that is not
 *     the one core lock this CPU holds;
 *   - releasing a core lock this CPU does not hold.
 * The check of an acquire is made before it, with preemption off so
 * the CPU checked is the one that takes it. */
#pragma once
#include <stdbool.h>
#include <stdint.h>
#include "concurrency/xcall.h"

struct adaptive;
struct corelock;
struct trap_frame;

/* False until the boot CPU is about to unmask for the first time,
 * true from then on: arch/x86_64/boot/start.c defines it and stores
 * it once, in the instruction before that unmask. Read by the
 * adaptive wrappers' masked test. */
extern bool boot_cpu_unmasked;

/* The wrappers, which the link binds callers to. */
void __wrap_adaptive_acquire(struct adaptive *l);
void __wrap_adaptive_release(struct adaptive *l);
__attribute__((noreturn)) void __wrap_thread_exit(void);
void __wrap_user_return_prepare(struct trap_frame *f);
void __wrap_intr_dispatch(struct trap_frame *f);
void __wrap_corelock_acquire(struct corelock *l);
void __wrap_corelock_release(struct corelock *l);
void __wrap_corelock_serve(struct corelock *l);
void __wrap_xcall_issue(struct xcall *r, enum xcall_op op, uint64_t arg,
                        uint64_t arg2, uint64_t cpus);

void lockorder_pager(void);

/* The definitions, which the wrappers call. */
void __real_adaptive_acquire(struct adaptive *l);
void __real_adaptive_release(struct adaptive *l);
__attribute__((noreturn)) void __real_thread_exit(void);
void __real_user_return_prepare(struct trap_frame *f);
void __real_intr_dispatch(struct trap_frame *f);
void __real_corelock_acquire(struct corelock *l);
void __real_corelock_release(struct corelock *l);
void __real_corelock_serve(struct corelock *l);
void __real_xcall_issue(struct xcall *r, enum xcall_op op, uint64_t arg,
                        uint64_t arg2, uint64_t cpus);
