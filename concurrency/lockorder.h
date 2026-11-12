/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The lock order checked at run time (concurrency/LOCKORDER; PLAN.md,
 * "The lock order checked at run time", L1). Trusted C, a debug
 * option: built when LOCKORDER_CHECK is 1, the default (mk/flags.mk;
 * `make LOCKORDER_CHECK=0` builds today's kernel), and on in all
 * testing. Nothing proved relies on it: it is a check
 * (arch/x86_64/INVARIANTS.md, "concurrency/lockorder.c").
 *
 * How a call reaches it. The link passes ld.lld
 * --wrap=adaptive_acquire, --wrap=adaptive_release,
 * --wrap=thread_exit, --wrap=user_return_prepare and
 * --wrap=intr_dispatch (the root Makefile, LOCKORDER_LDFLAGS). Every
 * reference to one of those names from another object, emitted C,
 * trusted C and assembly alike, is bound to __wrap_<name> here, and
 * __real_<name> to the definition. The emitted objects
 * (concurrency/adaptive.o, threads/thread_life.o, hal/trap.o,
 * hal/entry.o) are built from their files as emitted, by the same
 * rules as with the option off; the wrappers stand outside them. No
 * emitted file changes and no pc of a proved program moves.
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
 *     other of kva and space, which share a rank and never nest;
 *   - taking an adaptive lock in a stub: masked inside an entry
 *     (a handler that unmasks, a fault from ring 3, is the thread's
 *     own context and may), or with no current thread. Masked
 *     outside an entry is a CPU's bring-up on its idle thread before
 *     it first unmasks (arch/x86_64/boot/start.c takes the frame
 *     lock so), and is let through;
 *   - releasing a class the thread does not hold;
 *   - returning to ring 3, or exiting, with the set not empty.
 * The lock has no try operation, so there is no failed try to leave
 * the set alone; one added is to set the bit only on success.
 *
 * LOCKORDER_SELFTEST builds the boot exercise into the wrappers
 * (`make lockorder-selftest`): the first time a thread holds the boot
 * exercise's demo lock, it takes a tty-class lock under it, out of
 * order, and the check panics naming tty and demo. */
#pragma once

struct adaptive;
struct trap_frame;

/* The wrappers, which the link binds callers to. */
void __wrap_adaptive_acquire(struct adaptive *l);
void __wrap_adaptive_release(struct adaptive *l);
__attribute__((noreturn)) void __wrap_thread_exit(void);
void __wrap_user_return_prepare(struct trap_frame *f);
void __wrap_intr_dispatch(struct trap_frame *f);

/* The definitions, which the wrappers call. */
void __real_adaptive_acquire(struct adaptive *l);
void __real_adaptive_release(struct adaptive *l);
__attribute__((noreturn)) void __real_thread_exit(void);
void __real_user_return_prepare(struct trap_frame *f);
void __real_intr_dispatch(struct trap_frame *f);
