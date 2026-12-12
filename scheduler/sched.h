/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The scheduler's entry points. scheduler/INVARIANTS.md. The loop
 * itself, schedule and sched_finish, is loop.c, generated from
 * loop.lean (PLAN.md, proof 3c); the run queue, wake list and thread
 * transitions are the proved modules it composes; sched.c is the
 * trusted glue around them. */
#pragma once
#include <stdbool.h>
#include <stdint.h>

struct thread;
struct ccb;

/* What the current thread becomes when the scheduler switches away. */
#define SCHED_YIELD 1     /* RUNNABLE: back on this CPU's queue */
#define SCHED_BLOCK 2     /* BLOCKED: woken later by thread_wake */

/* The timeslice, in ticks; T is still symbolic. */
#define SLICE_TICKS 5

/* The boot context becomes this CPU's idle thread, the one in its
 * CCB. Before the timer. */
void sched_init(void);

/* End the calling thread: it never runs again and the reaper recycles
 * its record and stack after its final switch-out (threads/
 * thread_life.c, generated from thread_life.lean). The thread holds
 * no lock, no callout is armed for it and it is enrolled on no sleep
 * queue or turnstile: nothing will wake it, which is the discipline
 * the lifetime theorem assumes. A thread whose entry returns exits
 * through thread_start. */
void thread_exit(void) __attribute__((noreturn));

/* Create a kernel thread and make it runnable at priority prio, on
 * this CPU's queue. */
struct thread *thread_create(const char *name, void (*entry)(void *), void *arg, uint64_t prio);

/* The same, or THREAD_NONE with nothing made when the cap on threads
 * (threads/thread.h, thread_cap) is reached or no unit is to be had.
 * For a creator that runs once user programs exist, which can hold
 * every place; thread_create panics on that answer and is for the
 * creators that run before any user program can. */
struct thread *thread_create_try(const char *name, void (*entry)(void *), void *arg, uint64_t prio);

/* The same, pinned to this CPU: it is enqueued on this CPU's pinned
 * queue, served before the stealable one and never stolen, so it runs
 * here and nowhere else (scheduler/INVARIANTS.md, "Pinned threads"). */
struct thread *thread_create_pinned(const char *name, void (*entry)(void *), void *arg, uint64_t prio);

/* The same, made runnable on CPU cpu through its wake list and the
 * reschedule IPI: the remote stub wake, exercised. */
struct thread *thread_create_on(const char *name, void (*entry)(void *), void *arg, uint64_t prio,
                                struct ccb *cpu);

/* A user thread: attached to space S at creation, runnable at prio on
 * this CPU's queue; its first act is to enter ring 3 at rip with rsp
 * and arg in rdi (arch/x86_64/hal/user.h, user_enter). The caller
 * keeps S alive until the thread has exited. Thread context: the
 * start block comes from the slab. */
struct space;
struct thread *thread_create_user(const char *name, struct space *S, uint64_t rip, uint64_t rsp,
                                  uint64_t arg, uint64_t prio);

/* A user thread of group P entering ring 3 through a copy of the
 * frame f (clone: the parent's frame with the child's rax and rsp)
 * with the floating-point image fpu (an area of FPU_AREA_SIZE bytes,
 * arch/x86_64/hal/fpu.h: clone passes the parent's; NULL is the
 * reset state) and the thread's user-mode words u (the id user
 * space sees, the TLS base, the signal mask, the alternate stack;
 * NULL is all zero).
 * The record's proc and space are set before it is runnable. Thread
 * context. */
struct proc;
struct trap_frame;
struct user_init {
    uint64_t utid, fs_base, sigmask, alt_sp, alt_size, clear_child_tid,
             child_settid;                   /* clone's CLONE_CHILD_SETTID: the child's word, stored with
                                                the thread's id at its first act (user_thread_start) */
};
struct thread *thread_create_user_frame(const char *name, struct proc *P, struct space *S,
                                        const struct trap_frame *f, const void *fpu,
                                        const struct user_init *u, uint64_t prio);

/* The same in a record the caller had from thread_alloc and a start
 * block from thread_user_start_new: clone asks for both first, so that
 * the cap on threads (threads/thread.h, thread_cap) and a slab with no
 * room are errors it can still return, EAGAIN and ENOMEM, with nothing
 * made; a record not used after all goes back by thread_free, a block
 * by thread_user_start_free. The block becomes the thread's, which
 * frees it at its first act. */
struct thread *thread_create_user_frame_in(struct thread *t, void *start, const char *name,
                                           struct proc *P, struct space *S,
                                           const struct trap_frame *f, const void *fpu,
                                           const struct user_init *u, uint64_t prio);

/* A user thread's start block, from the slab: NULL when it has no
 * room. Thread context. */
void *thread_user_start_new(void);
void thread_user_start_free(void *start);

/* A kernel thread of group P (its space S): init's first thread,
 * which execs and enters ring 3 by itself. Any context that may
 * create threads. */
struct thread *thread_create_proc(const char *name, struct proc *P, struct space *S, uint64_t utid,
                                  void (*entry)(void *), uint64_t prio);

/* The stub wake (scheduler/INVARIANTS.md): BLOCKED -> WAKING, onto
 * CPU d's wake list, need-resched there (by IPI if d is another
 * CPU). False if t was not BLOCKED. Lock-free; from a stub or with
 * preemption disabled. */
bool sched_stub_wake(struct thread *t, struct ccb *d);

/* Wake t onto this CPU's wake list from thread context: the stub wake
 * with preemption disabled around it. Panics if t is not BLOCKED: the
 * caller's discipline (arm and block under one mask on the home CPU;
 * time/INVARIANTS.md) is what makes that impossible. */
void sched_wake(struct thread *t);

/* Insert t, RUNNING on this CPU or WAKING and held by it, on its home
 * queue: this CPU's pinned queue if t is pinned, else this CPU's
 * stealable queue, at the level its base and its lending counts say,
 * read under the queue's lock (sched_enqueue_lent, runqueue3.c).
 * Called by the generated wake-list drain and the switch's finish. */
void sched_enqueue_home(struct thread *t);

/* The reschedule IPI's stub: set need-resched here. */
void sched_resched_stub(void);

/* Pick and switch (loop.c, from loop.lean). Interrupts masked on
 * entry; returns, interrupts still masked, when this thread runs
 * again, or at once if nothing else is runnable (then the thread keeps
 * running, whatever `st`). Entered with the preemption count 0, or 1
 * by a thread that holds exactly the sleep-queue lock it recorded in
 * ccb.block_lock before blocking: the count is stored, not counted,
 * and the thread switched to drops it to 0 (concurrency/INVARIANTS.md,
 * "Sleep queue"). */
void schedule(uint64_t st);

/* After a switch, running as ccb.next: publish ccb.prev (RUNNABLE on
 * its home queue, or BLOCKED and then its sleep-queue lock served and
 * ccb.block_lock cleared) and drop the preemption count to 0. Called
 * by schedule, and by thread_start as a new thread's first act. */
void sched_finish(void);

/* Give up the CPU to anything runnable; returns when run again. */
void sched_yield(void);

/* The idle loop: mask, schedule, wait. Never returns. */
void sched_idle_loop(void) __attribute__((noreturn));

/* The scheduler's share of the tick stub: slice accounting. */
void sched_tick(void);
/* The ticks, every CPU's together, that found a thread of a better
 * level queued on the CPU than the level of the thread running. */
uint64_t sched_below_ticks(void);
/* Those that found the running thread's slice spent and only a worse
 * level queued there: the thread ran on. */
uint64_t sched_kept_ticks(void);
/* The passes, every CPU's together, that switched from a thread
 * that stays runnable to a thread popped from a worse level's list
 * (ccb.h, worse_picks; Linear PEB-726). */
uint64_t sched_worse_picks(void);
uint64_t sched_qback_hw(void);
/* The look at a runner the requeue cannot reach (lender_prims.h,
 * sched_mark_runner): how many reschedule interrupts it has sent,
 * over all CPUs; and a word that turns the look off, set only by
 * the boot word "nolook", so that the boot's judge can see the
 * tick's rule alone. 0 in every other boot. */
uint64_t sched_look_sends(void);
extern uint64_t sched_look_off;
/* A word that sets a boot apart from the requeue's limit on loans
 * taken back (runqueue.h, LEND_BACK_MAX; lender_prims.h,
 * lend_back_panic): set only by the boot word "requeue", whose
 * exercise makes loans by hand and takes them back thousands of
 * times in one stay, before any thread runs. 0 in every other boot. */
extern uint64_t sched_loans_by_hand;
/* A word that sets a boot apart from the rule that a pinned thread is
 * of the best level (thread_create_pinned panics otherwise): set
 * only by the boot words of the exercises that pin threads at levels
 * 1 and 2 on purpose ("selftest=stale", "selftest=wakepass", "storm",
 * "requeue"), before any thread is made. 0 in every other boot. Why
 * the rule: the pick takes the pinned queue first among the levels
 * within its limit and the tick orders a CPU's two queues by level
 * alone; with every pinned thread at level 0 the two agree
 * (scheduler/INVARIANTS.md, "Preemption is bounded"). No theorem
 * reads the rule. */
extern uint64_t sched_pins_below_top;

/* Called by entry.S after the dispatcher, interrupts masked: preempt
 * if need-resched is set and preemption is enabled. */
void sched_irq_exit(void);
