/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The scheduler's entry points. scheduler/INVARIANTS.md. The run queue,
 * wake list and thread transitions are the proved modules; this file
 * is the trusted loop that composes them (PLAN.md, proof 3c). */
#pragma once
#include <stdint.h>

/* What the current thread becomes when the scheduler switches away. */
#define SCHED_YIELD 1     /* RUNNABLE: back on this CPU's queue */
#define SCHED_BLOCK 2     /* BLOCKED: woken later by thread_wake */

/* The boot context becomes this CPU's idle thread. Before the timer. */
void sched_init(void);

/* Create a kernel thread and make it runnable at priority prio. */
uint64_t thread_create(const char *name, void (*entry)(void *), void *arg, uint64_t prio);

/* Pick and switch. Interrupts masked on entry; returns, interrupts
 * still masked, when this thread runs again, or at once if nothing
 * else is runnable (then the thread keeps running, whatever `st`). */
void schedule(uint64_t st);

/* Give up the CPU to anything runnable; returns when run again. */
void sched_yield(void);

/* The idle loop: mask, schedule, wait. Never returns. */
void sched_idle_loop(void) __attribute__((noreturn));

/* The scheduler's share of the tick stub: slice accounting. */
void sched_tick(void);

/* Called by entry.S after the dispatcher, interrupts masked: preempt
 * if need-resched is set and preemption is enabled. */
void sched_irq_exit(void);
