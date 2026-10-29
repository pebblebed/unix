/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Callouts and the timer thread. time/INVARIANTS.md. A callout is a
 * function to run no earlier than a deadline, on the CPU that set it,
 * by that CPU's timer thread. The tick stub notices a due callout and
 * hands off to the timer thread by the pending-flag protocol proved
 * in handoff.lean. */
#pragma once
#include <stdbool.h>
#include <stdint.h>

struct callout {
    uint64_t deadline;              /* in ticks (ticks_read) */
    void (*fn)(void *);
    void *arg;
    struct callout *next;           /* this CPU's list, by deadline */
    uint64_t cpu;                   /* the CPU whose list it is on */
    uint64_t armed;                 /* on a list; cleared when it fires or is cancelled */
};

/* Per CPU, after sched_init: create this CPU's pinned timer thread. */
void callout_init_cpu(void);

/* Arm co to run fn(arg) on this CPU no earlier than `ticks` ticks from
 * now. co must not be armed. Any context on this CPU except a stub. */
void callout_set(struct callout *co, uint64_t ticks, void (*fn)(void *), void *arg);

/* Disarm co if it has not fired; true if it was removed. Same CPU as
 * callout_set (the list is CPU-local; a cross-CPU cancel waits for
 * the cross-call facility, PLAN.md milestone 9). On return co's
 * function is not running and will not run: callouts run on the timer
 * thread, which this CPU's other threads cannot preempt mid-callout. */
bool callout_cancel(struct callout *co);

/* The tick stub's question: is this CPU's earliest callout due? */
bool callout_due(void);

/* Block the calling thread for at least `ticks` ticks. */
void sleep_ticks(uint64_t ticks);
