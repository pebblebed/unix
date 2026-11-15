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

/* A callout's function. */
typedef void (*callout_fn_t)(void *);

/* Per CPU, after sched_init: create this CPU's pinned timer thread. */
void callout_init_cpu(void);

/* Arm co to run fn(arg) on this CPU no earlier than `ticks` ticks from
 * now. co must not be armed, and its owner arms it again only after
 * a callout_cancel of it has returned. Any context on this CPU except
 * a stub. fn runs on the timer thread with no callout lock held and
 * interrupts unmasked (the list's lock is released first): it may
 * take a sleepq lock and must not block. */
void callout_set(struct callout *co, uint64_t ticks, callout_fn_t fn, void *arg);

/* Disarm co if it has not fired; true if it was removed. From any
 * CPU, holding no sleepq lock and unmasked. On return co's function
 * is not running and will not run: a cancel that finds co fired looks
 * at the arming CPU's callout_running under the list's lock and goes
 * round, unmasked between rounds, while that names co
 * (callout_thm.lean, cancel_sync). */
bool callout_cancel(struct callout *co);

/* The tick stub's question: is this CPU's earliest callout due? */
bool callout_due(void);

/* Block the calling thread for at least `ticks` ticks. */
void sleep_ticks(uint64_t ticks);
