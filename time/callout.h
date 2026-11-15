/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Callouts and the timer thread. time/INVARIANTS.md. A callout is a
 * function to run no earlier than a deadline, on the CPU that set it,
 * by that CPU's timer thread. The tick stub notices that a callout
 * may be due and hands off to the timer thread by the pending-flag
 * protocol proved in handoff.lean. A CPU's callouts are a doubly
 * linked list in no order: setting one and cancelling one walk
 * nothing, and the timer thread's pass over the list examines at most
 * CALLOUT_BATCH of them in one masked section (PLAN.md, X12c). */
#pragma once
#include <stdbool.h>
#include <stdint.h>

/* The callouts a pass examines in one masked section, at most
 * (callout.lean's CALLOUT_BATCH, the same number; proposed in X12c,
 * the owner's to change, here and there together). */
#define CALLOUT_BATCH 16
/* The hint when the pass is past no callout: no tick count reaches it
 * (callout.lean's CALLOUT_NEVER, the same number). */
#define CALLOUT_NEVER UINT64_MAX

struct callout {
    uint64_t deadline;              /* in ticks (ticks_read) */
    void (*fn)(void *);
    void *arg;
    struct callout *next;           /* this CPU's list, in no order */
    struct callout *prev;           /* its back link, so an unlink needs no walk */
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

/* The tick stub's question: may a callout of this CPU's be due? (Has
 * the hint, no later than any deadline the pass is past, been
 * reached?) */
bool callout_due(void);

/* Block the calling thread for at least `ticks` ticks. */
void sleep_ticks(uint64_t ticks);
