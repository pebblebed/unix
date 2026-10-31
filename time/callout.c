/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Callouts and the timer thread. Trusted; the handoff from the tick
 * stub is the proved handoff.c.
 *
 * Guard of ccb[c].callouts and the callouts on it: interrupts masked
 * on CPU c. The stub reads the head masked; threads edit the list
 * masked; a masked thread cannot be preempted, so it stays on c for
 * the edit. The timer thread of c is pinned to c, so it is the only
 * runner of c's callouts, and it never runs while a thread of c is
 * masked between arming a callout and blocking (sleep_ticks): that is
 * the "arm and block under one mask" discipline that makes every
 * callout wake find its sleeper BLOCKED (time/INVARIANTS.md). */
#include <stddef.h>
#include "time/callout.h"
#include "time/handoff.h"
#include "scheduler/sched.h"
#include "scheduler/ccb.h"
#include "threads/thread.h"
#include "threads/thread_prims.h"
#include "arch/x86_64/hal/intr.h"
#include "devices/console/console.h"
#include "lib/panic.h"

#define TIMER_PRIO 0                        /* above every other thread; scheduler policy */

static struct ccb *me(void) { return &ccb[cpu_id()]; }

/* Deadlines are in this CPU's own ticks (ccb.ticks advances once per T
 * here; ticks_read sums every CPU's). */
static uint64_t now(void) { return me()->ticks; }

bool callout_due(void)
{
    struct callout *co = me()->callouts;
    return co != NULL && co->deadline <= now();
}

void callout_set(struct callout *co, uint64_t ticks, void (*fn)(void *), void *arg)
{
    bool was = intr_disable();
    struct ccb *c = me();
    if (co->armed)
        panic("callout_set: already armed");
    co->deadline = now() + ticks;
    co->fn = fn;
    co->arg = arg;
    co->cpu = c->id;
    co->armed = 1;
    struct callout **pp = &c->callouts;
    while (*pp != NULL && (*pp)->deadline <= co->deadline)
        pp = &(*pp)->next;
    co->next = *pp;
    *pp = co;
    intr_set(was);
}

bool callout_cancel(struct callout *co)
{
    bool was = intr_disable();
    struct ccb *c = me();
    bool removed = false;
    if (co->armed) {
        if (co->cpu != c->id)
            panic("callout_cancel: callout of cpu %lu cancelled on cpu %lu", co->cpu, c->id);
        for (struct callout **pp = &c->callouts; *pp != NULL; pp = &(*pp)->next) {
            if (*pp == co) {
                *pp = co->next;
                co->armed = 0;
                removed = true;
                break;
            }
        }
    }
    intr_set(was);
    return removed;
}

/* One handling pass of the timer thread: unlink everything due, then
 * run it unmasked. A callout's function may arm callouts, including
 * its own again. */
static void callout_run_due(void *unused)
{
    (void)unused;
    for (;;) {
        intr_disable();
        struct ccb *c = me();
        struct callout *co = c->callouts;
        if (co == NULL || co->deadline > now()) {
            intr_set(true);
            return;
        }
        c->callouts = co->next;
        co->armed = 0;
        intr_set(true);
        co->fn(co->arg);
    }
}

static void timer_thread_main(void *unused)
{
    (void)unused;
    handoff_loop(&me()->timer_pending, callout_run_due, NULL);
}

void callout_init_cpu(void)
{
    struct ccb *c = me();
    struct thread *t = thread_create_pinned("timer", timer_thread_main, NULL, TIMER_PRIO);
    c->timer_thread = t;                     /* the stub posts to it from now on */
    printk("sched: cpu %lu timer is thread %lu\n", c->id, thread_index(t));
}

/* The tick stub's share: hand off to the timer thread if a callout is
 * due. Masked, on the interrupted context. */
void callout_tick_stub(void)
{
    struct ccb *c = me();
    if (c->timer_thread != THREAD_NONE && callout_due())
        handoff_post(&c->timer_pending, c->timer_thread);
}

static void sleep_wake(void *arg)
{
    sched_wake((struct thread *)arg);
}

void sleep_ticks(uint64_t ticks)
{
    struct callout co = { 0 };
    bool was = intr_disable();               /* arm and block under one mask */
    callout_set(&co, ticks, sleep_wake, (void *)me()->current);
    schedule(SCHED_BLOCK);
    intr_set(was);
}
