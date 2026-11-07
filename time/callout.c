/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Callouts and the timer thread. Trusted; the handoff from the tick
 * stub is the proved handoff.c.
 *
 * Guard of ccb[c].callouts and the callouts on it: the core lock
 * callout_lock[c] (class callout, concurrency/LOCKORDER), taken with
 * interrupts masked, so that a function running under it on the
 * timer thread is not interrupted by a tick: by a thread arming on
 * c, by a thread cancelling from any CPU, and by c's timer thread,
 * which runs each due callout's function under it; the stub reads
 * the head without it (callout_due). So after callout_cancel returns
 * the function is not running and will not run, whatever CPU the
 * caller is on; a sleeper that is woken elsewhere and cancels its
 * callout relies on that (scheduler/sleepq.c; PLAN.md, decision
 * 15). A function runs with preemption off and may take a sleepq
 * lock (that is the order: callout, then sleepq) and nothing else.
 * sleep_ticks is the kernel's own sleep for a thread with no channel
 * (time/INVARIANTS.md: arm and block under one mask, so the wake
 * finds its sleeper BLOCKED). */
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

static struct corelock callout_lock[MAX_CPUS];

static bool lock(uint64_t cpu)
{
    bool was = intr_disable();
    corelock_acquire(&callout_lock[cpu]);
    return was;
}

static void unlock(uint64_t cpu, bool was)
{
    corelock_release(&callout_lock[cpu]);
    intr_set(was);
}

static struct ccb *me(void) { return &ccb[cpu_id()]; }

/* Deadlines are in this CPU's own ticks (ccb.ticks advances once per T
 * here; ticks_read sums every CPU's). */
static uint64_t now(void) { return me()->ticks; }

/* The stub's question, answered without the lock: a core lock's
 * release may schedule, which a stub must not do, and the answer
 * need only be right eventually. A cancel on another CPU may be
 * changing the list: the head is one word, its deadline another,
 * and a stale pair costs a handoff that finds nothing due or a
 * callout seen one tick late, both within "no earlier than". The
 * timer thread's own check is under the lock. */
bool callout_due(void)
{
    struct ccb *c = me();
    struct callout *co = __atomic_load_n(&c->callouts, __ATOMIC_ACQUIRE);
    return co != NULL && __atomic_load_n(&co->deadline, __ATOMIC_ACQUIRE) <= now();
}

void callout_set(struct callout *co, uint64_t ticks, void (*fn)(void *), void *arg)
{
    bool was = intr_disable();                   /* stay on this CPU: the deadline is in its ticks */
    struct ccb *c = me();
    corelock_acquire(&callout_lock[c->id]);      /* masked already */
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
    corelock_release(&callout_lock[c->id]);
    intr_set(was);
}

bool callout_cancel(struct callout *co)
{
    bool removed = false;
    uint64_t cpu = __atomic_load_n(&co->cpu, __ATOMIC_ACQUIRE);   /* the arming CPU's; 0 if never armed */
    bool was = lock(cpu);                        /* taken even when co has fired: a running function holds it */
    if (co->armed) {
        for (struct callout **pp = &ccb[cpu].callouts; *pp != NULL; pp = &(*pp)->next) {
            if (*pp == co) {
                *pp = co->next;
                co->armed = 0;
                removed = true;
                break;
            }
        }
    }
    unlock(cpu, was);
    return removed;
}

/* One handling pass of the timer thread: unlink each due callout and
 * run its function under the lock, so a cancel from anywhere waits
 * for it. The function may not arm a callout on this CPU (the lock is
 * held); a sleeper re-arms its own after it wakes. */
static void callout_run_due(void *unused)
{
    (void)unused;
    struct ccb *c = me();
    for (;;) {
        bool was = lock(c->id);
        struct callout *co = c->callouts;
        if (co == NULL || co->deadline > now()) {
            unlock(c->id, was);
            return;
        }
        c->callouts = co->next;
        co->armed = 0;
        co->fn(co->arg);                         /* masked, under the lock */
        unlock(c->id, was);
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
    printk("sched: cpu %lu timer is thread %lu\n", c->id, thread_tid(t));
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
