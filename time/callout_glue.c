/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The callouts' trusted share. callout_set, callout_cancel and the
 * timer thread's pass callout_run_due are callout.c, generated from
 * callout.lean and proved (time/callout_thm.lean, callout_tso.lean).
 * Here: the storage of the locks, the running words, the cursors and
 * the hints; the tick stub's question, asked without the lock (in the
 * model a read of any value, of which nothing is proved but that the
 * stub goes on); the timer thread and its creation; and sleep_ticks.
 *
 * Guard of ccb[c].callouts and the callouts on it: the core lock
 * callout_lock[c] (class callout, concurrency/LOCKORDER), taken with
 * interrupts masked. A function runs on the timer thread after that
 * lock is released and the mask restored (PLAN.md, X12a): it holds no
 * callout lock, may take a sleepq lock and nothing else, and must not
 * block. callout_running[c] names the callout whose function CPU c's
 * timer thread is at; callout_cancel waits on it. sleep_ticks is the
 * kernel's own sleep for a thread with no channel
 * (time/INVARIANTS.md: arm and block under one mask, so the wake
 * finds its sleeper BLOCKED). */
#include <stddef.h>
#include "time/callout.h"
#include "time/callout_prims.h"
#include "time/handoff.h"
#include "threads/thread.h"
#include "devices/console/console.h"

#define TIMER_PRIO 0                        /* above every other thread; scheduler policy */

struct corelock callout_lock[MAX_CPUS];
struct callout *callout_running[MAX_CPUS];
struct callout *callout_scan[MAX_CPUS];      /* the pass's cursor, under callout_lock[c] */
uint64_t callout_min[MAX_CPUS];              /* the hint; the stub reads it unlocked */

static struct ccb *me(void) { return &ccb[cpu_id()]; }

/* The stub's question, answered without the lock: a core lock's
 * release may schedule, which a stub must not do, and the answer
 * need only be right eventually. The hint is one word, no later than
 * the deadline of any callout on this CPU's list that the pass is
 * past (callout_thm.lean, hint_low, of the program; this read is
 * outside it). A set or a pass on this CPU may be writing it: the
 * stub interrupts neither (both write masked), so on its own CPU it
 * reads a whole value; a stale one costs a handoff that finds nothing
 * due (a cancelled callout's deadline stays in the hint until the
 * next pass) and never a missed callout, since the pass itself looks
 * at the hint again, under the lock, before it returns
 * (run_due_clean). Deadlines are in this CPU's own ticks (ccb.ticks
 * advances once per T here; ticks_read sums every CPU's). */
bool callout_due(void)
{
    struct ccb *c = me();
    return __atomic_load_n(&callout_min[c->id], __ATOMIC_ACQUIRE) <= c->ticks;
}

/* One handling pass of the timer thread, as handoff_loop calls it. */
static void run_due(void *unused)
{
    (void)unused;
    callout_run_due();
}

static void timer_thread_main(void *unused)
{
    (void)unused;
    handoff_loop(&me()->timer_pending, run_due, NULL);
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
    /* The wake is co's function, called outside the list's lock: wait
     * for the timer thread to be done with co before the frame that
     * holds it dies (and disarm it, had the wake come from elsewhere).
     * Unmasked: the wait is the cancel's own. */
    (void)callout_cancel(&co);
}
