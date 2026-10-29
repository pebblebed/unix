/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The scheduler loop. Trusted; composes the proved primitives.
 *
 * The switch protocol. The thread switched away from is published,
 * as RUNNABLE on the queue or as BLOCKED, only after the switch has
 * completed, by the thread switched to (sched_finish), so a thread is
 * never claimable while its stack is live. The order of stores keeps
 * ccb.current consistent with thread state at every step: for a
 * yield, current := next, then prev goes RUNNABLE under the queue
 * lock; for a block, prev goes BLOCKED with current := 0, then
 * current := next. Idle is per CPU, never on a queue, always RUNNING.
 *
 * Preemption count lives in the CCB and is 1 across every switch, so
 * every thread resumes at the count it switched out at. */
#include <stddef.h>
#include "scheduler/sched.h"
#include "scheduler/ccb.h"
#include "scheduler/runqueue.h"
#include "scheduler/wakelist.h"
#include "threads/thread.h"
#include "threads/thread_prims.h"
#include "arch/x86_64/hal/intr.h"
#include "arch/x86_64/hal/ctx.h"
#include "devices/console/console.h"
#include "lib/panic.h"
#include "arch/x86_64/hal/smp.h"

#define SLICE_TICKS 5          /* the timeslice, in ticks; T is still symbolic */

extern uint8_t thread_stacks[MAX_THREADS + 1][THREAD_STACK_SIZE];

/* Thread ids are handed out by one atomic fetch-add, so sched_init on
 * several booting CPUs and thread_create on any of them never collide.
 * Ids are never reused; a free list comes with thread exit. */
static uint64_t next_tid;

static uint64_t tid_alloc(void)
{
    uint64_t t = __atomic_fetch_add(&next_tid, 1, __ATOMIC_ACQ_REL) + 1;
    if (t > MAX_THREADS)
        panic("thread table full");
    return t;
}

static struct ccb *me(void) { return &ccb[cpu_id()]; }

/* Per CPU, once, before this CPU takes interrupts. The boot context
 * becomes the idle thread. Its state is written directly: it is
 * already running, was never BLOCKED, RUNNABLE or on a queue, and no
 * other CPU can name it yet. This is the one state write outside the
 * proved transitions (scheduler/INVARIANTS.md, "Idle thread"). */
void sched_init(void)
{
    struct ccb *c = me();
    uint64_t t = tid_alloc();
    threads[t].name = "idle";
    threads[t].prio = NPRIO - 1;
    threads[t].state = THREAD_RUNNING;
    c->idle = t;
    c->current = t;
    c->slice = SLICE_TICKS;
    printk("sched: cpu %lu idle is thread %lu\n", cpu_id(), t);
}

/* After a switch, running as ccb.next: publish ccb.prev. */
static void sched_finish(void)
{
    struct ccb *c = me();
    uint64_t prev = c->prev, next = c->next;
    if (prev == c->idle) {
        thread_set_current(next);
        return;
    }
    if (c->prev_state == SCHED_YIELD) {
        thread_set_current(next);
        sched_enqueue(prev, threads[prev].prio);
        return;
    }
    thread_switched_out(prev, THREAD_BLOCKED);
    thread_set_current(next);
}

/* First code of a new thread, from ctx_entry: finish the switch that
 * brought us here, drop to preemptible, unmask, run, exit. */
void thread_start(void (*entry)(void *), void *arg)
{
    sched_finish();
    me()->preempt_count--;
    intr_set(true);
    entry(arg);
    intr_disable();
    schedule(SCHED_BLOCK);                   /* exit: never woken */
    panic("exited thread %lu ran again", me()->current);
}

uint64_t thread_create(const char *name, void (*entry)(void *), void *arg, uint64_t prio)
{
    uint64_t t = tid_alloc();
    threads[t].name = name;
    threads[t].prio = prio;
    threads[t].entry = entry;
    threads[t].arg = arg;
    threads[t].rsp = ctx_stack_init(thread_stacks[t], THREAD_STACK_SIZE, entry, arg);
    if (!thread_wake(t))                     /* BLOCKED -> WAKING */
        panic("new thread %lu not BLOCKED", t);
    sched_enqueue(t, prio);                  /* WAKING -> RUNNABLE, on the queue */
    return t;
}

void schedule(uint64_t st)
{
    struct ccb *c = me();
    c->preempt_count++;
    uint64_t cur = c->current;
    wakelist_drain();
    uint64_t self = cpu_id();
    uint64_t next = sched_pick(self);
    /* Steal: an idle CPU pulls from the others' queues, in order from
     * its neighbour. One lock at a time; sched_pick(q) for q != self
     * is the proved steal (runqueue.lean). */
    if (next == 0 && cur == c->idle) {
        uint64_t n = smp_online();
        for (uint64_t i = 1; i < n && next == 0; i++)
            next = sched_pick((self + i) % n);
    }
    if (next == 0) {
        if (cur == c->idle || st == SCHED_YIELD) {
            c->need_resched = 0;
            c->slice = SLICE_TICKS;
            c->preempt_count--;
            return;                          /* keep running */
        }
        next = c->idle;                      /* block with nothing else to run */
    }
    c->prev = cur;
    c->prev_state = st;
    c->next = next;
    c->need_resched = 0;
    c->slice = SLICE_TICKS;
    ctx_switch(&threads[cur].rsp, threads[next].rsp);
    sched_finish();                          /* back: publish whoever we came from */
    c = me();
    c->preempt_count--;
}

void sched_idle_loop(void)
{
    /* Mask, give the scheduler a chance, else wait. schedule() returns
     * at once with nothing runnable; intr_wait is sti;hlt, and a tick
     * latched during schedule wakes it (intr.lean, wait_no_window). */
    for (;;) {
        intr_disable();
        schedule(SCHED_YIELD);
        intr_wait();
    }
}

void sched_yield(void)
{
    bool was = intr_disable();
    schedule(SCHED_YIELD);
    intr_set(was);
}

void sched_tick(void)
{
    struct ccb *c = me();
    c->ticks++;
    if (c->current != c->idle && c->slice > 0 && --c->slice == 0)
        c->need_resched = 1;
}

void sched_irq_exit(void)
{
    struct ccb *c = me();
    if (c->need_resched && c->preempt_count == 0)
        schedule(SCHED_YIELD);
}
