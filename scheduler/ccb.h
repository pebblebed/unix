/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The CPU control block: one per CPU, reached by cpu_id(), cache-line
 * aligned and split by writer (PLAN.md, design 2). Generated code
 * reaches its fields as ccb[i].field; the proofs see a name and an
 * index. Layout is this header's business, checked below. */
#pragma once
#include <stdint.h>
#include "concurrency/corelock.h"

struct callout;

#define CACHE_LINE 128            /* two 64-byte lines: adjacent-line prefetch */
#define NPRIO 4                   /* priority levels; runqueue.lean */

struct ccb {
    /* Line 0: owner-written, hot. */
    _Alignas(CACHE_LINE) uint64_t id;        /* this CPU's index; at offset 0 for cpu_id() */
    uint64_t current;                        /* thread running here; 0 none */
    uint64_t preempt_count;                  /* > 0: no preemption */
    uint64_t need_resched;                   /* set by the tick; read on irq exit */
    uint64_t ticks;                          /* this CPU's ticks */
    uint64_t slice;                          /* ticks left in current's slice */
    uint64_t idle;                           /* this CPU's idle thread */
    uint64_t prev, prev_state, next;         /* the switch in progress; sched.c */
    uint64_t apic_id;                        /* hardware id, for IPIs */
    uint64_t timer_thread;                   /* this CPU's pinned timer thread; 0 until created */
    uint64_t timer_pending;                  /* the handoff flag: tick stub -> timer thread (time/handoff.lean) */
    uint64_t resched_ipis;                   /* reschedule IPIs taken here; counted by its stub */
    struct callout *callouts;                /* this CPU's callouts by deadline; edited masked here (time/callout.c) */
    uint64_t block_lock;                     /* sleep-queue lock index the blocking switch in progress holds, 0 none;
                                                set by the blocker before schedule(SCHED_BLOCK), served and cleared
                                                by the thread switched to (loop.lean, finish; scheduler/sleepq.h) */

    /* Line 1: remote-written. */
    _Alignas(CACHE_LINE) uint64_t wake_head; /* wakelist.lean */

    /* Line 2: the stealable run queue (queue index cpu), under rq_lock.
     * runqueue.lean */
    _Alignas(CACHE_LINE) struct corelock rq_lock;
    uint64_t rq_head[NPRIO];
    uint64_t rq_tail[NPRIO];

    /* Line 3: the pinned run queue (queue index MAX_CPUS + cpu), served
     * by this CPU alone, under pin_lock. Same generated code, same lock
     * class; scheduler/INVARIANTS.md "Pinned threads". */
    _Alignas(CACHE_LINE) struct corelock pin_lock;
    uint64_t pin_head[NPRIO];
    uint64_t pin_tail[NPRIO];
};

#define MAX_CPUS 8
#define NQUEUES (2 * MAX_CPUS)             /* NQUEUES in runqueue.lean */
#define PINNED_QUEUE(cpu) (MAX_CPUS + (cpu))
extern struct ccb ccb[MAX_CPUS];

/* The generated run queue code indexes heads and tails by q*NPRIO+p and
 * locks by q; queue q < MAX_CPUS is CPU q's stealable queue, queue
 * MAX_CPUS + c is CPU c's pinned queue. */
static inline uint64_t *rq_head_ptr(uint64_t i)
{
    uint64_t q = i / NPRIO, p = i % NPRIO;
    return q < MAX_CPUS ? &ccb[q].rq_head[p] : &ccb[q - MAX_CPUS].pin_head[p];
}
static inline uint64_t *rq_tail_ptr(uint64_t i)
{
    uint64_t q = i / NPRIO, p = i % NPRIO;
    return q < MAX_CPUS ? &ccb[q].rq_tail[p] : &ccb[q - MAX_CPUS].pin_tail[p];
}
static inline struct corelock *RQ_LOCK(uint64_t q)
{
    return q < MAX_CPUS ? &ccb[q].rq_lock : &ccb[q - MAX_CPUS].pin_lock;
}
#define RQ_HEAD(i) (*rq_head_ptr(i))
#define RQ_TAIL(i) (*rq_tail_ptr(i))

_Static_assert(sizeof(struct ccb) % CACHE_LINE == 0, "ccb is whole lines");
_Static_assert(__builtin_offsetof(struct ccb, id) == 0, "cpu_id reads gs:0");
_Static_assert(__builtin_offsetof(struct ccb, wake_head) == CACHE_LINE, "remote line");
_Static_assert(__builtin_offsetof(struct ccb, rq_lock) == 2 * CACHE_LINE, "rq line");
_Static_assert(__builtin_offsetof(struct ccb, pin_lock) == 3 * CACHE_LINE, "pinned rq line");
