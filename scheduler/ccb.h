/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The CPU control block: one per CPU, reached by cpu_id(), cache-line
 * aligned and split by writer (PLAN.md, design 2). Generated code
 * reaches its fields as ccb[i].field; the proofs see a name and an
 * index. Layout is this header's business, checked below. */
#pragma once
#include <stdint.h>
#include "concurrency/corelock.h"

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

    /* Line 1: remote-written. */
    _Alignas(CACHE_LINE) uint64_t wake_head; /* wakelist.lean */
    uint64_t resched_pending;                /* remote need-resched; milestone 5 */

    /* Line 2: the run queue, under rq_lock. runqueue.lean */
    _Alignas(CACHE_LINE) struct corelock rq_lock;
    uint64_t rq_head[NPRIO];
    uint64_t rq_tail[NPRIO];
};

/* The generated run queue code indexes heads and tails by q*NPRIO+p. */
#define RQ_HEAD(i) (ccb[(i) / NPRIO].rq_head[(i) % NPRIO])
#define RQ_TAIL(i) (ccb[(i) / NPRIO].rq_tail[(i) % NPRIO])

#define MAX_CPUS 8
extern struct ccb ccb[MAX_CPUS];

_Static_assert(sizeof(struct ccb) % CACHE_LINE == 0, "ccb is whole lines");
_Static_assert(__builtin_offsetof(struct ccb, id) == 0, "cpu_id reads gs:0");
_Static_assert(__builtin_offsetof(struct ccb, wake_head) == CACHE_LINE, "remote line");
_Static_assert(__builtin_offsetof(struct ccb, rq_lock) == 2 * CACHE_LINE, "rq line");
