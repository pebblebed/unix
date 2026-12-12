/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The CPU control block: one per CPU, reached by cpu_id(), cache-line
 * aligned and split by writer (PLAN.md, design 2). A CPU is a
 * `struct ccb *` outside this file; generated code reaches its fields
 * as me->field and converts to the index (ccb_index) only for queue
 * numbers and the steal rotation; the proofs see a name and an index.
 * Layout is this header's business, checked below. */
#pragma once
#include <stdint.h>
#include "arch/x86_64/hal/asm_offsets.h"
#include "concurrency/corelock.h"
#include "threads/thread.h"

struct callout;
struct space;
struct xcall;

#define CACHE_LINE 128            /* two 64-byte lines: adjacent-line prefetch */
#define NPRIO 4                   /* priority levels; runqueue2.lean */

struct ccb {
    /* Lines 0 and 1: owner-written, hot. */
    _Alignas(CACHE_LINE) uint64_t id;        /* this CPU's index; at offset 0 for cpu_id() */
    struct thread *current;                  /* thread running here; THREAD_NONE none */
    uint64_t preempt_count;                  /* > 0: no preemption */
    uint64_t need_resched;                   /* set by the tick; read on irq exit */
    uint64_t ticks;                          /* this CPU's ticks */
    uint64_t slice;                          /* ticks left in current's slice */
    struct thread *idle;                     /* this CPU's idle thread */
    struct thread *prev;                     /* the switch in progress; sched.c */
    uint64_t prev_state;
    struct thread *next;
    uint64_t apic_id;                        /* hardware id, for IPIs */
    struct thread *timer_thread;             /* this CPU's pinned timer thread; THREAD_NONE until created */
    uint64_t timer_pending;                  /* the handoff flag: tick stub -> timer thread (time/handoff.lean) */
    uint64_t resched_ipis;                   /* reschedule IPIs taken here; counted by its stub */
    struct callout *callouts;                /* this CPU's callouts by deadline; edited masked here (time/callout.c) */
    uint64_t block_lock;                     /* sleep-queue lock index the blocking switch in progress holds, 0 none;
                                                set by the blocker before schedule(SCHED_BLOCK), served and cleared
                                                by the thread switched to (loop.lean, finish; scheduler/sleepq.h) */
    struct space *space;                     /* the space whose root this CPU has loaded; 0 before the first
                                                space_switch (vm/space_switch.c, emitted; vm/space.h) */
    uint64_t xcalls;                         /* cross-call handlers run here; counted by xcall_drain */
    uint64_t kstack_top;                     /* the current thread's kernel stack top while it may be in
                                                ring 3: the syscall entry's rsp (arch/x86_64/hal/user.c) */
    uint64_t user_rsp;                       /* the syscall entry's scratch for the user rsp, masked */
    struct thread *wake_rest;                /* what this CPU's last drain left of its chain; THREAD_NONE at
                                                boot; read and written by wakelist_drain on this CPU alone
                                                (wakebatch.lean, the heads' word at cpu + MAX_CPUS) */
    uint64_t below_ticks;                    /* ticks that found a thread of a better level queued here
                                                than the level of the thread running (sched.c, sched_tick;
                                                read by /dev/null's MEM_GETSCHED) */
    uint64_t kept_ticks;                     /* ticks that found the running thread's slice spent, nothing of
                                                its level or better queued here and a worse level queued:
                                                it ran on (sched_tick; MEM_GETSCHED) */
    uint64_t qback_hw;                       /* the most loans taken back from one thread in one stay on a
                                                run queue (thread.h, qback), of the threads this CPU has
                                                enqueued: folded in by sched_enqueue_home before it clears
                                                the thread's count; this CPU alone writes it, masked or in
                                                a pass; a thread still queued is not yet in it */
    uint64_t look_sends;                     /* reschedule interrupts sched_mark_runner has sent FROM this
                                                CPU (scheduler/lender_prims.h; Linear PEB-1169, (b)): its
                                                caller has preemption off; read by the boot's judge */
    uint64_t lender;                         /* 1 while this CPU is inside a lender's requeue, masked
                                                (scheduler/lender_prims.h: set by lender_enter, cleared by
                                                lender_leave, written by nothing else, which
                                                tools/lendersites.py checks of the source); read by the
                                                lock-order checker (concurrency/lockorder.c, RQ_UNDER_LENT) */

    uint64_t worse_picks;                    /* passes that switched from a thread that stays runnable to a
                                                thread popped from a worse level's list than the one the
                                                outgoing thread was then linked on (sched.c,
                                                sched_enqueue_home; MEM_GETSCHED); this CPU alone writes
                                                it, in a pass. Linear PEB-726 */

    /* Line 2: remote-written. */
    _Alignas(CACHE_LINE) struct thread *wake_head; /* wakelist.lean */
    struct xcall *xcall_head;                /* the cross-call mailbox (concurrency/xcall.c) */

    /* Line 3: the stealable run queue (queue index cpu), under rq_lock.
     * runqueue2.lean */
    _Alignas(CACHE_LINE) struct corelock rq_lock;
    struct thread *rq_head[NPRIO];
    struct thread *rq_tail[NPRIO];

    /* Line 4: the pinned run queue (queue index MAX_CPUS + cpu), served
     * by this CPU alone, under pin_lock. Same generated code, same lock
     * class; scheduler/INVARIANTS.md "Pinned threads". */
    _Alignas(CACHE_LINE) struct corelock pin_lock;
    struct thread *pin_head[NPRIO];
    struct thread *pin_tail[NPRIO];

    /* Lines 5 and 6: this CPU's idle thread, the boot context, on the
     * boot stack; the one thread not from the cache. idle points here.
     * scheduler/INVARIANTS.md, "Idle thread". */
    struct thread idle_thread;
};

#define MAX_CPUS 8
#define NQUEUES (2 * MAX_CPUS)             /* NQUEUES in runqueue2.lean */
#define PINNED_QUEUE(cpu) (MAX_CPUS + (cpu))
extern struct ccb ccb[MAX_CPUS];

/* The generated run queue code indexes heads and tails by q*NPRIO+p and
 * locks by q; queue q < MAX_CPUS is CPU q's stealable queue, queue
 * MAX_CPUS + c is CPU c's pinned queue. */
static inline struct thread **rq_head_ptr(uint64_t i)
{
    uint64_t q = i / NPRIO, p = i % NPRIO;
    return q < MAX_CPUS ? &ccb[q].rq_head[p] : &ccb[q - MAX_CPUS].pin_head[p];
}
static inline struct thread **rq_tail_ptr(uint64_t i)
{
    uint64_t q = i / NPRIO, p = i % NPRIO;
    return q < MAX_CPUS ? &ccb[q].rq_tail[p] : &ccb[q - MAX_CPUS].pin_tail[p];
}
static inline struct corelock *RQ_LOCK(uint64_t q)
{
    return q < MAX_CPUS ? &ccb[q].rq_lock : &ccb[q - MAX_CPUS].pin_lock;
}
/* A block by index and back; emitted code holds a `struct ccb *` and
 * converts only where it needs the index (queue numbers, the steal
 * rotation). */
static inline uint64_t ccb_index(const struct ccb *c) { return c->id; }
static inline struct ccb *ccb_at(uint64_t i) { return &ccb[i]; }
#define RQ_HEAD(i) (*rq_head_ptr(i))
#define RQ_TAIL(i) (*rq_tail_ptr(i))

_Static_assert(sizeof(struct ccb) % CACHE_LINE == 0, "ccb is whole lines");
_Static_assert(__builtin_offsetof(struct ccb, id) == 0, "cpu_id reads gs:0");
_Static_assert(__builtin_offsetof(struct ccb, kstack_top) == CCB_KSTACK_TOP, "asm_offsets.h");
_Static_assert(__builtin_offsetof(struct ccb, user_rsp) == CCB_USER_RSP, "asm_offsets.h");
_Static_assert(__builtin_offsetof(struct ccb, wake_head) == 2 * CACHE_LINE, "remote line");
_Static_assert(__builtin_offsetof(struct ccb, rq_lock) == 3 * CACHE_LINE, "rq line");
_Static_assert(__builtin_offsetof(struct ccb, pin_lock) == 4 * CACHE_LINE, "pinned rq line");
_Static_assert(__builtin_offsetof(struct ccb, idle_thread) == 5 * CACHE_LINE, "idle thread lines");
