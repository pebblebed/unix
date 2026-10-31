/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Turnstiles. Trusted C until turnstile.lean (PLAN.md). See
 * turnstile.h for the protocol and adaptive.lean for what the callers
 * rely on: turnstile_block enrols, publishes BLOCKED and serves the
 * chain lock in that order (the last two in schedule and sched_finish),
 * and turnstile_wakeone finds an enrolled thread whenever one exists. */
#include <stdbool.h>
#include <stddef.h>
#include "concurrency/turnstile.h"
#include "concurrency/adaptive.h"
#include "threads/thread.h"
#include "threads/thread_prims.h"
#include "scheduler/ccb.h"
#include "scheduler/sched.h"
#include "scheduler/sleepq.h"
#include "arch/x86_64/hal/intr.h"
#include "lib/panic.h"

struct turnstile {
    struct adaptive *sobj;      /* the lock this turnstile is active for, NULL inactive */
    struct thread *head, *tail; /* FIFO of enrolled threads through t->tsnext */
    uint64_t waiters;           /* how many are enrolled */
    struct turnstile *next;     /* next active turnstile on the chain, or next free one */
    struct turnstile *free;     /* donated spare turnstiles, one per extra waiter */
};

/* Thread t's turnstile is turnstiles[thread_index(t)] until it first
 * blocks and donates it; after that, t->ts. Only this table and the
 * allocator in sched.c index by thread id. */
static struct turnstile turnstiles[MAX_THREADS + 1];
static struct { struct turnstile *active; } ts_chain[NSLEEPQ + 1];
uint64_t turnstile_blocks;

static struct turnstile *ts_lookup(struct adaptive *l, uint64_t b)
{
    for (struct turnstile *ts = ts_chain[b].active; ts != NULL; ts = ts->next)
        if (ts->sobj == l)
            return ts;
    return NULL;
}

static struct turnstile *ts_mine(struct thread *self)
{
    struct turnstile *ts = self->ts;
    if (ts == NULL)
        ts = &turnstiles[thread_index(self)];   /* never blocked before: the one born with it */
    return ts;
}

void turnstile_block(struct adaptive *l, uint64_t b)
{
    struct thread *self = ccb[cpu_id()].current;
    struct turnstile *ts = ts_lookup(l, b);
    struct turnstile *mine = ts_mine(self);
    if (ts == NULL) {
        ts = mine;                              /* donate: this turnstile becomes the lock's */
        ts->sobj = l;
        ts->head = ts->tail = THREAD_NONE;
        ts->waiters = 0;
        ts->free = NULL;
        ts->next = ts_chain[b].active;
        ts_chain[b].active = ts;
    } else {
        mine->next = ts->free;
        ts->free = mine;
    }
    self->ts = NULL;
    self->tsnext = THREAD_NONE;
    if (ts->head == THREAD_NONE)
        ts->head = self;
    else
        ts->tail->tsnext = self;
    ts->tail = self;
    ts->waiters++;
    __atomic_fetch_add(&turnstile_blocks, 1, __ATOMIC_RELAXED);
    ccb[cpu_id()].block_lock = b;               /* sched_finish serves SQ_LOCK(b) after BLOCKED */
    bool was = intr_disable();
    schedule(SCHED_BLOCK);
    intr_set(was);
}

uint64_t turnstile_wakeone(struct adaptive *l, uint64_t b)
{
    struct turnstile *ts = ts_lookup(l, b);
    if (ts == NULL)
        return 0;
    struct thread *t = ts->head;
    if (t == THREAD_NONE)
        panic("turnstile: active with no waiter");
    ts->head = t->tsnext;
    if (ts->head == THREAD_NONE)
        ts->tail = THREAD_NONE;
    ts->waiters--;
    uint64_t more = ts->waiters != 0;
    if (!more) {
        /* last waiter: the turnstile leaves the chain and goes with it */
        struct turnstile **pp = &ts_chain[b].active;
        while (*pp != ts)
            pp = &(*pp)->next;
        *pp = ts->next;
        ts->sobj = NULL;
        t->ts = ts;
    } else {
        struct turnstile *f = ts->free;
        ts->free = f->next;
        t->ts = f;
    }
    sched_wake(t);                              /* BLOCKED -> WAKING: wake_finds_blocked */
    return more;
}
