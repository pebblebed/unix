/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Turnstiles. Trusted C until turnstile.lean (PLAN.md). See
 * turnstile.h for the protocol and adaptive.lean for what the callers
 * rely on: turnstile_block enrols, publishes BLOCKED and serves the
 * chain lock in that order (the last two in schedule and sched_finish),
 * and turnstile_wakeone finds an enrolled thread whenever one exists. */
#include <stdbool.h>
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
    uint64_t sobj;           /* the lock this turnstile is active for, 0 inactive */
    uint64_t head, tail;     /* FIFO of enrolled threads through threads[t].tsnext */
    uint64_t waiters;        /* how many are enrolled */
    uint64_t next;           /* next active turnstile on the chain, or next free one */
    uint64_t free;           /* donated spare turnstiles, one per extra waiter */
};

/* Turnstile t starts as thread t's; turnstile ids are thread ids, so
 * THREAD_NONE is no turnstile. */
static struct turnstile turnstiles[MAX_THREADS + 1];
static struct { uint64_t active; } ts_chain[NSLEEPQ + 1];
uint64_t turnstile_blocks;

static uint64_t ts_lookup(uint64_t key, uint64_t b)
{
    for (uint64_t ts = ts_chain[b].active; ts != THREAD_NONE; ts = turnstiles[ts].next)
        if (turnstiles[ts].sobj == key)
            return ts;
    return THREAD_NONE;
}

static uint64_t ts_mine(uint64_t self)
{
    uint64_t ts = threads[self].ts;
    if (ts == THREAD_NONE)
        ts = self;                              /* never blocked before: the one born with it */
    return ts;
}

void turnstile_block(struct adaptive *l, uint64_t b)
{
    uint64_t self = ccb[cpu_id()].current;
    uint64_t key = (uint64_t)l;
    uint64_t ts = ts_lookup(key, b);
    uint64_t mine = ts_mine(self);
    if (ts == THREAD_NONE) {
        ts = mine;                              /* donate: this turnstile becomes the lock's */
        turnstiles[ts].sobj = key;
        turnstiles[ts].head = turnstiles[ts].tail = THREAD_NONE;
        turnstiles[ts].waiters = 0;
        turnstiles[ts].free = THREAD_NONE;
        turnstiles[ts].next = ts_chain[b].active;
        ts_chain[b].active = ts;
    } else {
        turnstiles[mine].next = turnstiles[ts].free;
        turnstiles[ts].free = mine;
    }
    threads[self].ts = THREAD_NONE;
    threads[self].tsnext = THREAD_NONE;
    if (turnstiles[ts].head == THREAD_NONE)
        turnstiles[ts].head = self;
    else
        threads[turnstiles[ts].tail].tsnext = self;
    turnstiles[ts].tail = self;
    turnstiles[ts].waiters++;
    __atomic_fetch_add(&turnstile_blocks, 1, __ATOMIC_RELAXED);
    ccb[cpu_id()].block_lock = b;               /* sched_finish serves SQ_LOCK(b) after BLOCKED */
    bool was = intr_disable();
    schedule(SCHED_BLOCK);
    intr_set(was);
}

uint64_t turnstile_wakeone(struct adaptive *l, uint64_t b)
{
    uint64_t key = (uint64_t)l;
    uint64_t ts = ts_lookup(key, b);
    if (ts == THREAD_NONE)
        return 0;
    uint64_t t = turnstiles[ts].head;
    if (t == THREAD_NONE)
        panic("turnstile: active with no waiter");
    turnstiles[ts].head = threads[t].tsnext;
    if (turnstiles[ts].head == THREAD_NONE)
        turnstiles[ts].tail = THREAD_NONE;
    turnstiles[ts].waiters--;
    uint64_t more = turnstiles[ts].waiters != 0;
    if (!more) {
        /* last waiter: the turnstile leaves the chain and goes with it */
        uint64_t *pp = &ts_chain[b].active;
        while (*pp != ts)
            pp = &turnstiles[*pp].next;
        *pp = turnstiles[ts].next;
        turnstiles[ts].sobj = 0;
        threads[t].ts = ts;
    } else {
        uint64_t f = turnstiles[ts].free;
        turnstiles[ts].free = turnstiles[f].next;
        threads[t].ts = f;
    }
    sched_wake(t);                              /* BLOCKED -> WAKING: wake_finds_blocked */
    return more;
}
