/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The thread cache, thread exit and the reaper. Trusted;
 * threads/INVARIANTS.md ("Thread cache", "Exit is terminal").
 *
 * A unit is a `struct thread` with the turnstile it was born with and
 * a kernel stack. Units come from the slab and the stack cache
 * (vm/kstack.c), which is thread context only (the slab takes an
 * adaptive lock), and sit
 * in a cache under a core lock, so thread_create itself never blocks:
 * the idle thread creates threads at bring-up (its CPU's timer thread,
 * the boot CPU's test threads) and may take core locks only. The
 * cache is filled at boot and refilled inline by any creator that is a
 * thread; a creator that is not finds the cache empty only if
 * THREAD_CACHE_BOOT was too small, and panics.
 *
 * Exit. A thread exits by pushing itself on the zombie list (one CAS
 * on the head, interrupts masked so the push and the final switch are
 * one step to everyone else) and blocking for good. Its state becomes
 * BLOCKED only when the thread switched to publishes it, after the
 * switch has completed (scheduler/INVARIANTS.md, "Switches publish
 * late"), so a zombie whose state reads BLOCKED is on no CPU and its
 * stack is dead. The reaper, a kernel thread, takes the list every
 * REAP_TICKS, waits for each zombie to be published and recycles its
 * unit: the record is zeroed (BLOCKED, never created, as the proofs'
 * initial state has it) and goes back on the cache with its turnstile
 * and stack. A thread id (tid) is never reused. */
#include <stddef.h>
#include "threads/thread.h"
#include "threads/thread_prims.h"
#include "scheduler/ccb.h"
#include "scheduler/sched.h"
#include "concurrency/corelock.h"
#include "concurrency/turnstile.h"
#include "memory_management/slab_alloc/slab.h"
#include "memory_management/page_alloc/frame.h"
#include "vm/kstack.h"
#include "time/callout.h"
#include "arch/x86_64/hal/intr.h"
#include "lib/string.h"
#include "lib/panic.h"

#define THREAD_CACHE_BOOT 32         /* units made at boot, before any creator exists */
#define REAP_TICKS 20                /* the reaper's period */
#define REAPER_PRIO 1

static struct corelock cache_lock = CORELOCK_INIT;   /* class tcache, concurrency/LOCKORDER */
static struct thread *cache_head;                    /* free units, through reap_next */
static struct thread *zombies;                       /* exited, not yet recycled; CAS push, exchange take */
static uint64_t next_tid;
uint64_t thread_cache_free, thread_reaped;
uint64_t turnstile_blocks;                           /* concurrency/turnstile.h */

uint64_t thread_next_tid(void)
{
    return __atomic_fetch_add(&next_tid, 1, __ATOMIC_ACQ_REL) + 1;
}

/* A fresh unit, or NULL when memory is short. Thread context. The
 * exec buffer and the floating-point save area are a frame each
 * (FRAME_OWNER_EXEC, FRAME_OWNER_FPU). */
static struct thread *unit_new(void)
{
    struct thread *t = kmalloc(sizeof *t);
    struct turnstile *ts = kmalloc(sizeof *ts);
    void *stack = kstack_alloc();
    struct frame *ef = frame_alloc(FRAME_OWNER_EXEC);
    struct frame *ff = frame_alloc(FRAME_OWNER_FPU);
    if (t == NULL || ts == NULL || stack == NULL || ef == FRAME_NONE || ff == FRAME_NONE) {
        kfree(t);
        kfree(ts);
        if (stack != NULL)
            kstack_free(stack);
        if (ef != FRAME_NONE)
            frame_free(ef);
        if (ff != FRAME_NONE)
            frame_free(ff);
        return NULL;
    }
    memset(t, 0, sizeof *t);
    memset(ts, 0, sizeof *ts);
    t->ts = ts;
    t->stack = stack;
    t->exec = frame_virt(ef);
    t->fpu = frame_virt(ff);
    return t;
}

static void cache_push(struct thread *t)
{
    corelock_acquire(&cache_lock);
    t->reap_next = cache_head;
    cache_head = t;
    thread_cache_free++;
    corelock_release(&cache_lock);
}

static struct thread *cache_pop(void)
{
    corelock_acquire(&cache_lock);
    struct thread *t = cache_head;
    if (t != NULL) {
        cache_head = t->reap_next;
        t->reap_next = THREAD_NONE;
        thread_cache_free--;
    }
    corelock_release(&cache_lock);
    return t;
}

/* Thread context: a thread that is not idle, preemption on,
 * interrupts on, so an adaptive lock may be taken. */
bool thread_may_block(void)
{
    bool was = intr_disable();
    struct ccb *c = this_ccb();
    bool ok = was && c->current != THREAD_NONE && c->current != c->idle && c->preempt_count == 0;
    intr_set(was);
    return ok;
}

void thread_cache_init(void)
{
    for (unsigned i = 0; i < THREAD_CACHE_BOOT; i++) {
        struct thread *t = unit_new();
        if (t == NULL)
            panic("thread cache: out of memory at boot");
        cache_push(t);
    }
}

struct thread *thread_alloc(void)
{
    struct thread *t = cache_pop();
    if (t == NULL && thread_may_block())
        t = unit_new();
    if (t == NULL)
        panic("thread cache empty");
    t->tid = thread_next_tid();
    return t;
}

/* Recycle a published zombie: zero the record, keep its turnstile and
 * stack, cache it. Reaper only. */
void thread_free(struct thread *t)
{
    struct turnstile *ts = t->ts;
    void *stack = t->stack;
    struct exec_buf *exec = t->exec;
    void *fpu = t->fpu;
    if (ts == NULL || ts->sobj != NULL || ts->waiters != 0)
        panic("thread %lu exited with its turnstile in use", t->tid);
    memset(t, 0, sizeof *t);
    memset(ts, 0, sizeof *ts);
    t->ts = ts;
    t->stack = stack;
    t->exec = exec;
    t->fpu = fpu;
    cache_push(t);
}

void thread_exit(void)
{
    intr_disable();
    struct thread *t = this_ccb()->current;
    struct thread *old = __atomic_load_n(&zombies, __ATOMIC_ACQUIRE);
    do {
        t->reap_next = old;
    } while (!__atomic_compare_exchange_n(&zombies, &old, t, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE));
    schedule(SCHED_BLOCK);                   /* the final switch-out; never woken */
    panic("exited thread %lu ran again", t->tid);
}

static void reaper_main(void *unused)
{
    (void)unused;
    for (;;) {
        sleep_ticks(REAP_TICKS);
        struct thread *z = __atomic_exchange_n(&zombies, THREAD_NONE, __ATOMIC_ACQ_REL);
        while (z != THREAD_NONE) {
            struct thread *n = z->reap_next;
            /* Its final switch-out is being published on some CPU. */
            while (__atomic_load_n(&z->state, __ATOMIC_ACQUIRE) != THREAD_BLOCKED)
                sched_yield();
            thread_free(z);
            thread_reaped++;
            z = n;
        }
    }
}

void thread_reaper_start(void)
{
    thread_create("reaper", reaper_main, NULL, REAPER_PRIO);
}
