/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The trusted half of the thread cache: its storage, making and
 * resetting a unit, the boot fill and the reaper's loop.
 * threads/INVARIANTS.md ("Thread cache", "Exit is terminal"). The
 * cache's list, thread_alloc and thread_free are thread_alloc.c,
 * generated from thread_alloc.lean; the exit path and the reaper's
 * pass are thread_life.c, generated from thread_life.lean.
 *
 * A unit includes a thread, its signal senders, its original
 * turnstile and a kernel stack. Units come from the slab and
 * the stack cache
 * (vm/kstack.c), which is thread context only (the slab takes an
 * adaptive lock), and sit
 * in a cache under a core lock, so thread_create itself never blocks:
 * the idle thread creates threads at bring-up (its CPU's timer thread,
 * the boot CPU's test threads) and may take core locks only. The
 * cache is filled at boot and refilled inline by any creator that is a
 * thread; a creator that is not finds the cache empty only if
 * THREAD_CACHE_BOOT was too small, and is answered THREAD_NONE, as
 * every creator is when thread_cap threads are alive (thread.h);
 * the kernel's own creators panic on it (scheduler/sched.c,
 * thread_new) and clone answers EAGAIN (proc/proc.c).
 *
 * Exit (thread_life.c, thread_exit). A thread exits by pushing itself
 * on the zombie list (one exchange of the head and the store of its
 * link, interrupts masked so the push and the final switch are one
 * step to everyone else) and
 * blocking for good. Its state becomes BLOCKED only when the thread
 * switched to publishes it, after the switch has completed
 * (scheduler/INVARIANTS.md, "Switches publish late"), so a zombie
 * whose state reads BLOCKED is on no CPU and its stack is dead. The
 * reaper, a kernel thread, calls thread_reap every REAP_TICKS and
 * again after a yield while a zombie it holds is not yet published;
 * thread_reap (thread_life.c) takes the list, and hands each zombie
 * whose state reads BLOCKED to thread_free (thread_alloc.c), which
 * resets the unit here (the record zeroed: BLOCKED, never created, as
 * the proofs' initial state has it) and puts it back on the cache
 * with its turnstile and stack. A thread id (tid) is never reused. */
#include <stddef.h>
#include "threads/thread.h"
#include "threads/thread_prims.h"
#include "threads/thread_life_prims.h"
#include "threads/thread_alloc_prims.h"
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

struct corelock thread_cache_lock = CORELOCK_INIT;   /* class tcache, concurrency/LOCKORDER */
struct thread *thread_cache_head;                    /* free units, through reap_next */
struct thread *thread_zombies;                       /* exited, not yet taken; exchange push, exchange take */
struct thread *thread_reaping;                       /* taken, not yet recycled; under thread_reap_busy */
uint64_t thread_reap_busy;                           /* 1 while a thread is in thread_reap */
static uint64_t next_tid;
uint64_t thread_cache_free, thread_reaped;
uint64_t thread_live;                                /* live threads; under thread_cache_lock (thread.h) */
uint64_t thread_cap;                                 /* the cap; thread_cap_init's one store (thread.h) */

_Static_assert(THREAD_UNIT_FRAMES == KSTACK_PAGES + 2, "a unit's frames: its stack, a start frame, an fpu frame");
_Static_assert(THREADS_KERNEL >= THREAD_CACHE_BOOT, "the least cap holds the boot's units");
_Static_assert(THREADS_KERNEL <= THREADS_MAX, "the margin is within the maximum");
_Static_assert(sizeof(struct thread) <= 1024 && sizeof(struct thread) > 512,
               "struct thread sits in the 1024-byte slab class (user/t_tmpstress.c)");
_Static_assert(64 * sizeof(struct thread_sender) == 512,
               "signal senders sit in the 512-byte slab class");
_Static_assert(sizeof(struct turnstile) <= 128 && sizeof(struct turnstile) > 64,
               "struct turnstile sits in the 128-byte slab class (user/t_tmpstress.c)");

/* The cap, fixed (thread.h has the rule). Trusted: arch/x86_64/
 * INVARIANTS.md, "threads/thread_alloc_unit.c". What the proofs take
 * from it: the word is stored here once, before the first
 * thread_alloc and before another CPU runs, and never again; it is
 * at least THREADS_KERNEL and at most THREADS_MAX. */
uint64_t thread_cap_init(uint64_t frames, uint64_t limit)
{
    if (thread_cap != 0)
        panic("thread_cap_init: called twice");
    uint64_t cap = THREADS_KERNEL + frames / (THREADS_MEM_SHARE * THREAD_UNIT_FRAMES);
    if (cap > THREADS_MAX)
        cap = THREADS_MAX;
    if (limit != 0 && limit < cap)
        cap = limit < THREADS_KERNEL ? THREADS_KERNEL : limit;
    thread_cap = cap;
    return cap;
}
uint64_t turnstile_blocks;                           /* concurrency/turnstile.h */

uint64_t thread_next_tid(void)
{
    return __atomic_fetch_add(&next_tid, 1, __ATOMIC_ACQ_REL) + 1;
}

/* A fresh unit, or NULL when memory is short. Thread context. The
 * exec buffer and the floating-point save area are a frame each
 * (FRAME_OWNER_EXEC, FRAME_OWNER_FPU). */
struct thread *thread_unit_new(void)
{
    struct thread *t = kmalloc(sizeof *t);
    struct thread_sender *senders = kmalloc(64 * sizeof *senders);
    struct turnstile *ts = kmalloc(sizeof *ts);
    void *stack = kstack_alloc();
    struct frame *ef = frame_alloc(FRAME_OWNER_EXEC);
    struct frame *ff = frame_alloc(FRAME_OWNER_FPU);
    if (t == NULL || senders == NULL || ts == NULL || stack == NULL || ef == FRAME_NONE || ff == FRAME_NONE) {
        kfree(senders);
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
    t->sigfrom = senders;
    t->ts = ts;
    t->stack = stack;
    t->exec = frame_virt(ef);
    t->exec->pio_on = 0;                             /* a frame is not zeroed: no pread64 or pwrite64 runs */
    t->exec->pio_off = 0;
    t->fpu = frame_virt(ff);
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
        struct thread *t = thread_unit_new();
        if (t == NULL)
            panic("thread cache: out of memory at boot");
        thread_cache_push(t);
    }
}

/* Make a published zombie's unit a fresh one: zero the record, keep
 * its turnstile, its stack and its count of enrolments. Called by thread_free alone, which
 * thread_reap calls with the zombie off both lists, BLOCKED and owned
 * by no CPU (thread_life_thm.lean, recycle_published,
 * recycle_unlisted). */
void thread_unit_reset(struct thread *t)
{
    struct thread_sender *senders = t->sigfrom;
    struct turnstile *ts = t->ts;
    void *stack = t->stack;
    struct exec_buf *exec = t->exec;
    void *fpu = t->fpu;
    /* The count of the record's settings-out to sleep and to wake is
     * KEPT across its lives, as concurrency/lendlock2.lean's
     * `recycle` keeps it: a walker that read the count and the lock
     * of a sleeper, let its chain lock go and took the next, takes
     * the two words read again and equal to mean the same wait. A
     * count zeroed here could come back to the value read in a new
     * thread's wait on the same lock, and the walker would move a
     * thread it never looked at (the fault of PLAN.md, G8s, found in
     * the model's simulator: its variant `zero` fails). */
    uint64_t ep = t->ep;
    if (ts == NULL || ts->sobj != NULL || ts->waiters != 0)
        panic("thread %lu exited with its turnstile in use", t->tid);
    /* The zeroing below is the lending record's initial state only
     * if nothing lends to the thread and it is enrolled nowhere: a
     * lock that still named it would later give a level back into
     * counts that had forgotten it (concurrency/lend.h). The lending
     * lock's theorems say no lock does once its holder has released
     * (concurrency/INVARIANTS.md, "Priority is lent"), of the model's
     * threads; this is the same of the kernel's, checked. */
    if (t->on != NULL)
        panic("thread %lu exited enrolled on a lock", t->tid);
    for (unsigned p = 0; p < LEND_LEVELS; p++)
        if (t->lent[p] != t->back[p])
            panic("thread %lu exited lent level %u", t->tid, p);
    memset(t, 0, sizeof *t);
    memset(ts, 0, sizeof *ts);
    t->sigfrom = senders;
    t->ts = ts;
    t->stack = stack;
    t->exec = exec;
    t->fpu = fpu;
    t->ep = ep;
}

/* The reaper: a pass every REAP_TICKS, and again after a yield while
 * the pass left a zombie whose final switch-out is not yet published. */
static void reaper_main(void *unused)
{
    (void)unused;
    for (;;) {
        sleep_ticks(REAP_TICKS);
        while (thread_reap())
            sched_yield();
    }
}

void thread_reaper_start(void)
{
    thread_create("reaper", reaper_main, NULL, REAPER_PRIO);
}
