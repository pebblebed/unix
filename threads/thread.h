/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The thread record. threads/INVARIANTS.md; root INVARIANTS.md
 * "Threads are conserved". The state transitions are implemented by
 * thread.c, generated from thread.lean, which proves that no two CPUs
 * run the same thread and that ccb[c].current agrees with the
 * thread's state. A thread is a `struct thread *` everywhere; records
 * come from the thread cache (thread_alloc.c) but for each CPU's idle
 * thread, which lives in its CCB. Generated code reaches fields as
 * t->field; the proofs see an id. */
#pragma once
#include <stdbool.h>
#include <stdint.h>

/* BLOCKED is 0: a zeroed record is a thread that has not been created
 * yet, and RUNNABLE means exactly "on a run queue". */
#define THREAD_BLOCKED  0
#define THREAD_RUNNING  1
#define THREAD_RUNNABLE 2
#define THREAD_WAKING   3

/* THREAD_NONE is no thread: a free lock's owner word, an empty queue's
 * head, the end of a list, a CPU with no current thread. Emitted C
 * spells it through `.sym "THREAD_NONE" 0`, so the proofs see id 0
 * and the C the null pointer. The proofs name threads by id; the C by
 * address, and by tid (never reused) in messages. NTHREADS in
 * thread.lean bounds the threads its test program names, not the
 * kernel's, which is bounded by memory. */
struct thread;
struct turnstile;
struct space;
#define THREAD_NONE ((struct thread *)0)

struct thread {
    /* Line 0: remotely written. */
    /* Guard: the CAS discipline in thread.c. Only thread_claim and
     * thread_wake move a thread out of RUNNABLE or BLOCKED; only the
     * CPU running or draining it writes its state otherwise. */
    _Alignas(128) uint64_t state;
    /* Guard: written only by the CPU that won thread_wake for this
     * thread, until the drainer reads it; scheduler/wakelist.h. */
    struct thread *wake_next;
    /* Guard: the lock of the queue the thread is on, or, off every
     * queue, the CPU that owns it; scheduler/runqueue.h. */
    struct thread *qnext;
    uint64_t prio;
    /* Guard: the chain lock of the turnstile the thread is enrolled
     * on; concurrency/turnstile.h. */
    struct thread *tsnext;
    /* The turnstile this thread owns (NULL: the one born with it).
     * Guard: the thread while running; the chain lock while it is
     * enrolled, when a waker hands it one. */
    struct turnstile *ts;

    /* Line 1: written only by the CPU that owns the thread. */
    _Alignas(128) uint64_t rsp;          /* saved stack pointer when not running */
    void (*entry)(void *);
    void *arg;
    const char *name;
    uint64_t pinned;                     /* runs on one CPU only: enqueued on its pinned
                                            queue, never stolen; set at creation */
    uint64_t tid;                        /* for messages; from one counter, never reused */
    void *stack;                         /* this thread's kernel stack, KSTACK_SIZE from here
                                            (vm/kstack.h); NULL for idle */
    struct thread *reap_next;            /* the zombie list, then the cache (thread_alloc.c) */
    struct space *space;                 /* the attached address space, set once at creation; NULL for
                                            a kernel thread. Loaded by the HAL on every return to ring 3
                                            (threads/INVARIANTS.md, "Attachment is explicit") */
};

_Static_assert(sizeof(struct thread) % 128 == 0, "thread is whole lines");

/* The id, for messages. */
static inline uint64_t thread_tid(const struct thread *t)
{
    return t->tid;
}

/* The thread cache (thread_alloc.c, trusted). thread_alloc hands out
 * a zeroed record (BLOCKED, never created) with a turnstile in ts, a
 * stack in stack and a fresh tid; never blocks (core lock), so it is
 * callable from idle at bring-up, and refills the cache from the slab
 * when the caller is a thread. thread_free recycles a published
 * zombie: reaper only. thread_cache_init runs once on the boot CPU
 * after the slab and the stack pool exist; thread_reaper_start creates
 * the reaper, after smp_start. */
void thread_cache_init(void);
struct thread *thread_alloc(void);

/* Whether the caller may take an adaptive lock: a thread that is not
 * idle, with preemption and interrupts on. What the thread cache and
 * the stack cache ask before refilling inline (vm/kstack.c). */
bool thread_may_block(void);
void thread_free(struct thread *t);
void thread_reaper_start(void);
uint64_t thread_next_tid(void);
extern uint64_t thread_cache_free, thread_reaped;

bool thread_claim(struct thread *t);                     /* RUNNABLE -> RUNNING */
void thread_set_current(struct thread *t);               /* this CPU runs t */
void thread_switched_out(struct thread *t, uint64_t st); /* -> RUNNABLE or BLOCKED */
bool thread_wake(struct thread *t);                      /* BLOCKED -> WAKING; stub-safe */
void thread_drained(struct thread *t);                   /* WAKING -> RUNNABLE */
