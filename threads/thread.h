/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The thread table. threads/INVARIANTS.md; root INVARIANTS.md "Threads
 * are conserved". The state transitions are implemented by thread.c,
 * generated from thread.lean, which proves that no two CPUs run the
 * same thread and that ccb[c].current agrees with threads[t].state.
 * Generated code reaches fields as threads[i].field. */
#pragma once
#include <stdbool.h>
#include <stdint.h>

/* BLOCKED is 0: a zero-initialised table holds threads that have not
 * been created yet, and RUNNABLE means exactly "on a run queue". */
#define THREAD_BLOCKED  0
#define THREAD_RUNNING  1
#define THREAD_RUNNABLE 2
#define THREAD_WAKING   3

/* Thread ids are 1..MAX_THREADS; 0 means "no thread". NTHREADS in
 * thread.lean. */
#define MAX_THREADS 64
#define THREAD_STACK_SIZE 16384

struct thread {
    /* Line 0: remotely written. */
    /* Guard: the CAS discipline in thread.c. Only thread_claim and
     * thread_wake move a thread out of RUNNABLE or BLOCKED; only the
     * CPU running or draining it writes its state otherwise. */
    _Alignas(128) uint64_t state;
    /* Guard: written only by the CPU that won thread_wake for this
     * thread, until the drainer reads it; scheduler/wakelist.h. */
    uint64_t wake_next;
    /* Guard: the lock of the queue the thread is on, or, off every
     * queue, the CPU that owns it; scheduler/runqueue.h. */
    uint64_t qnext;
    uint64_t prio;

    /* Line 1: written only by the CPU that owns the thread. */
    _Alignas(128) uint64_t rsp;          /* saved stack pointer when not running */
    void (*entry)(void *);
    void *arg;
    const char *name;
    uint64_t pinned;                     /* runs on one CPU only: enqueued on its pinned
                                            queue, never stolen; set at creation */
};

extern struct thread threads[MAX_THREADS + 1];
_Static_assert(sizeof(struct thread) % 128 == 0, "thread is whole lines");

bool thread_claim(uint64_t t);                     /* RUNNABLE -> RUNNING */
void thread_set_current(uint64_t t);               /* this CPU runs t */
void thread_switched_out(uint64_t t, uint64_t st); /* -> RUNNABLE or BLOCKED */
bool thread_wake(uint64_t t);                      /* BLOCKED -> WAKING; stub-safe */
void thread_drained(uint64_t t);                   /* WAKING -> RUNNABLE */
