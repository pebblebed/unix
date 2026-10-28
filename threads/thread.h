/* The thread state word and the per-CPU current thread.
 * threads/INVARIANTS.md; root INVARIANTS.md "Threads are conserved".
 * The transitions are implemented by thread.c, generated from
 * thread.lean, which proves that no two CPUs run the same thread and
 * that cpu_current agrees with thread_state. */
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
#define MAX_CPUS    8

/* Guard: the CAS discipline in thread.c. Only thread_claim and
 * thread_wake move a thread out of RUNNABLE or BLOCKED; only the CPU
 * running or draining a thread writes its state otherwise. */
extern uint64_t thread_state[MAX_THREADS + 1];

/* Guard: owned by the CPU whose slot it is; read by others. */
extern uint64_t cpu_current[MAX_CPUS];

/* The wake-list link. Guard: written only by the CPU that won
 * thread_wake for this thread, until the drainer reads it; see
 * scheduler/wakelist.h. On the thread's remotely written line. */
extern uint64_t thread_wake_next[MAX_THREADS + 1];

/* The run-queue link. Guard: the lock of the queue the thread is on,
 * or, off every queue, the CPU that owns the thread; see
 * scheduler/runqueue.h. */
extern uint64_t thread_qnext[MAX_THREADS + 1];

bool thread_claim(uint64_t t);                    /* RUNNABLE -> RUNNING */
void thread_set_current(uint64_t t);              /* this CPU runs t */
void thread_switched_out(uint64_t t, uint64_t st); /* -> RUNNABLE or BLOCKED */
bool thread_wake(uint64_t t);                     /* BLOCKED -> WAKING; stub-safe */
void thread_drained(uint64_t t);                  /* WAKING -> RUNNABLE */
