/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Processes: thread groups, the parentage tree, exit and wait, the
 * fatal signals, and the first process (proc/INVARIANTS.md). A group
 * is a `struct proc`; a thread names its group in thread->proc, NULL
 * for a kernel thread and for the boot exercise's bare user threads.
 * Trusted C: the tree, the counts and the states are under one
 * adaptive lock, proc_lock (class proc, concurrency/LOCKORDER); a
 * group's wait channel is a sleep-queue core lock hashed from the
 * group, with the permit protocol of PLAN.md's "Blocking across
 * CPUs". The syscall primitives the proved dispatcher calls
 * (syscall/dispatch_prims.h) are here and in proc/exec.c. */
#pragma once
#include <stdbool.h>
#include <stdint.h>

struct thread;
struct space;
struct trap_frame;

#define PROC_LIVE   1
#define PROC_ZOMBIE 2

struct proc {
    uint64_t pid;                   /* the group's identity, from one counter; init is 1 */
    uint64_t state;                 /* PROC_LIVE until the last thread exits, then PROC_ZOMBIE until waited for */
    uint64_t exit_status;           /* wait4's status word, once a zombie */
    uint64_t nthreads;              /* live threads of the group */
    uint64_t pending;               /* a fatal signal every thread takes at its next return to ring 3; 0 none */
    uint64_t group_exit;            /* exit_group was called: the group's status is group_exit_code */
    uint64_t group_exit_code;
    uint64_t exec_pending;          /* an exec is waiting for the other threads to leave */
    uint64_t vfork_done;            /* this group has exec'd or exited since its vfork */
    struct space *space;            /* the group's address space: one reference */
    struct proc *parent;            /* NULL for init, and for a group whose parent is gone */
    struct proc *children;          /* through sibling, under proc_lock */
    struct proc *sibling;
    struct proc *next_all;          /* every live and zombie group, for kill, under proc_lock */
    /* The wait channel, under its sleep-queue lock (proc_chan). */
    struct thread *waiters;         /* threads blocked on this group's channel, through thread->chan_next */
    uint64_t wake_pending;          /* a wake arrived while nobody waited: the permit */
};

/* The first process: a group with pid 1 whose one thread execs the
 * image `name` from the embedded table (proc/exec.c) with argv
 * {name}. Thread context or idle (the thread is made with
 * thread_create). */
void proc_start_init(const char *name);

/* Called by the HAL, masked, on every return to ring 3: if the
 * current thread's group has a fatal signal pending, a group exit or
 * an exec in progress by another thread, the thread leaves now
 * (unmasking first: the exit takes locks), and this does not return. */
void proc_return_to_user(void);

/* The current thread leaves its group with the status an exit gave,
 * or the group's status if the group is exiting. The last thread out
 * makes the group a zombie, reparents its children, drops its space
 * and wakes its parent's channel. Does not return. */
void proc_thread_exit(uint64_t code) __attribute__((noreturn));

/* A fault in ring 3 by a thread of a group: the group dies with the
 * signal (SIGSEGV for a page fault). Does not return. */
void proc_fault_exit(uint64_t sig) __attribute__((noreturn));

/* The exec path's handles on the group (proc/exec.c). */
struct proc *proc_current(void);
void proc_exec_sole_thread(struct proc *p);     /* make the caller the group's only thread */
void proc_vfork_release(struct proc *p);        /* the vfork parent may run again */
