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
#include "arch/x86_64/hal/page.h"
#include "arch/x86_64/boot/layout.h"
#include "concurrency/adaptive.h"

struct thread;
struct space;
struct fdtable;
struct fscontext;
struct trap_frame;

/* The user half beyond the image (proc/exec.c, proc/sys.c): a guard
 * page at the top, the stack of EXEC_STACK_PAGES below it, another
 * guard, then the mmap area growing down from USER_MMAP_TOP; the heap
 * starts at the page above the image. */
#define USER_STACK_TOP   (USER_TOP - PAGE_SIZE)
#define EXEC_STACK_PAGES 16
#define USER_MMAP_TOP    (USER_STACK_TOP - EXEC_STACK_PAGES * PAGE_SIZE - PAGE_SIZE)

/* The one lock over every group's fields but the wait channels
 * (class proc, concurrency/LOCKORDER). */
extern struct adaptive proc_lock;

#define PROC_LIVE   1
#define PROC_ZOMBIE 2

struct proc {
    uint64_t pid;                   /* the group's identity, from one counter; init is 1 */
    uint64_t state;                 /* PROC_LIVE until the last thread exits, then PROC_ZOMBIE until waited for */
    uint64_t exit_status;           /* wait4's status word, once a zombie */
    uint64_t nthreads;              /* live threads of the group */
    uint64_t pending;               /* the fatal signal the group is dying with: every thread leaves at its
                                       next return to ring 3; 0 none */
    uint64_t sigpending;            /* signals sent to the group and not yet taken, bit sig - 1; a thread
                                       that does not block one takes it at its return to ring 3
                                       (proc/signal.c). Under proc_lock; read atomically */
    uint64_t group_exit;            /* exit_group was called: the group's status is group_exit_code */
    uint64_t group_exit_code;
    uint64_t exec_pending;          /* an exec is waiting for the other threads to leave */
    uint64_t vfork_done;            /* this group has exec'd or exited since its vfork */
    struct thread *threads;         /* the group's live threads, through thread->group_next, under proc_lock */
    struct space *space;            /* the group's address space: one reference */
    struct proc *parent;            /* NULL for init, and for a group whose parent is gone */
    struct proc *children;          /* through sibling, under proc_lock */
    struct proc *sibling;
    struct proc *next_all;          /* every live and zombie group, for kill, under proc_lock */
    /* The wait channel (proc.c, chan_block and chan_wake): the sleep
     * queue keyed by the group, with wake_seq as its word, counted up
     * under the sleepq lock by every wake and compared by a waiter
     * with the value it read under proc_lock when it tested, so a
     * wake between the test and the block is not lost. */
    uint64_t wake_seq;
    /* The user half's bookkeeping beyond the image (proc/sys.c), under
     * mm_lock (class mm, concurrency/LOCKORDER; the space's lock is
     * taken under it): the heap [brk_start, brk) and the mmap area
     * growing down from USER_MMAP_TOP, mmap_next its lowest page so
     * far, mmap_pages the pages ever given (never reused), and the
     * reservations, the page ranges mmap gave with PROT_NONE and no
     * frames, which mprotect turns into mappings and munmap trims:
     * at most USER_RESERVE_MAX of them, disjoint, each non-empty.
     * One kmalloc, copied by fork, emptied by exec. */
    struct adaptive mm_lock;
    uint64_t brk_start;
    uint64_t brk;
    uint64_t mmap_next;
    uint64_t mmap_pages;
    struct reserve *reserve;
    uint64_t nreserve;
    /* The signal dispositions, one per signal, under proc_lock:
     * handler SIG_DFL or SIG_IGN or a user address (stored, not yet
     * called: PLAN.md, item 12), its flags, restorer and mask as
     * rt_sigaction gave them. One kmalloc, copied by fork, shared by
     * a thread, reset to the defaults by exec (SIG_IGN kept). */
    struct sigact *sig;
    /* The descriptor table and the filesystem context (files/fd.h):
     * shared by clone with CLONE_FILES and CLONE_FS (every thread of
     * the group shares both), copied otherwise, dropped by the last
     * thread out; set at creation and never changed. */
    struct fdtable *files;
    struct fscontext *fs;
};

/* A reservation: the pages [start, end), end exclusive. */
struct reserve {
    uint64_t start;
    uint64_t end;
};
#define USER_RESERVE_MAX 128                  /* reservations a group may hold at once */

struct sigact {
    uint64_t handler;
    uint64_t flags;
    uint64_t restorer;
    uint64_t mask;
};

/* Is addr a page of p's that exists without access (proc/sys.c): a
 * reservation, or a page kept by mprotect's PROT_NONE (the fault's
 * error code says not present for both)? Such a fault is SEGV_ACCERR,
 * as on Linux; on a hole SEGV_MAPERR. Takes mm_lock; thread context. */
bool proc_mm_noaccess(struct proc *p, uint64_t addr);

/* The first process: a group with pid 1 whose one thread execs the
 * image `name` from the embedded table (proc/exec.c) with argv
 * {name}. Thread context or idle (the thread is made with
 * thread_create). */
void proc_start_init(const char *name);

/* Called by the HAL, masked, on every return to ring 3 with the frame
 * it will return through (proc/signal.c): if the current thread's
 * group is dying, exiting or exec'ing by another thread, the thread
 * leaves now and this does not return; otherwise each signal pending
 * for the group that the thread does not block is taken in turn:
 * dropped, made fatal, or delivered by rewriting f to enter its
 * handler. Unmasks while it works and returns masked; the thread may
 * have changed CPU. */
void proc_return_to_user(struct trap_frame *f);

/* A fault in ring 3 by the current thread, as signal sig with the
 * faulting address, error code and vector: true when the group
 * handles sig and the thread does not block it, with f rewritten to
 * enter the handler; false when the caller should end the group
 * (proc_fault_exit). Thread context, interrupts on. */
bool proc_fault_signal(uint64_t sig, uint64_t addr, uint64_t error, uint64_t trapno, struct trap_frame *f);

/* The current thread has something to act on before it sleeps on: a
 * signal it does not block, or its group leaving. What an
 * interruptible wait asks (wait4, nanosleep). */
bool proc_signal_ready(void);

/* Whether sig sent to p now would do nothing; proc_lock held. */
bool proc_signal_ignored(struct proc *p, uint64_t sig);

/* Send sig to group p, as kill does (dropped if ignored, fatal at
 * once for SIGKILL, pending otherwise, a thread kicked out of its
 * wait); no lock held. The current thread's group is me_proc(). */
void proc_send(struct proc *p, uint64_t sig);
struct proc *me_proc(void);
/* The same to the live group with the pid given; nothing if none
 * (the terminal's interrupt character, devices/tty/tty.c). */
void proc_send_pid(uint64_t pid, uint64_t sig);

/* Wake the threads blocked on p's wait channel. */
void proc_wake(struct proc *p);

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
