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

/* A signal's sender, as a handler with SA_SIGINFO sees it: si_code
 * (SI_USER for kill and for a signal a call sends its own caller,
 * SI_TKILL for tkill and tgkill, SI_KERNEL for the terminal's and
 * the kernel's own) and si_pid, the sending group's pid (0 for
 * SI_KERNEL). si_uid is the real user ID. SI_USER is
 * syscall/syscall.h's. */
#define SI_TKILL  (-6)
#define SI_KERNEL 0x80
struct sigsender {
    int32_t code;
    uint32_t pid, uid;
};

#include "proc/mm.h"

struct thread;
struct space;
struct fdtable;
struct fscontext;
struct trap_frame;
struct tty;

/* The user half beyond the image (proc/exec.c, proc/sys.c): a guard
 * page at the top, the USER_STACK_SIZE reservation below it, another
 * guard, then the mmap area growing down from USER_MMAP_TOP; the heap
 * starts at the page above the image. */
#define USER_STACK_TOP   (USER_TOP - PAGE_SIZE)
#define USER_STACK_SIZE  (8ull << 20)
#define USER_STACK_BASE  (USER_STACK_TOP - USER_STACK_SIZE)
#define USER_MMAP_TOP    (USER_STACK_BASE - PAGE_SIZE)
#define EXEC_STACK_PAGES 35  /* window for the proved initial layout */

/* The one lock over every group's fields but the wait channels
 * (class proc, concurrency/LOCKORDER). */
extern struct adaptive proc_lock;

#define PROC_LIVE   1
#define PROC_ZOMBIE 2

#define NGROUPS_MAX_KERNEL 64
struct credentials {
    uint32_t ruid, euid, suid;
    uint32_t rgid, egid, sgid;
    uint32_t ngroups, groups[NGROUPS_MAX_KERNEL];
};

struct credentials cred_current(void);
uint64_t cred_effective(void); /* low half uid, high half gid */

struct proc {
    struct credentials cred;
    uint64_t effective;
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
    uint64_t exec_pending;          /* an exec's mark: one thread is past its point of no return and
                                       waits for the others to leave (proc_exec_sole_thread) */
    uint64_t vfork_done;            /* this group has exec'd or exited since its vfork */
    /* Job control (proc/INVARIANTS.md, "Groups and sessions"), under
     * proc_lock: the process group and the session the group is in
     * (init's are 0, as on Linux, until it calls setsid), its
     * controlling terminal or NULL, whether it has exec'd (setpgid
     * refuses a child that has), the signal it is stopped by (0:
     * running) and the stop or continue wait4 has not yet reported
     * (W_STOPPED(sig) or W_CONTINUED, 0 none). */
    uint64_t pgid;
    uint64_t sid;
    struct tty *ctty;
    uint64_t did_exec;
    uint64_t stopped;
    uint64_t stop_report;
    struct thread *threads;         /* the group's live threads, through thread->group_next, under proc_lock */
    struct space *space;            /* the group's address space: its mm's (mm, below), which holds
                                       the reference; NULL once the last thread is out */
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
    /* The record's references (proc.c, proc_hold and proc_put; proc/
     * INVARIANTS.md, "A group's record outlives every wake of it"):
     * the table's, from the group's making until the wait4 that reaps
     * it, the exit of a group with no parent or the tree's free of an
     * orphaned zombie drops it, the group's own last thread's from
     * the section that makes it a zombie to the one that marks it
     * released, and a vfork parent's across its wait, which reads
     * this group's vfork_done. Taken under
     * proc_lock, dropped with or without it, atomically; the record
     * is freed at the last. */
    uint64_t refs;
    /* The group's mm, one counted reference (proc/mm.h): the space,
     * the lock its memory calls run under and the user half's
     * bookkeeping beyond the image (proc/sys.c). Shared with the
     * parent by clone with CLONE_VM, a copy by fork, a fresh one by
     * exec; `space`, above, is mm->space while the group has
     * threads. Written by clone before the group has a thread, by
     * exec's one thread and by the last thread out; read by the
     * group's own threads under no lock. */
    struct mm *mm;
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
    /* Who sent each signal of sigpending (code, pid and uid),
     * slot sig - 1, under proc_lock: written when the bit is
     * set from clear, so a standard signal sent again while pending
     * keeps its first sender, as on Linux; read when it is taken. */
    struct sigsender sigfrom[64];                /* NSIG, syscall/syscall.h */
    /* 1 once the last thread out has dropped the group's mm,
     * descriptors and filesystem context; 0 until then, a zombie
     * included. Under proc_lock; set once, by that thread
     * (proc_thread_exit), and wait4 collects only a zombie that has
     * it (proc/INVARIANTS.md, "A wait follows the release"). */
    uint64_t released;
    bool replacing_mm;              /* under proc_lock, exec may swap mm without it */
    uint64_t alarm_deadline;        /* monotonic us, zero if disarmed */
    uint64_t alarm_interval;        /* us, zero for a one-shot */
    char comm[16];                  /* leader name for procfs, under proc_lock */
};

struct sigact {
    uint64_t handler;
    uint64_t flags;
    uint64_t restorer;
    uint64_t mask;
};

/* A clock's time in nanoseconds (proc/sys.c): CLOCK_REALTIME, the
 * epoch's seconds plus the boot CPU's ticks; CLOCK_MONOTONIC and
 * CLOCK_BOOTTIME, the ticks alone; each at tick resolution T and
 * never backwards. The tmpfs's times are CLOCK_REALTIME's
 * (files/tmpfs.c). Any context; no lock. */
uint64_t clock_ns(uint64_t clk);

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

/* Set the calling thread's signal mask for the length of a wait
 * (ppoll, pselect6): its own is back at the return to ring 3
 * (proc/signal.c). */
void signal_wait_mask(uint64_t mask);

/* A fault in ring 3 by the current thread, as signal sig with the
 * faulting address, error code and vector: true when the group
 * handles sig and the thread does not block it, with f rewritten to
 * enter the handler; false when the caller should end the group
 * (proc_fault_exit). Thread context, interrupts on. */
bool proc_fault_signal(uint64_t sig, uint64_t addr, uint64_t error, uint64_t trapno, bool denied, struct trap_frame *f);

/* The current thread has something to act on before it sleeps on: a
 * signal it does not block, or its group leaving. What an
 * interruptible wait asks (wait4, nanosleep). */
bool proc_signal_ready(void);

/* Whether sig sent to p now would do nothing; proc_lock held. */
bool proc_signal_ignored(struct proc *p, uint64_t sig);

/* Send sig to group p, as kill does (dropped if ignored, fatal at
 * once for SIGKILL, pending otherwise, a thread kicked out of its
 * wait; a stop signal stops the group when taken, SIGCONT continues
 * it as it is sent); no lock held. The current thread's group is
 * me_proc(). */
void proc_send(struct proc *p, uint64_t sig);

/* Whether tid names a thread of a live group (tkill's lookup, under
 * proc_lock): sched_getaffinity's pid. */
bool proc_thread_live(uint64_t tid);
struct proc *me_proc(void);
/* The same to every live group of the process group pgid; nothing
 * if none (the terminal's interrupt character, devices/tty/tty.c). */
void proc_send_pgrp(uint64_t pgid, uint64_t sig);

/* The terminal's side of job control (devices/tty/tty.c calls these
 * with no tty lock held; proc_lock inside). proc_tty_check: the
 * caller is about to read (sig SIGTTIN) or write (SIGTTOU) tty, or
 * change it: 0 when it may (tty is not its controlling terminal, or
 * its group is the foreground group); ERR(EIO) when it is in the
 * background and would not see the signal (ignored or blocked);
 * else the signal is sent to its group and ERR(ERESTARTSYS) is
 * returned, so the call restarts once the group is continued.
 * proc_tty_ioctl: TIOCGPGRP, TIOCSPGRP, TIOCGSID, TIOCSCTTY and
 * TIOCNOTTY on tty, over the four-byte word at buf where the request
 * has one; the result, or ERR(ENOTTY) for a request that is not one
 * of these. proc_tty_hangup: the terminal's
 * session ends (its leader exits, or TIOCNOTTY by the leader): the
 * foreground group gets SIGHUP and SIGCONT, and every group of the
 * session loses its controlling terminal. */
void proc_tty_hangup_locked(struct tty *tty);
uint64_t proc_tty_check(struct tty *tty, uint64_t sig);
uint64_t proc_tty_ioctl(struct tty *tty, uint64_t req, uint64_t arg, void *buf);

/* Wake the threads blocked on p's wait channel. The caller is a
 * thread of p, which keeps p's record (proc.c, the head). */
void proc_wake(struct proc *p);

/* Stopping (proc/signal.c's side): the current thread took stop
 * signal sig by default, so its group p stops; a thread of a stopped
 * group parks here at its return to ring 3 until the group is
 * continued or leaving; whether p is stopped now. */
void proc_stop_group(struct proc *p, uint64_t sig);
void proc_park_stopped(struct proc *p);
bool proc_is_stopped(struct proc *p);
/* Whether p's process group is orphaned (proc.c, pgrp_orphaned_locked):
 * a stop signal other than SIGSTOP taken by default is then dropped.
 * Takes proc_lock. */
bool proc_pgrp_orphaned(struct proc *p);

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
bool proc_exec_sole_thread(struct proc *p);     /* an exec's mark: the caller the group's only thread,
                                                   or false, the group already leaving (proc.c) */
bool proc_leaving(struct proc *p);              /* a fatal signal, an exit_group or an exec's mark */
void proc_vfork_release(struct proc *p);        /* the vfork parent may run again */
