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
#include "scheduler/sleepq.h"
#include "time/callout.h"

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
struct adaptive;
struct space;
struct proc;
struct exec_buf;
#define THREAD_NONE ((struct thread *)0)

/* Priority levels, as the lending counts see them: scheduler/ccb.h's
 * NPRIO, which this header cannot include (concurrency/lend.h checks
 * that the two agree). */
#define LEND_LEVELS 4

struct thread {
    /* Lines 0 and 1: remotely written. */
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
    /* The thread before it on its level, THREAD_NONE at the head, so
     * that a requeue unlinks it without a walk. Guard: as qnext. */
    struct thread *qprev;
    /* The run queue the thread is on, plus one; 0 on no list. Guard:
     * written under that queue's lock (scheduler/runqueue3.c: the
     * pop, the enqueue and the requeue). Read
     * under it, and once with no lock by sched_requeue_lent, to learn
     * which lock to take: any value is a right answer to that read. */
    uint64_t qof;
    /* Its level on that queue, while qof is not 0. Guard: as qnext. */
    uint64_t qlv;
    /* The loans taken back from it in this stay on a run queue: the
     * requeues that moved it to a worse level since it was last
     * enqueued, each of which put it at the tail of that level
     * (scheduler/runqueue3.c, sched_requeue_lent; LEND_BACK_MAX,
     * scheduler/runqueue.h). Guard: added to under the lock of the
     * queue qof names, by the requeue alone; cleared by
     * sched_enqueue_home (scheduler/sched.c) while the thread is on
     * no queue, when no requeue writes it. */
    uint64_t qback;
    /* Base priority: assigned at creation and never changed. */
    uint64_t prio;
    /* Effective priority: the base, or a higher one lent by a thread
     * blocked on an adaptive lock this thread holds
     * (concurrency/INVARIANTS.md, "Priority is lent"). A lower number
     * is a higher priority. Read by nothing since G8p (PLAN.md): the
     * run queue's enqueue reads prio and the lending counts below
     * under the queue's lock (scheduler/runqueue3.c). Equal to
     * prio; nothing writes it after creation. Guard: written at creation by the
     * creator; who writes it after, from the lending counts below, is
     * settled with the requeue (PLAN.md, "Lending", (d)). */
    uint64_t epri;
    /* Guard: the chain lock of the turnstile the thread is enrolled
     * on; concurrency/turnstile.h. */
    struct thread *tsnext;
    /* The adaptive lock's words (concurrency/gatelock2.c). tsprev:
     * the queue by level is doubly linked, so that a sleeper can be
     * moved. on: the lock the thread is enrolled on, ADAPTIVE_NONE
     * none. tpri: its level on that turnstile. Guard of the three:
     * as tsnext. ep: how many times it has set out to sleep or to
     * wake, a locked add by the thread itself. tchain: the chain it
     * last set out under, stored by the thread and read by a walker
     * under that chain's lock or none (concurrency/lendlock2.lean,
     * P2, P3, which gatelock2.lean keeps). All five are 0 at birth, the proofs' initial state;
     * at recycling four are zeroed and ep is KEPT
     * (threads/thread_alloc_unit.c, thread_unit_reset), as the
     * model's `recycle` keeps it: a walker compares two readings of
     * it, and a count that began again could repeat. */
    struct thread *tsprev;
    struct adaptive *on;
    uint64_t tpri;
    uint64_t ep;
    uint64_t tchain;
    /* The hand-off lock's "has lost" (concurrency/gatelock2.c): 1 if
     * the thread has lost the gate in its present acquire. Stored by
     * the thread under its lock's chain before it enrols, read by
     * the release that pops it under the same chain, which hands it
     * the gate if it has lost. Any value at birth: it is read only
     * after the thread's own store (gatelock2.lean, `lost`). */
    uint64_t lost;
    /* The turnstile this thread owns (NULL: the one born with it).
     * Guard: the thread while running; the chain lock while it is
     * enrolled, when a waker hands it one. */
    struct turnstile *ts;
    /* The lending record (concurrency/lend.h): lent[p] counts the
     * turnstiles that began to lend this thread level p, back[p]
     * those that stopped; the thread is lent p while they differ.
     * Guard: none is needed. Each is written only by an atomic add
     * of one, under the chain lock of the turnstile that lends. */
    uint64_t lent[LEND_LEVELS];
    uint64_t back[LEND_LEVELS];

    /* Line 1: written only by the CPU that owns the thread. */
    _Alignas(128) uint64_t rsp;          /* saved stack pointer when not running */
    void (*entry)(void *);
    void *arg;
    const char *name;
    /* Fixed before publication. NULL for a stealable thread. */
    struct ccb *pinned_cpu;
    uint64_t tid;                        /* for messages; from one counter, never reused */
    void *stack;                         /* this thread's kernel stack, KSTACK_SIZE from here
                                            (vm/kstack.h); NULL for idle */
    struct thread *reap_next;            /* the zombie list, then the cache (thread_alloc.c) */
    struct space *space;                 /* the attached address space, set at creation and by exec;
                                            NULL for a kernel thread and once the thread has left its
                                            group (proc_thread_exit). Loaded by the HAL on every return
                                            to ring 3 (threads/INVARIANTS.md, "Attachment is explicit") */
    struct proc *proc;                   /* the thread group (proc/proc.h); NULL for a kernel thread and
                                            for the boot exercise's bare user threads */
    struct thread *chan_next;            /* the sleep queue's list (scheduler/sleepq.c), under the
                                            sleepq lock sq_idx names */
    struct thread *chan_prev;            /* its back link, so an unlink needs no walk */
    struct wchan wchan;                  /* the channel of its wait, under that lock */
    uint64_t sq_idx;                     /* the sleepq lock it is queued under, 0 none; written by a
                                            read-modify-write under that lock, read by a kick */
    uint64_t sq_mark;                    /* how its wait ended: SLEEPQ_* set by the waker or the
                                            kick, cleared by the sleeper before each wait */
    struct callout sq_timer;             /* its wait's callout (time/callout.c) */
    struct thread *group_next;           /* the group's threads (proc/proc.h), under proc_lock */
    struct exec_buf *exec;               /* this thread's exec buffer, a frame kept with the unit
                                            (proc/exec.c); the dispatcher's sites fill it */
    void *fpu;                           /* this thread's floating-point save area, a frame kept
                                            with the unit (arch/x86_64/hal/fpu.h): its x87, SSE and
                                            MXCSR state whenever it is not in ring 3 */

    /* Line 2: the thread's user-mode identity and state, written by
     * its creator before it runs and by the thread itself after. */
    _Alignas(128) uint64_t utid;         /* the id user space sees (gettid): the group's pid for its
                                            first thread, else a number from the same counter, as on
                                            Linux; 0 for a kernel thread and a bare user thread */
    uint64_t fs_base;                    /* the user's TLS base, loaded on every return to ring 3
                                            (arch_prctl ARCH_SET_FS; clone's tls) */
    uint64_t clear_child_tid;            /* set_tid_address, clone's CLONE_CHILD_CLEARTID: the user
                                            word zeroed and woken at exit, checked by the dispatcher
                                            (0 none) */
    uint64_t settid;                     /* a clone prepared and not yet made, CLONE_PARENT_SETTID's:
                                            the record sys_clone kept for clone_settid, which writes
                                            the id and makes the thread (proc/proc.c); 0 none */
    uint64_t sigmask;                    /* blocked signals (rt_sigprocmask); proc/sys.c */
    uint64_t sigpending;                 /* signals sent to this thread alone (tkill, tgkill), bit sig - 1,
                                            under proc_lock, read atomically; taken before the group's */
    uint64_t alt_sp, alt_size;           /* the alternate signal stack (sigaltstack); size 0 none */
    uint64_t sys_nr;                     /* the number of the system call in progress plus one, set
                                            by the entry glue (hal/user.c) and cleared at the return
                                            to ring 3, where a call a signal interrupted is restarted
                                            (proc/signal.c); 0 between calls */
    uint64_t saved_sigmask;              /* rt_sigsuspend's mask to restore when its wait ends:
                                            valid while restore_sigmask is set */
    uint64_t restore_sigmask;
    struct thread_sender { uint32_t pid, uid; } *sigfrom; /* pid and uid that sent each signal of sigpending (tkill,
                                            tgkill: si_code SI_TKILL), slot sig - 1 (NSIG), written
                                            when the bit is set from clear, under proc_lock */
    uint64_t sleep_deadline;             /* a nanosleep, clock_nanosleep or poll a signal interrupted
                                            with no handler run: the boot CPU's tick it sleeps to when
                                            the call is restarted (proc/sys.c, files/calls.c), 0 none;
                                            cleared when a handler runs instead (proc/signal.c). The
                                            thread's own */
    uint64_t sys_serial;                 /* the system calls the thread has entered, counted by the
                                            entry glue (hal/user.c) before the dispatch: which call
                                            is in progress. The thread's own */
    uint64_t stage_serial;               /* the call whose read holds a frame in the thread's stage
                                            (files/netdev_glue.c); the frame is that call's alone.
                                            The thread's own */
    uint64_t pipe_call;                  /* inside a read or write of a pipe's end file, its call
                                            mutex held (files/pipe_alloc.c, call_begin). The thread's
                                            own */
    uint64_t sigpipe_due;                /* a SIGPIPE pipe_sigpipe owed inside such a call, sent at
                                            its end with the mutex given back (the lock order: proc
                                            is not taken under file). The thread's own */
    uint64_t sock_serial;                /* the call whose socket state lies in the thread's exec
                                            buffer's pack (files/sockcall.c, sock_call): written
                                            only there, after the state is zeroed; apart from
                                            stage_serial, which a family's read uses for its own
                                            stage in the same call. The thread's own */
    uint64_t place;                      /* the turn of the next thread it makes, plus one; 0 before
                                            its first (scheduler/sched.c, make_runnable). The
                                            thread's own */
    uint64_t lock_classes;               /* the adaptive classes it holds, bit enum adaptive_class,
                                            and the interrupt and exception entries it is inside
                                            (concurrency/lockorder.c); last, where no offset moves.
                                            The thread's own */
    uint64_t lock_entries;
    struct copy_attempt *copy_attempt; /* scoped by files/calls.c */
    struct space *moved_space;        /* private requeue header pin */
    uint32_t futex_bitset;            /* fixed while on a sleep queue */
    uint8_t fuse_npages;              /* WRITE pins in the exec buffer until syscall return */
    bool fuse_stage;                  /* current stage_serial names a FUSE request */
    uint64_t io_progress;             /* earlier vectors of this syscall */
    char comm[16];                   /* user task name, private to this thread */
    uint64_t fuse_exit_until;         /* bounded final writeback after leaving the group */
    bool access_real;                 /* scoped to access path resolution */
    bool no_new_privs;               /* sticky across exec */
};

/* One frame per thread. Exec uses the pack area for pointers to
 * temporary frames (proc/exec.c). Other calls, including select
 * and socket I/O, use the same space for their own staging. */
#define EXEC_BUF_STR_MAX 256                  /* EXEC_STR_MAX, syscall/syscall.h */
#define EXEC_BUF_SCRATCH 512                  /* SCRATCH_LEN */
#define EXEC_BUF_CHUNK   256                  /* SYS_WRITE_MAX: the file layer's chunk (files/rw.lean) */
struct exec_buf {
    char path[EXEC_BUF_STR_MAX];              /* exec's path, and every other call's (open, stat, ...) */
    _Alignas(16) uint8_t scratch[EXEC_BUF_SCRATCH];
    _Alignas(16) uint8_t chunk[EXEC_BUF_CHUNK];   /* the chunk between user memory and a file */
    /* pread64's and pwrite64's offset (files/calls.c): while pio_on,
     * the core's regular-file read and write (files/vfs.c) move bytes
     * at pio_off and advance it, and the open file's position is
     * neither read nor written. Set and cleared by the thread itself
     * around one call. */
    uint64_t pio_on;
    uint64_t pio_off;
    union {
        char pack[4096 - EXEC_BUF_STR_MAX - EXEC_BUF_SCRATCH - EXEC_BUF_CHUNK - 16];
        struct {
            struct frame *input;
            struct frame *slots[2];
            struct frame *pages[32];
            uint64_t used;
        } args;
    };
};
_Static_assert(sizeof(struct exec_buf) == 4096, "an exec buffer is one frame");

_Static_assert(sizeof(struct thread) % 128 == 0, "thread is whole lines");

/* The id, for messages. */
static inline uint64_t thread_tid(const struct thread *t)
{
    return t->tid;
}

/* The thread cache (thread_alloc.c, generated from thread_alloc.lean;
 * thread_alloc_unit.c, trusted). thread_alloc hands out
 * a zeroed record (BLOCKED, never created) with a turnstile in ts, a
 * stack in stack and a fresh tid, or THREAD_NONE when thread_cap
 * threads are alive or no unit can be had; never blocks (core lock), so it is
 * callable from idle at bring-up, and refills the cache from the slab
 * when the caller is a thread. thread_free recycles a published
 * zombie: thread_reap only. thread_reap (thread_life.c, generated) is
 * one pass of the reaper: it recycles the zombies whose final
 * switch-out is published and returns whether one is left that is
 * not, or another pass is under way. thread_cache_init runs once on
 * the boot CPU after the slab and the stack pool exist;
 * thread_reaper_start creates the reaper, after smp_start. */
void thread_cache_init(void);
struct thread *thread_alloc(void);

/* The most threads alive at once, the CPUs' idle threads apart: a
 * record thread_alloc has handed out and thread_free has not taken
 * back is a live thread. thread_alloc answers THREAD_NONE at the cap
 * (and when it finds no unit); clone then answers EAGAIN.
 *
 * The cap is the word thread_cap, a number fixed at boot from memory
 * (PLAN.md, t2): thread_cap_init stores it once, on the boot CPU,
 * before any thread is made, before the arenas sized from it
 * (vm/kstack.h, files/fd.h) and before another CPU starts, and
 * nothing writes it again. thread_alloc's compare reads it; the
 * theorems are of every value it can hold (thread_alloc_cap.lean).
 * thread_live is the count, under thread_cache_lock.
 *
 * The rule (thread_alloc_unit.c, thread_cap_init; arch/x86_64/
 * INVARIANTS.md, "Constants", THREADS_MAX, has how the constants
 * were chosen). With F the frames free when boot_mem_release
 * returns:
 *
 *   thread_cap = min(THREADS_MAX, THREADS_KERNEL +
 *                    F / (THREADS_MEM_SHARE * THREAD_UNIT_FRAMES))
 *
 * and "threads=N" on the command line lowers it to N, to no less
 * than THREADS_KERNEL (a larger N, or none, leaves the rule's).
 *
 * THREADS_MAX        the compile-time maximum: threads/
 *                    threads_max.lean's, which the other modules'
 *                    theorems name and whose arrays the arenas'
 *                    are (static, sized by it). The boot never
 *                    stores more.
 * THREAD_UNIT_FRAMES what a thread pins for as long as the kernel
 *                    runs, in frames: its stack's and two (the
 *                    start block's and the floating-point area's);
 *                    the record and the turnstile are the slab's.
 * THREADS_MEM_SHARE  the units of a full cap are at most this
 *                    fraction of F, inverted.
 * THREADS_KERNEL     the margin: places added for the kernel's own
 *                    threads, so that they do not come out of the
 *                    number memory gives, and the least the cap
 *                    can be. It is in the number, not held back:
 *                    thread_alloc has one compare, and a program
 *                    can still take every place. */
#define THREADS_MAX ((uint64_t)1024)
#define THREAD_UNIT_FRAMES ((uint64_t)6)
#define THREADS_MEM_SHARE ((uint64_t)5)
#define THREADS_KERNEL ((uint64_t)128)
extern uint64_t thread_cap;
extern uint64_t thread_live;
/* Fix the cap: frames is F above, limit the command line's N or 0
 * for none. Once, on the boot CPU, after boot_mem_release and before
 * fdtable_init, kstack_init and thread_cache_init. Returns the cap. */
uint64_t thread_cap_init(uint64_t frames, uint64_t limit);

/* Whether the caller may take an adaptive lock: a thread that is not
 * idle, with preemption and interrupts on. What the thread cache and
 * the stack cache ask before refilling inline (vm/kstack.c). */
bool thread_may_block(void);
void thread_free(struct thread *t);
bool thread_reap(void);
void thread_reaper_start(void);
uint64_t thread_next_tid(void);
extern uint64_t thread_cache_free, thread_reaped;

bool thread_claim(struct thread *t);                     /* RUNNABLE -> RUNNING */
void thread_set_current(struct thread *t);               /* this CPU runs t */
void thread_switched_out(struct thread *t, uint64_t st); /* -> RUNNABLE or BLOCKED */
bool thread_wake(struct thread *t);                      /* BLOCKED -> WAKING; stub-safe */
void thread_drained(struct thread *t);                   /* WAKING -> RUNNABLE */
