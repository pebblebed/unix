/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The trusted glue around the proved scheduler loop. The loop itself,
 * schedule() and sched_finish(), is loop.c, emitted from loop.lean
 * (proof 3c). Here: the idle thread (sched_init), thread creation (a
 * record from the cache, its stack laid out, the wake CAS, the home
 * enqueue or the stub wake), the stub wake and the reschedule IPI's
 * stub, the entry points that mask and call schedule, and the tick's
 * slice accounting. Records, exit and the reaper are
 * threads/thread_alloc.c.
 *
 * Queues. Each CPU has a stealable queue (index cpu) and a pinned
 * queue (index PINNED_QUEUE(cpu)). The loop serves the pinned queue
 * first; stealing reads other CPUs' stealable queues only, so a pinned
 * thread runs on its CPU and nowhere else. Interrupt threads are
 * pinned: their handoff from a stub relies on it (time/handoff.lean).
 *
 * The switch protocol. The thread switched away from is published,
 * as RUNNABLE on the queue or as BLOCKED, only after the switch has
 * completed, by the thread switched to (sched_finish), so a thread is
 * never claimable while its stack is live; proved in loop.lean. Idle
 * is per CPU, never on a queue, always RUNNING.
 *
 * Preemption count lives in the CCB. schedule stores 1 on entry and
 * sched_finish stores 0, so schedule is entered at 0, or at 1 by a
 * blocker holding exactly the sleep-queue lock in ccb.block_lock. */
#include <stddef.h>
#include "scheduler/sched.h"
#include "scheduler/ccb.h"
#include "scheduler/runqueue.h"
#include "scheduler/wakelist.h"
#include "threads/thread.h"
#include "concurrency/turnstile.h"
#include "concurrency/lend.h"
#include "threads/thread_prims.h"
#include "arch/x86_64/hal/intr.h"
#include "arch/x86_64/hal/ctx.h"
#include "devices/console/console.h"
#include "lib/panic.h"
#include "arch/x86_64/hal/smp.h"
#include "concurrency/corelock_prims.h"
#include "syscall/ucopy_prims.h"
#include "arch/x86_64/hal/user.h"
#include "arch/x86_64/hal/fpu.h"
#include "arch/x86_64/hal/trap.h"
#include "memory_management/slab_alloc/slab.h"
#include "vm/kstack.h"

static struct ccb *me(void) { return &ccb[cpu_id()]; }

static uint64_t home_queue(const struct thread *t)
{
    return t->pinned ? PINNED_QUEUE(cpu_id()) : cpu_id();
}

/* The level is read by the enqueue, under the queue's lock, from the
 * thread's base and its lending counts (runqueue3.c, emitted from
 * runqueue3.lean; PLAN.md, G8o and G8p). With no lender in the tree
 * the counts are all 0 and the level read is the base. */
void sched_enqueue_home(struct thread *t)
{
    /* A new stay on a run queue begins: the count of loans taken
     * back in the last one (thread.h, qback) is folded into this
     * CPU's high-water mark and cleared. TRUSTED, read: t is on no
     * queue here (WAKING, or RUNNING on this CPU), so qof is 0 and no
     * requeue writes the count: one that read qof earlier holds a
     * lock qof no longer names, looks again and does nothing
     * (runqueue3_zero.lean, requeue_zero). The emitted enqueue
     * below is not touched. */
    struct ccb *c = me();
    uint64_t nb = __atomic_load_n(&t->qback, __ATOMIC_ACQUIRE);
    if (nb > c->qback_hw)
        c->qback_hw = nb;
    __atomic_store_n(&t->qback, 0, __ATOMIC_RELEASE);
    /* A thread still RUNNING here is the one a pass switched away
     * from with SCHED_YIELD (loop.c, sched_finish): it stays
     * runnable, and c->current is already the thread the pass
     * picked. A drained or new thread is WAKING. */
    uint64_t yielded = __atomic_load_n(&t->state, __ATOMIC_ACQUIRE) == THREAD_RUNNING;
    sched_enqueue_lent(home_queue(t), t);
    /* The judge's count (Linear PEB-726; MEM_GETSCHED, the boot's
     * case "selftest=wakepass"): the pass handed the CPU to a thread
     * popped from a worse level's list than the one the outgoing
     * thread has just been linked on. TRUSTED, read: two loads of
     * qlv, a word the link alone stores (runqueue3.c); the picked
     * thread is this CPU's and on no list, the outgoing one may
     * already be another CPU's, and a count that is off by such a
     * race is a count, not a state. */
    if (yielded != 0 && __atomic_load_n(&c->current->qlv, __ATOMIC_RELAXED) >
                            __atomic_load_n(&t->qlv, __ATOMIC_RELAXED))
        c->worse_picks++;
}

/* Per CPU, once, before this CPU takes interrupts. The boot context
 * becomes the idle thread, the record in the CCB, on the boot stack it
 * is running on. Its state is written directly: it is already
 * running, was never BLOCKED, RUNNABLE or on a queue, and no other CPU
 * can name it yet. This is the one state write outside the proved
 * transitions (scheduler/INVARIANTS.md, "Idle thread"). Idle never
 * blocks, so it has no turnstile. */
void sched_init(void)
{
    struct ccb *c = me();
    struct thread *t = &c->idle_thread;
    t->tid = thread_next_tid();
    t->name = "idle";
    t->prio = NPRIO - 1;
    t->epri = t->prio;
    t->state = THREAD_RUNNING;
    c->idle = t;
    c->current = t;
    c->slice = SLICE_TICKS;
    printk("sched: cpu %lu idle is thread %lu\n", cpu_id(), thread_tid(t));
}

/* First code of a new thread, from ctx_entry: finish the switch that
 * brought us here (which drops the preemption count to 0), unmask,
 * run, exit. */
void thread_start(void (*entry)(void *), void *arg)
{
    sched_finish();
    intr_set(true);
    entry(arg);
    thread_exit();
}

/* A new thread: a zeroed record (BLOCKED) with its stack prepared to
 * enter thread_start. Not yet runnable. */
static struct thread *thread_fill(struct thread *t, const char *name, void (*entry)(void *), void *arg,
                                  uint64_t prio, uint64_t pinned)
{
    t->name = name;
    t->prio = prio;
    t->epri = prio;
    t->entry = entry;
    t->arg = arg;
    t->pinned = pinned;
    t->rsp = ctx_stack_init(t->stack, KSTACK_SIZE, entry, arg);
    return t;
}

/* A record filled, or THREAD_NONE at thread_cap or with no unit to
 * be had, nothing made. */
static struct thread *thread_new_or_none(const char *name, void (*entry)(void *), void *arg,
                                         uint64_t prio, uint64_t pinned)
{
    struct thread *t = thread_alloc();
    if (t == THREAD_NONE)
        return THREAD_NONE;
    return thread_fill(t, name, entry, arg, prio, pinned);
}

/* The kernel's own creators that run before any user program can
 * (bring-up, the boot exercise's threads, init's first thread) have
 * no error to give: a refusal there is a kernel that cannot start,
 * and they stop. A creator that runs once user programs exist asks
 * through thread_create_try and goes on. clone does not come here
 * (thread_create_user_frame_in, with a record it asked for itself). */
static struct thread *thread_new(const char *name, void (*entry)(void *), void *arg, uint64_t prio,
                                 uint64_t pinned)
{
    struct thread *t = thread_new_or_none(name, entry, arg, prio, pinned);
    if (t == THREAD_NONE)
        panic("thread_new: no thread for %s (thread_cap alive, or no unit)", name);
    return t;
}

/* Make a new thread runnable here: win the wake CAS as a drainer
 * would, then enqueue on its home queue. Called by make_runnable,
 * below, which chooses the CPU. */
static void make_runnable_here(struct thread *t)
{
    bool was = intr_disable();               /* home_queue reads cpu_id(): stay put */
    if (!thread_wake(t))                     /* BLOCKED -> WAKING */
        panic("new thread %lu not BLOCKED", thread_tid(t));
    sched_enqueue_home(t);                   /* WAKING -> RUNNABLE, on the queue */
    intr_set(was);
}

/* A thread's home (scheduler/INVARIANTS.md; PLAN.md, sp2). A new
 * unpinned thread is made runnable on a CPU chosen in turn: a
 * creator's first goes to the CPU after the one the creator is on,
 * and each one after to the CPU after the last's, over smp_online().
 * So the threads one creator makes in a row go to as many CPUs as
 * there are, whatever other creators do meanwhile and wherever the
 * creator itself has moved, and its own CPU is the last of its first
 * round. The turn is the creator's (thread.h, place), written by it
 * alone; the boot context's is its idle record's.
 *
 * On another CPU the making is a stub wake with preemption off, as
 * thread_create_on's is: the wake CAS, the push on that CPU's wake
 * list (no lock), the reschedule interrupt; that CPU's next pass
 * enqueues it. On the creator's own CPU, and for every pinned
 * thread, it is make_runnable_here as before; with one CPU online
 * (all of the boot before smp_start) every creation is that.
 *
 * The choice is placement and no more: it reads no queue and no
 * other CPU's state, nothing reads where a thread was made, and an
 * idle CPU may steal the thread from there as from anywhere. */
static void make_runnable(struct thread *t)
{
    if (t->pinned) {
        make_runnable_here(t);
        return;
    }
    preempt_disable();                       /* cpu_id(): stay put */
    struct thread *self = thread_self();
    uint64_t c = cpu_id();
    uint64_t turn = self->place != 0 ? self->place - 1 : c + 1;
    uint64_t d = turn % smp_online();
    self->place = turn + 2;                  /* the next turn, plus one */
    if (d == c)
        make_runnable_here(t);
    else if (!sched_stub_wake(t, ccb_at(d)))
        panic("new thread %lu not BLOCKED", thread_tid(t));
    preempt_enable();
}

static struct thread *thread_create_here(const char *name, void (*entry)(void *), void *arg,
                                   uint64_t prio, uint64_t pinned)
{
    struct thread *t = thread_new(name, entry, arg, prio, pinned);
    make_runnable(t);
    return t;
}

/* A user thread's first act: into ring 3 through the start block's
 * frame, copied to this stack, and with the block's floating-point
 * image in its own area; the block is returned first. */
struct user_start {
    _Alignas(16) struct trap_frame f;
    _Alignas(FPU_AREA_ALIGN) uint8_t fpu[FPU_AREA_SIZE];
    struct user_init u;
};

static void user_thread_start(void *p)
{
    struct user_start *s = p;
    struct thread *t = thread_self();
    _Alignas(16) struct trap_frame f = s->f;
    fpu_area_copy(t->fpu, s->fpu);
    t->utid = s->u.utid;
    t->fs_base = s->u.fs_base;
    t->sigmask = s->u.sigmask;
    t->alt_sp = s->u.alt_sp;
    t->alt_size = s->u.alt_size;
    t->clear_child_tid = s->u.clear_child_tid;
    /* CLONE_CHILD_SETTID (PEB-1164): the id at the child's word before
     * its first instruction in ring 3, as the reference kernel's
     * schedule_tail stores it (kernel/sched/core.c: put_user of the
     * task's pid, its error discarded) at the new task's first run,
     * before it returns to user mode. The thread's first act, in its
     * own context: interrupts on and the preemption count 0
     * (thread_start's), no lock held (the record is zeroed,
     * thread_alloc's), so the copy's enter, its fix-up and its
     * bounded copy-on-write retries run as in a system call: a clone
     * that copies memory meets its word on a copy-on-write page, and
     * the fault path may take the space's lock, which no masked
     * context may (concurrency/lockorder.c). A store that cannot
     * land is ignored, as there. It precedes proc_return_to_user
     * (hal/user.c's first call at the return): a thread whose group
     * is leaving stores too, as the reference's does before any
     * signal is acted on. */
    if (s->u.child_settid != 0)
        (void)copy_out_word(s->u.child_settid, s->u.utid);
    kfree(p);
    user_return_to(&f);
}

struct thread *thread_create_user_frame(const char *name, struct proc *P, struct space *S,
                                        const struct trap_frame *f, const void *fpu,
                                        const struct user_init *u, uint64_t prio)
{
    struct thread *t = thread_alloc();
    if (t == THREAD_NONE)
        panic("thread_create_user: no thread for %s (thread_cap alive, or no unit)", name);
    void *start = thread_user_start_new();
    if (start == NULL)
        panic("thread_create_user: no start block for %s", name);
    return thread_create_user_frame_in(t, start, name, P, S, f, fpu, u, prio);
}

void *thread_user_start_new(void)
{
    return kmalloc(sizeof(struct user_start));
}

void thread_user_start_free(void *start)
{
    kfree(start);
}

/* Nothing here allocates: the record and the start block are the
 * caller's, so a thread is made whenever they were had. */
struct thread *thread_create_user_frame_in(struct thread *t, void *start, const char *name,
                                           struct proc *P, struct space *S,
                                           const struct trap_frame *f, const void *fpu,
                                           const struct user_init *u, uint64_t prio)
{
    struct user_start *p = start;
    p->f = *f;
    if (u != NULL)
        p->u = *u;
    else
        p->u = (struct user_init){ 0 };
    if (fpu != NULL)
        fpu_area_copy(p->fpu, fpu);
    else
        fpu_area_init(p->fpu);
    thread_fill(t, name, user_thread_start, p, prio, 0);
    t->space = S;                            /* attached once, here */
    t->proc = P;
    t->utid = p->u.utid;                     /* its id before it is listed or runs: tkill finds a thread
                                                by this word, and the maker may ask at once */
    make_runnable(t);
    return t;
}

struct thread *thread_create_user(const char *name, struct space *S, uint64_t rip, uint64_t rsp,
                                  uint64_t arg, uint64_t prio)
{
    struct trap_frame f = { 0 };
    f.rip = rip;
    f.rsp = rsp;
    f.rdi = arg;
    f.cs = USER_CS;
    f.ss = USER_SS;
    f.rflags = RFLAGS_USER;
    return thread_create_user_frame(name, NULL, S, &f, NULL, NULL, prio);
}

struct thread *thread_create_proc(const char *name, struct proc *P, struct space *S, uint64_t utid,
                                  void (*entry)(void *), uint64_t prio)
{
    struct thread *t = thread_new(name, entry, NULL, prio, 0);
    t->space = S;
    t->proc = P;
    t->utid = utid;
    make_runnable(t);
    return t;
}

struct thread *thread_create(const char *name, void (*entry)(void *), void *arg, uint64_t prio)
{
    return thread_create_here(name, entry, arg, prio, 0);
}

struct thread *thread_create_try(const char *name, void (*entry)(void *), void *arg, uint64_t prio)
{
    struct thread *t = thread_new_or_none(name, entry, arg, prio, 0);
    if (t != THREAD_NONE)
        make_runnable(t);
    return t;
}

struct thread *thread_create_pinned(const char *name, void (*entry)(void *), void *arg, uint64_t prio)
{
    /* A pinned thread is of the best level, but in the exercise boots
     * that pin below it on purpose (sched.h, sched_pins_below_top;
     * Linear PEB-726). TRUSTED, read; a panic before a state nobody
     * has read: a pinned thread at a worse level is served before a
     * better stealable one the tick asked the pass for. */
    if (prio != 0 && __atomic_load_n(&sched_pins_below_top, __ATOMIC_RELAXED) == 0)
        panic("pinned thread \"%s\" at level %lu: a pinned thread is of level 0", name, prio);
    return thread_create_here(name, entry, arg, prio, 1);
}

struct thread *thread_create_on(const char *name, void (*entry)(void *), void *arg, uint64_t prio,
                          struct ccb *cpu)
{
    struct thread *t = thread_new(name, entry, arg, prio, 0);
    preempt_disable();
    if (!sched_stub_wake(t, cpu))
        panic("new thread %lu not BLOCKED", thread_tid(t));
    preempt_enable();
    return t;
}

bool sched_stub_wake(struct thread *t, struct ccb *d)
{
    if (!thread_wake(t))                     /* BLOCKED -> WAKING, or nothing */
        return false;
    wakelist_push(t, d);                     /* WAKING, on d's list */
    if (d == me())
        me()->need_resched = 1;              /* drained at the next scheduler entry */
    else
        smp_send_resched(d);                 /* its stub sets need-resched there */
    return true;
}

void sched_wake(struct thread *t)
{
    preempt_disable();
    if (!sched_stub_wake(t, me()))
        panic("sched_wake: thread %lu is not BLOCKED", thread_tid(t));
    preempt_enable();                        /* need-resched is set: schedules */
}

void sched_resched_stub(void)
{
    struct ccb *c = me();
    c->need_resched = 1;
    c->resched_ipis++;
}

void sched_idle_loop(void)
{
    /* Mask, give the scheduler a chance, else wait. schedule() returns
     * at once with nothing runnable; intr_wait is sti;hlt, and a tick
     * latched during schedule wakes it (intr.lean, wait_no_window). */
    for (;;) {
        intr_disable();
        schedule(SCHED_YIELD);
        intr_wait();
    }
}

void sched_yield(void)
{
    bool was = intr_disable();
    schedule(SCHED_YIELD);
    intr_set(was);
}

/* The tick's slice accounting (scheduler/INVARIANTS.md, "Preemption
 * is bounded", the slice's end). A pass picks before the outgoing
 * thread is queued again (loop.c), so a pass entered with nothing of
 * the running thread's level or better queued here hands the CPU to
 * a worse level. The tick therefore asks for a pass only when one
 * would do right:
 *
 *   a thread of a better level is queued here: at once, at every
 *     tick (and the tick is counted, below_ticks: the running
 *     thread is there by a pass that picked a worse level over a
 *     thread not yet queued again);
 *   else one of the running thread's own level is: at the slice's
 *     end, and at every tick after it;
 *   else: never. The thread runs on, its slice spent, and each
 *     later tick looks again (counted, kept_ticks, where a worse
 *     level is queued: the ticks the kernel before PEB-1137 would
 *     have given away).
 *
 * The idle thread is not counted and asks for nothing here: its
 * loop enters the scheduler after every interrupt, as before.
 *
 * Level alone orders the two queues here. The pick's order is the
 * pinned queue first, whatever its level (loop.c), and the two
 * differ where a pinned thread waits at a level no better than a
 * stealable one's: the tick does not ask for a pass on behalf of a
 * pinned thread of the running thread's level before the slice's
 * end, or of a worse level at all; a pass entered for another
 * reason picks it, and the next tick then finds the better level
 * queued and asks again. Policy keeps only the interrupt threads,
 * of the best level, on pinned queues, where the two orders agree.
 *
 * The running thread's level is the level it was last queued at
 * (qlv, written by the enqueue the pick took it from); a loan made
 * or given back since is the next pass's to read (a releaser marks
 * need-resched itself, sched_relevel).
 *
 * The heads are read with no lock, each one aligned load, and may
 * be stale by a stealer's pop and by nothing else: only this CPU
 * adds to its own queues, in a pass or masked, and this stub runs
 * between those; a thread on its way here is on the wake list,
 * whose push marks need-resched or sends the reschedule interrupt.
 * A head seen and then stolen costs one pass that finds nothing
 * better (it keeps the thread, or picks a worse level, which the
 * next tick's first rule mends). With lending on, a requeue by
 * another CPU can raise a queued thread after the look: one more
 * tick. */
void sched_tick(void)
{
    struct ccb *c = me();
    c->ticks++;
    struct thread *cur = c->current;
    if (cur == c->idle)
        return;
    uint64_t sl = c->slice;
    if (sl > 0)
        c->slice = --sl;
    /* The runner's level NOW, by its base and its lending counts,
     * and not qlv, the level it was last queued at: a loan taken
     * back by another thread while this one runs reaches no queue
     * (sched_requeue_lent finds it on none), and a thread judged by
     * the level it no longer has, with only worse levels queued,
     * was never asked for a pass (Linear PEB-1169; the
     * boot's case selftest=stale). Read with no lock: prio is never
     * written after creation; the counts move by locked adds on any
     * CPU, and lend_epri's answer is the base or a level lent at
     * some instant of the scan (concurrency/lend.h), so a stale
     * answer is a pass too many or a tick late, and the next tick
     * reads again. */
    uint64_t lv = lend_epri(cur, cur->prio);
    uint64_t better = 0, peer = 0, worse = 0;
    for (uint64_t p = 0; p < NPRIO; p++) {
        uint64_t any = 0;
        if (c->pin_head[p] != THREAD_NONE)
            any = 1;
        if (c->rq_head[p] != THREAD_NONE)
            any = 1;
        if (any != 0) {
            if (p < lv)
                better = 1;
            else if (p == lv)
                peer = 1;
            else
                worse = 1;
        }
    }
    if (better != 0) {
        c->below_ticks++;
        c->need_resched = 1;
    } else if (peer != 0) {
        if (sl == 0)
            c->need_resched = 1;
    } else if (worse != 0 && sl == 0) {
        c->kept_ticks++;
    }
}

/* What MEM_GETSCHED reads (files/mem.h): every CPU's counts summed,
 * each a word its own CPU alone writes. */
uint64_t sched_below_ticks(void)
{
    uint64_t n = 0;
    for (uint64_t i = 0; i < MAX_CPUS; i++)
        n += __atomic_load_n(&ccb[i].below_ticks, __ATOMIC_RELAXED);
    return n;
}

/* The most loans taken back from one thread in one stay on a run
 * queue, over every CPU's mark (ccb.h, qback_hw): of the stays that
 * have ended in a new enqueue. A thread queued now is not in it. */
uint64_t sched_qback_hw(void)
{
    uint64_t n = 0;
    for (uint64_t i = 0; i < MAX_CPUS; i++) {
        uint64_t h = __atomic_load_n(&ccb[i].qback_hw, __ATOMIC_RELAXED);
        if (h > n)
            n = h;
    }
    return n;
}

uint64_t sched_look_off;
uint64_t sched_loans_by_hand;
uint64_t sched_pins_below_top;

uint64_t sched_look_sends(void)
{
    uint64_t n = 0;
    for (uint64_t i = 0; i < MAX_CPUS; i++)
        n += __atomic_load_n(&ccb[i].look_sends, __ATOMIC_RELAXED);
    return n;
}

uint64_t sched_worse_picks(void)
{
    uint64_t n = 0;
    for (uint64_t i = 0; i < MAX_CPUS; i++)
        n += __atomic_load_n(&ccb[i].worse_picks, __ATOMIC_RELAXED);
    return n;
}

uint64_t sched_kept_ticks(void)
{
    uint64_t n = 0;
    for (uint64_t i = 0; i < MAX_CPUS; i++)
        n += __atomic_load_n(&ccb[i].kept_ticks, __ATOMIC_RELAXED);
    return n;
}

void sched_irq_exit(void)
{
    struct ccb *c = me();
    if (c->need_resched && c->preempt_count == 0)
        schedule(SCHED_YIELD);
}
