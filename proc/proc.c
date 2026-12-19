/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Processes; proc/proc.h. Trusted; axiom entry in
 * arch/x86_64/INVARIANTS.md is not needed (no asm, no hardware) but
 * the guarantees are proc/INVARIANTS.md's and are argued there.
 *
 * Locking. proc_lock guards every group's fields but the wait
 * channel's; it is never held across a block, and nothing is taken
 * under it but a sleep-queue lock (a leaf) and the slab's. A group's
 * wait channel is a sleep-queue lock hashed from the group
 * (scheduler/sleepq.h): a waiter takes it, consumes the permit if one
 * is there, else enrols itself and blocks holding it (the thread
 * switched to publishes BLOCKED and serves it: PLAN.md, "Blocking
 * across CPUs"); a waker takes it, counts the group's wake_seq up and
 * wakes every enrolled thread or leaves the permit. The condition
 * itself is re-tested under proc_lock after every wake. So a wake
 * between a waiter's test and its block is never lost.
 *
 * A wake writes the group's record, so the record outlives it
 * (proc/INVARIANTS.md, "A group's record outlives every wake of
 * it"; PLAN.md, pw1): a wake is made under proc_lock, where the
 * group is on the table or is the caller's to free; or by a member
 * of the group, which is live while the member is in it. The exit's
 * wake of the parent, which follows the drops, is of the first kind:
 * made in the exit's second section, of the parent read there. The
 * record an exit's last thread reads again after its drops is its
 * own group's, across a reference it took in its first section
 * (proc_hold, proc_put): with init gone a parent's exit frees its
 * zombies. The one read of a record by a thread holding nothing of
 * the group, a vfork parent's of its child's vfork_done, is made
 * across a reference the parent took in the section that made the
 * child (PLAN.md, pw2): the child can be reaped by another thread of
 * the parent before the wait reads it again. A record is freed at
 * its last reference: the table's, dropped by the wait4 that reaps
 * it, by the exit of a group with no parent and by the tree's free
 * of an orphaned zombie, an exiting last thread's or a vfork
 * parent's.
 *
 * Exit. A thread leaves its group under proc_lock; the last one out
 * fixes the status, makes the group a zombie, moves its children to
 * init (or frees them when init is gone: they are reaped by nobody),
 * takes a reference to its own record, then, the lock released,
 * drops the group's space reference, descriptors and filesystem
 * context, and only then, under proc_lock again, marks the group
 * released, sends its parent SIGCHLD and wakes the parent's channel
 * (the parent as it is by then: init, if the first has gone), drops
 * its reference and calls thread_exit. wait4 collects a zombie only
 * once it is marked released (proc/INVARIANTS.md, "A wait follows
 * the release"; PEB-1155): a zombie not yet marked is a child still
 * exiting, to wait4 and to its parent's SIGCHLD handler alike, as on
 * Linux, whose exit_notify follows exit_mm, exit_files and exit_fs.
 * The zombie is reaped by the wait4 that collects it, which drops
 * the table's reference. A leaver
 * that is not the last wakes its group's channel for an exec that
 * waits, in its section. Group exit (exit_group, a
 * fatal signal, an exec by another thread) is a flag each thread of
 * the group sees at its next return to ring 3 (proc_return_to_user)
 * or when its wait returns, and leaves by the same path.
 *
 * Job control (proc/INVARIANTS.md, "Groups and sessions"). A group
 * is in a process group (pgid) and a session (sid), both under
 * proc_lock, copied by fork, changed by setpgid and setsid; a
 * terminal's foreground group and session words are under proc_lock
 * too, so the terminal's checks (proc_tty_check, proc_tty_ioctl) are
 * one section each. A stop signal taken by default stops the group:
 * `stopped` is set, every thread is kicked out of its wait and parks
 * at its return to ring 3 (proc_park_stopped) until SIGCONT clears
 * it as it is sent, whatever its disposition; the parent is told by
 * SIGCHLD and by wait4 with WUNTRACED or WCONTINUED, once per stop or
 * continue (stop_report). */
#include <stddef.h>
#include "proc/proc.h"
#include "proc/proc_table.h"
#include "proc/proc_table_prims.h"
#include "proc/proc_tree.h"
#include "proc/proc_tree_prims.h"
#include "proc/exitmark_prims.h"
#include "proc/sigtake_prims.h"
#include "syscall/syscall.h"
#include "syscall/dispatch_prims.h"
#include "threads/thread.h"
#include "threads/thread_prims.h"
#include "scheduler/ccb.h"
#include "scheduler/sched.h"
#include "scheduler/sleepq.h"
#include "concurrency/adaptive.h"
#include "concurrency/corelock.h"
#include "arch/x86_64/hal/apic.h"
#include "arch/x86_64/hal/intr.h"
#include "arch/x86_64/hal/trap.h"
#include "arch/x86_64/hal/user.h"
#include "memory_management/slab_alloc/slab.h"
#include "vm/space.h"
#include "devices/console/console.h"
#include "devices/tty/tty.h"
#include "files/vfs.h"
#include "files/fd.h"
#include "lib/string.h"
#include "lib/panic.h"

#define SIGSEGV 11
#define SA_NOCLDSTOP 1                               /* rt_sigaction's flag, Linux's value */
#define KERNEL_SENDER ((struct sigsender){ SI_KERNEL, 0, 0 })
#define USER_THREAD_PRIO 1

struct adaptive proc_lock = ADAPTIVE_INIT(ADAPTIVE_PROC);           /* class proc, concurrency/LOCKORDER */
/* The table of groups and the ids' counter, under proc_lock: written
 * by proc/proc_table.c (generated) alone, walked here. */
struct proc *all_procs;
uint64_t next_pid;
struct proc *init_proc;                              /* pid 1 while it lives, under proc_lock */

static struct thread *me(void) { return thread_self(); }

struct proc *proc_current(void)
{
    return me()->proc;
}

/* --- The wait channel --------------------------------------------- */

static struct wchan proc_chan(struct proc *p)
{
    return (struct wchan){ (uint64_t)p, 1 };
}

/* Block on p's channel unless a wake has happened since the caller
 * read seq under proc_lock, having tested its condition there and
 * released it. Returns with no lock held; the caller tests again.
 * A pending signal ends the wait unless uninterruptible. */
static void chan_block(struct proc *p, uint64_t seq, uint64_t flags)
{
    sleepq_wait(proc_chan(p), &p->wake_seq, seq, 0, flags);
}

/* Wake every thread blocked on p's channel and count the wake, so a
 * thread between its test and its block sees it. */
static void chan_wake(struct proc *p)
{
    struct wchan c = proc_chan(p);
    sleepq_acquire(c);
    p->wake_seq++;
    sleepq_wake_locked(c, UINT64_MAX);
    sleepq_release(c);
}

/* --- The group's threads --------------------------------------------- */

/* Under proc_lock: t joins p's list; t leaves it. A thread is on its
 * group's list from before it can first run until its own exit takes
 * it off, once: its creator makes it and lists it in one section of
 * proc_lock (a new thread that runs at once waits at the lock for
 * its exit), so the list never names a thread that has left, whose
 * record the reaper recycles. A thread that is not listed when it
 * leaves is a broken invariant, not an event. */
/* Under proc_lock: end the sleep of every thread of p that must act
 * on what the caller has just recorded, the group leaving (every
 * thread) or a signal (the threads that do not block it; sig 0:
 * every thread). Each returns from its wait with SLEEPQ_INTR, sees
 * proc_signal_ready and leaves the call with EINTR, or tests again. */
static void kick_threads(struct proc *p, uint64_t sig)
{
    for (struct thread *t = p->threads; t != THREAD_NONE; t = t->group_next)
        if (sig == 0 || (t->sigmask & (UINT64_C(1) << (sig - 1))) == 0)
            sleepq_kick(t, SLEEPQ_INTR);
}

#define SIGBIT(sig) (UINT64_C(1) << ((sig) - 1))
#define STOP_SIGNALS (SIGBIT(SIGSTOP) | SIGBIT(SIGTSTP) | SIGBIT(SIGTTIN) | SIGBIT(SIGTTOU))

static bool is_stop_signal(uint64_t sig)
{
    return sig == SIGSTOP || sig == SIGTSTP || sig == SIGTTIN || sig == SIGTTOU;
}

/* Under proc_lock: forget the pending signals in mask, the group's
 * and each thread's (a stop signal and SIGCONT cancel each other as
 * they are sent, as on Linux). */
static void clear_pending(struct proc *p, uint64_t mask)
{
    p->sigpending &= ~mask;
    for (struct thread *t = p->threads; t != THREAD_NONE; t = t->group_next)
        t->sigpending &= ~mask;
}

/* Under proc_lock: p's state changed in a way its parent waits for
 * (an exit, or a stop or a continue: cldstop): SIGCHLD to a parent
 * that handles it, unless the change is a stop or a continue and the
 * parent's action has SA_NOCLDSTOP, and its threads kicked; the
 * parent's channel is woken by the caller, signal or not, as on Linux
 * (a wait4 with WUNTRACED or WCONTINUED): in the section for a stop
 * or a continue, after the release and across a reference for an
 * exit. */
static void notify_parent(struct proc *p, bool cldstop)
{
    struct proc *parent = p->parent;
    if (parent != NULL && !proc_signal_ignored(parent, SIGCHLD) &&
        !(cldstop && (parent->sig[SIGCHLD - 1].flags & SA_NOCLDSTOP) != 0)) {
        sig_post_group(parent, SIGCHLD, (struct sigsender){ SI_KERNEL, (uint32_t)p->pid, p->cred.ruid });   /* Linux's CLD_* codes are owed */
        kick_threads(parent, SIGCHLD);
    }
}

/* --- Groups --------------------------------------------------------- */

/* A new live group under parent with one thread to come, holding one
 * reference to S (the caller's). proc_lock taken here. */
/* A group's signal table: fresh (every disposition SIG_DFL), or a
 * copy of the parent's. */
static struct sigact *sig_table_new(const struct sigact *from)
{
    struct sigact *sig = kmalloc(NSIG * sizeof *sig);
    if (sig == NULL)
        return NULL;
    if (from != NULL)
        memcpy(sig, from, NSIG * sizeof *sig);
    else
        memset(sig, 0, NSIG * sizeof *sig);
    return sig;
}

static void proc_free(struct proc *p)
{
    kfree(p->sig);
    kfree(p);
}

/* Under proc_lock: one more reference to p, which is on the table or
 * the caller's to free: a waker's, across its release (the head of
 * this file). */
static void proc_hold(struct proc *p)
{
    __atomic_add_fetch(&p->refs, 1, __ATOMIC_RELAXED);
}

/* A reference to p dropped, with or without proc_lock: the last frees
 * the record. */
static void proc_put(struct proc *p)
{
    if (__atomic_sub_fetch(&p->refs, 1, __ATOMIC_ACQ_REL) == 0)
        proc_free(p);
}

/* A new group over mm m with the descriptor table and filesystem
 * context given (their references become the group's). */
static struct proc *proc_new(struct proc *parent, struct mm *m, struct fdtable *files,
                             struct fscontext *fs, bool clear_handlers)
{
    struct proc *p = kmalloc(sizeof *p);
    if (p == NULL)
        return NULL;
    memset(p, 0, sizeof *p);
    p->refs = 1;                                     /* the table's, from its entry below */
    p->mm = m;
    p->space = m->space;
    p->files = files;
    p->fs = fs;
    adaptive_acquire(&proc_lock);
    p->sig = sig_table_new(parent != NULL ? parent->sig : NULL);
    if (p->sig == NULL) {
        adaptive_release(&proc_lock);
        kfree(p);
        return NULL;
    }
    if (clear_handlers)
        for (unsigned i = 0; i < NSIG; i++)
            if (p->sig[i].handler != SIG_IGN)
                p->sig[i] = (struct sigact){0};
    /* Serialize a private snapshot and its publication with pivot_root. */
    if (fs == NULL) {
        p->fs = fscontext_copy(parent->fs);
        if (p->fs == NULL) {
            adaptive_release(&proc_lock);
            proc_free(p);
            return NULL;
        }
    }
    proc_tree_enter(p, parent);                      /* its pid, its place on the table and the tree, live */
    if (parent != NULL) {
        memcpy(p->comm, me()->comm, sizeof p->comm);
        p->cred = parent->cred;
        p->effective = parent->effective;
        p->pgid = parent->pgid;                      /* the process group, the session and the terminal go with a fork */
        p->sid = parent->sid;
        p->ctty = parent->ctty;
    }
    adaptive_release(&proc_lock);
    return p;
}

/* The group is leaving: every thread of it exits at its next return
 * to ring 3; those blocked on the channel are woken to see it. The
 * caller holds proc_lock and wakes after releasing it. */
static bool group_leaving(struct proc *p)
{
    return p->pending != 0 || p->group_exit != 0 || p->exec_pending != 0;
}

void proc_wake(struct proc *p)
{
    chan_wake(p);
}

static void hangup_locked(struct tty *tty);
static uint64_t send_pgrp_locked(uint64_t pgid, uint64_t sig, struct sigsender from);

/* Under proc_lock: is process group pgid orphaned, or would it be
 * without `ignored` (NULL: none)? POSIX's definition, as Linux's
 * will_become_orphaned_pgrp has it: no live member other than
 * `ignored` has a parent in another group of its own session, init
 * not counting as a parent (so a child of init alone in its group is
 * in an orphaned one). Group 0 is init's before its setsid, never
 * orphaned here. */
static bool pgrp_orphaned_locked(uint64_t pgid, const struct proc *ignored)
{
    if (pgid == 0)
        return false;
    for (struct proc *q = all_procs; q != NULL; q = q->next_all) {
        if (q->pgid != pgid || q == ignored || q->state != PROC_LIVE)
            continue;
        struct proc *par = q->parent;
        if (par == NULL || par->pid == INIT_PID)
            continue;
        if (par->pgid != pgid && par->sid == q->sid)
            return false;
    }
    return true;
}

/* Under proc_lock: p's group has a stopped live member. */
static bool pgrp_has_stopped_locked(uint64_t pgid)
{
    for (struct proc *q = all_procs; q != NULL; q = q->next_all)
        if (q->pgid == pgid && q->state == PROC_LIVE && q->stopped != 0)
            return true;
    return false;
}

/* Under proc_lock, at an exit: p's group was linked to the rest of
 * its session through `parent` (another group of the session) and is
 * now orphaned, `ignored` gone from it; if it has a stopped member,
 * every member gets SIGHUP, then SIGCONT, as POSIX asks and Linux's
 * kill_orphaned_pgrp does. Called for the exiting group itself (its
 * parent, itself ignored) and for each child it leaves (the exiting
 * group as the parent, the child already given to init). */
static void kill_orphaned_locked(struct proc *p, struct proc *parent, const struct proc *ignored)
{
    if (parent == NULL || p->pgid == 0 || parent->pgid == p->pgid || parent->sid != p->sid)
        return;
    if (pgrp_orphaned_locked(p->pgid, ignored) && pgrp_has_stopped_locked(p->pgid)) {
        send_pgrp_locked(p->pgid, SIGHUP, KERNEL_SENDER);
        send_pgrp_locked(p->pgid, SIGCONT, KERNEL_SENDER);
    }
}

/* The exit's two calls out of the tree's model (proc_tree_prims.h):
 * a child just given to init, whose group the exit may orphan, p
 * being its group's link; and an orphaned zombie's record freed.
 * A child given to init that is a zombie already released is init's
 * to collect now: init is sent its SIGCHLD and woken, here, in the
 * section (PEB-1156; Linux's reparent_leader). One not yet released
 * tells init itself, in its exit's second section, which reads its
 * parent then (proc_thread_exit). */
void proc_tree_orphaned(struct proc *c, struct proc *p)
{
    kill_orphaned_locked(c, p, NULL);
    if (proc_collectable(c) != 0 && c->parent != NULL) {
        notify_parent(c, false);
        chan_wake(c->parent);                        /* init, on the table: this section gave c to it */
    }
}

void proc_tree_free(struct proc *p)
{
    proc_put(p);                                     /* the table's; slab: thread context, lock order proc > slab */
}

void proc_thread_exit(uint64_t code)
{
    struct thread *t = me();
    struct proc *p = t->proc;
    if (p == NULL) {                                 /* the boot exercise's bare user thread */
        __atomic_fetch_add(&user_exited, 1, __ATOMIC_ACQ_REL);
        thread_exit();
    }
    if (t->clear_child_tid != 0) {                   /* set_tid_address: the word, checked by the dispatcher,
                                                        zeroed while the space is still ours */
        copy_out_word(t->clear_child_tid, 0);
        futex_clear_wake(t->clear_child_tid);
        t->clear_child_tid = 0;
    }
    adaptive_acquire(&proc_lock);
    bool last = proc_tree_thread_out(p) == 0;
    proc_tree_thread_leave(p, t);
    t->space = NULL;                                 /* off the group: no reference to its space (v7f) */
    struct proc *parent = NULL;
    struct mm *m = NULL;
    struct fdtable *files = NULL;
    struct fscontext *fs = NULL;
    if (last) {
        p->alarm_deadline = p->alarm_interval = 0;
        if (p->pending != 0)
            p->exit_status = W_SIGNALED(p->pending);
        else if (p->group_exit)
            p->exit_status = W_EXITCODE(p->group_exit_code);
        else
            p->exit_status = W_EXITCODE(code);
        /* A zombie; the children go to init, each group the exit
         * orphans told, or, init gone, lose their parent, the zombies
         * among them freed; init_proc cleared if p is init; p off the
         * table if nobody waits (its reference dropped below). */
        parent = proc_tree_exit(p);
        m = p->mm;
        p->mm = NULL;
        p->space = NULL;
        files = p->files;
        fs = p->fs;
        p->files = NULL;
        p->fs = NULL;
        kill_orphaned_locked(p, parent, p);          /* p was its own group's link */
        if (p->sid == p->pid && p->ctty != NULL && p->ctty->session == p->pid)
            hangup_locked(p->ctty);                  /* the session's leader is gone */
        p->vfork_done = 1;
        proc_hold(p);                                /* this thread's: p is read again after the drops, and with
                                                        init gone a parent's exit frees a zombie (proc_tree_free) */
    } else if (p->exec_pending != 0) {
        chan_wake(p);                                /* the exec'ing thread waits on the group's channel */
    }
    adaptive_release(&proc_lock);
    if (last) {
        mm_put(m);                                   /* the last group's: the space's put evicts this CPU's
                                                        lazy root; we stay in the kernel */
        fdtable_put(files);                          /* the last share closes every descriptor */
        fscontext_put(fs);
        /* The second section: the group is released, and only now
         * may a wait collect it (sys_wait4) and its parent hear of
         * the exit. The parent is read here: it is init if the one
         * that was has exited since, or nobody. */
        adaptive_acquire(&proc_lock);
        if (p->state != PROC_ZOMBIE || p->released != 0)
            panic("proc: pid %lu marked released in state %lu, released %lu", p->pid, p->state, p->released);
        proc_released_set(p);                        /* proc/exitmark.c, emitted: the mark's one store */
        if (p->parent != NULL) {
            notify_parent(p, false);
            chan_wake(p->parent);                    /* in the section: the parent is on the table */
        }
        adaptive_release(&proc_lock);
        if (parent == NULL) {
            printk("proc: pid %lu exited with status %lx and no parent\n", p->pid, p->exit_status);
            proc_put(p);                             /* the table's */
        }
        proc_put(p);                                 /* this thread's */
    }
    t->proc = NULL;
    thread_exit();
}

void proc_fault_exit(uint64_t sig)
{
    struct proc *p = me()->proc;
    adaptive_acquire(&proc_lock);
    if (p->pending == 0)
        p->pending = sig;
    kick_threads(p, 0);
    adaptive_release(&proc_lock);
    chan_wake(p);
    proc_thread_exit(0);
}

/* --- clone ---------------------------------------------------------- */

/* Each extension chunk is already in scratch. */
uint64_t clone3_tail(uint64_t n)
{
    for (uint64_t i = 0; i < n; i++)
        if (me()->exec->scratch[i])
            return ERR(E2BIG);
    return 0;
}

uint64_t clone3_args(uint64_t n, uint64_t *flags, uint64_t *stack, uint64_t *ptid,
                     uint64_t *ctid, uint64_t *tls)
{
    struct {
        uint64_t flags, pidfd, child_tid, parent_tid, exit_signal, stack, stack_size;
        uint64_t tls, set_tid, set_tid_size, cgroup;
    } a = {0};
    _Static_assert(sizeof a == 88, "clone_args v2");
    if (n < 64 || n > sizeof a)
        return ERR(EINVAL);
    memcpy(&a, me()->exec->scratch, n);
    uint64_t allowed = CLONE_VM | CLONE_FS | CLONE_FILES | CLONE_SIGHAND | CLONE_VFORK |
                       CLONE_THREAD | CLONE_SYSVSEM | CLONE_SETTLS | CLONE_PARENT_SETTID |
                       CLONE_CHILD_CLEARTID | CLONE_CHILD_SETTID | CLONE_CLEAR_SIGHAND;
    if ((a.flags & ~allowed) || a.set_tid_size || a.set_tid || a.exit_signal > NSIG)
        return ERR(EINVAL);
    if ((a.flags & CLONE_THREAD) && (a.exit_signal || !(a.flags & CLONE_SIGHAND)))
        return ERR(EINVAL);
    if ((a.flags & CLONE_SIGHAND) && (!(a.flags & CLONE_VM) || (a.flags & CLONE_CLEAR_SIGHAND)))
        return ERR(EINVAL);
    if ((!a.stack != !a.stack_size) || a.stack >= USER_TOP || a.stack_size > USER_TOP - a.stack)
        return ERR(EINVAL);
    *flags = a.flags | a.exit_signal;
    *stack = a.stack + a.stack_size;
    *ptid = a.parent_tid;
    *ctid = a.child_tid;
    *tls = a.tls;
    return 0;
}

/* A clone in two parts. clone_prepare has everything the new thread
 * needs and its id, with nothing yet runnable; clone_make makes the
 * thread, in one section of proc_lock, and nothing in it can fail.
 * Between the two the caller's tid word is written, when
 * CLONE_PARENT_SETTID asked for it (clone_settid, below): the new
 * thread cannot run before the word has its id (proc/INVARIANTS.md,
 * "The tid word before the child"). What clone_prepare had is in a
 * clone_pending. */
struct clone_pending {
    struct thread *c;                                /* the record, from thread_alloc */
    void *start;                                     /* the start block */
    struct proc *child_proc;                         /* the caller's group for a thread, else the new one */
    struct space *S;
    uint64_t flags, stack, tls, ctid;                /* clone's arguments */
    uint64_t id;                                     /* the new thread's id */
};

static uint64_t clone_prepare(uint64_t flags, uint64_t stack, uint64_t tls, uint64_t ctid,
                              struct clone_pending *out)
{
    struct thread *t = me();
    struct proc *p = t->proc;
    if (p == NULL)
        return ERR(EPERM);                           /* a bare user thread has no group to clone */
    bool thread = (flags & CLONE_THREAD) != 0;
    bool share_vm = (flags & CLONE_VM) != 0;
    if (thread && !share_vm)
        return ERR(EINVAL);
    if (thread && (flags & CLONE_VFORK))
        return ERR(EINVAL);

    /* The new thread's record first: at the cap on threads, or with
     * no unit to be had, EAGAIN and nothing made (threads/thread.h,
     * thread_cap; Linux answers EAGAIN at its own limit). Then its
     * start block: with no room in the slab, ENOMEM and nothing made
     * (PLAN.md, m4). A record not used after all goes back, never a
     * thread, and the block with it. */
    struct thread *c = thread_alloc();
    if (c == THREAD_NONE)
        return ERR(EAGAIN);
    void *start = thread_user_start_new();
    if (start == NULL) {
        thread_free(c);
        return ERR(ENOMEM);
    }

    struct space *S;
    struct proc *child_proc;
    if (thread) {
        S = p->space;
        child_proc = p;
    } else {
        /* The mm: the caller's own with CLONE_VM, so the two groups'
         * memory calls run under one lock and keep one account of
         * the space (PLAN.md, m6); a copy otherwise, its space the
         * caller's shared copy-on-write, taken under the caller's mm
         * lock (proc/mm.c). */
        struct mm *m = share_vm ? mm_get(p->mm) : mm_fork(p->mm);
        if (m == NULL) {
            thread_user_start_free(start);
            thread_free(c);
            return ERR(ENOMEM);
        }
        S = m->space;
        /* Copy the descriptor table before taking proc_lock.
         * proc_new takes any private context snapshot under it. */
        struct fdtable *files = (flags & CLONE_FILES) ? fdtable_get(p->files) : fdtable_copy(p->files);
        if (files == NULL) {
            mm_put(m);
            thread_user_start_free(start);
            thread_free(c);
            return ERR(ENOMEM);
        }
        struct fscontext *fs = (flags & CLONE_FS) ? fscontext_get(p->fs) : NULL;
        child_proc = proc_new(p, m, files, fs, flags & CLONE_CLEAR_SIGHAND);
        if (child_proc == NULL) {
            fdtable_put(files);
            if (fs != NULL)
                fscontext_put(fs);
            mm_put(m);
            thread_user_start_free(start);
            thread_free(c);
            return ERR(ENOMEM);
        }
    }
    uint64_t id = thread ? 0 : child_proc->pid;      /* a group's first thread has its pid */
    if (thread) {
        adaptive_acquire(&proc_lock);
        id = proc_tree_thread_in(p);                 /* a thread's id is from the pids' counter, as on Linux */
        adaptive_release(&proc_lock);
    }
    *out = (struct clone_pending){ .c = c, .start = start, .child_proc = child_proc, .S = S, .flags = flags,
                                   .stack = stack, .tls = tls, .ctid = ctid, .id = id };
    return id;
}

/* The making, of what clone_prepare had: clone's answer, the id, at
 * once or, for a vfork, when the child has let its parent go. */
static uint64_t clone_make(const struct clone_pending *cp)
{
    struct thread *t = me();
    struct proc *p = t->proc;
    struct thread *c = cp->c;
    void *start = cp->start;
    struct proc *child_proc = cp->child_proc;
    struct space *S = cp->S;
    uint64_t flags = cp->flags, stack = cp->stack, tls = cp->tls, ctid = cp->ctid, id = cp->id;
    bool thread = (flags & CLONE_THREAD) != 0;
    bool share_vm = (flags & CLONE_VM) != 0;
    _Alignas(16) struct trap_frame f = *user_frame(t);
    f.rax = 0;
    if (stack != 0)
        f.rsp = stack;
    struct user_init u = {
        .utid = id, .fs_base = (flags & CLONE_SETTLS) ? tls : t->fs_base, .sigmask = t->sigmask,
        /* the alternate stack goes with a copy of the memory it is in, not with a thread sharing it */
        .alt_sp = share_vm ? 0 : t->alt_sp, .alt_size = share_vm ? 0 : t->alt_size,
        .clear_child_tid = (flags & CLONE_CHILD_CLEARTID) ? ctid : 0,   /* checked by the dispatcher */
        .child_settid = (flags & CLONE_CHILD_SETTID) ? ctid : 0,        /* checked by the dispatcher */
    };
    /* Made and listed in one section: the thread is runnable from its
     * creation, on any CPU, and must not reach its exit, which takes
     * proc_lock, before it is on its group's list. The making takes
     * nothing from an allocator: the record and the block were had
     * above, before any lock. */
    adaptive_acquire(&proc_lock);
    memcpy(c->comm, t->comm, sizeof c->comm);
    c->no_new_privs = t->no_new_privs;
    c = thread_create_user_frame_in(c, start, thread ? "thread" : "proc", child_proc, S, &f,
                                    t->fpu,                  /* the parent's area: fpu_area_copy saves its live registers first */
                                    &u, USER_THREAD_PRIO);
    proc_tree_thread_join(child_proc, c);            /* listed before it can leave, and before clone returns its id */
    if (flags & CLONE_VFORK)
        proc_hold(child_proc);                       /* the wait below reads it: kept to the wait's end, reaped or not */
    adaptive_release(&proc_lock);
    uint64_t result = id;
    if (flags & CLONE_VFORK) {
        for (;;) {
            adaptive_acquire(&proc_lock);
            bool done = child_proc->vfork_done != 0 || group_leaving(p);
            uint64_t seq = p->wake_seq;
            adaptive_release(&proc_lock);
            if (done)
                break;
            chan_block(p, seq, SLEEPQ_UNINTERRUPTIBLE);   /* the child wakes its parent's channel */
        }
        proc_put(child_proc);
    }
    return result;
}

static uint64_t do_clone(uint64_t flags, uint64_t stack, uint64_t tls, uint64_t ctid)
{
    struct clone_pending cp;
    uint64_t r = clone_prepare(flags, stack, tls, ctid, &cp);
    if (r >= ERR_FIRST)
        return r;
    return clone_make(&cp);
}

/* clone, with the two user pointers the dispatcher checked: ctid is
 * the child's word for the clear and futex wake at its exit when
 * CLONE_CHILD_CLEARTID was set; ptid is the caller's word for the
 * new thread's id when CLONE_PARENT_SETTID was set, and then the
 * clone is in two calls. This one prepares, and answers the id with
 * the new thread not yet made and what was prepared kept in the
 * caller's record (t->settid); the dispatcher's next line is
 * clone_settid(ptid, id), on exactly this condition (a word, and an
 * id for an answer: syscall/dispatch.c), which writes the word and
 * then makes the thread. So the word has the id before the new
 * thread can run, as on the reference kernel, whose clone stores the
 * word and then wakes the new task. A store that cannot land is
 * ignored, as there: the clone is made and answers its id.
 * Without the flag, or with no word, the thread is made here.
 * CLONE_CHILD_SETTID's word is the child's alone to have written:
 * the thread stores it with its id at its first act, before its
 * first instruction in ring 3 (user_thread_start, scheduler/sched.c;
 * proc/INVARIANTS.md, "The tid word before the child"), a store that
 * cannot land ignored, as the reference kernel's is. */
uint64_t sys_clone(uint64_t flags, uint64_t stack, uint64_t ptid, uint64_t ctid, uint64_t tls)
{
    if ((flags & CLONE_SETTLS) && tls >= USER_TOP)
        return ERR(EPERM);
    if (me()->settid != 0)
        panic("clone: a prepared clone of thread %lu was never made", thread_tid(me()));
    if (!(flags & CLONE_PARENT_SETTID) || ptid == 0)
        return do_clone(flags, stack, tls, ctid);
    struct clone_pending *cp = kmalloc(sizeof *cp);
    if (cp == NULL)
        return ERR(ENOMEM);
    uint64_t r = clone_prepare(flags, stack, tls, ctid, cp);
    if (r >= ERR_FIRST) {
        kfree(cp);
        return r;
    }
    me()->settid = (uint64_t)cp;
    return r;
}

uint64_t clone_settid(uint64_t p, uint64_t tid)
{
    struct thread *t = me();
    struct clone_pending *kept = (struct clone_pending *)t->settid;
    if (kept == NULL)
        return 0;
    t->settid = 0;
    struct clone_pending cp = *kept;
    kfree(kept);                                     /* the one free: no path leaves sys_clone with it kept
                                                        and does not come here (proc/INVARIANTS.md) */
    (void)copy_out_word(p, tid);                     /* before the making; a store that fails is ignored */
    (void)clone_make(&cp);                           /* the id again, or after a vfork's wait */
    return 0;
}

uint64_t sys_fork(void)
{
    return do_clone(SIGCHLD, 0, 0, 0);
}

uint64_t sys_vfork(void)
{
    return do_clone(CLONE_VM | CLONE_VFORK | SIGCHLD, 0, 0, 0);
}

void proc_vfork_release(struct proc *p)
{
    adaptive_acquire(&proc_lock);
    p->replacing_mm = false;
    p->vfork_done = 1;
    if (p->parent != NULL)
        chan_wake(p->parent);                        /* in the section: the parent is on the table */
    adaptive_release(&proc_lock);
}

bool proc_leaving(struct proc *p)
{
    adaptive_acquire(&proc_lock);
    bool leaving = group_leaving(p);
    adaptive_release(&proc_lock);
    return leaving;
}

/* An exec's point of no return (proc/exec.c; proc/INVARIANTS.md,
 * "One exec a group"). The mark is p->exec_pending, written only
 * here and only under proc_lock, which decides between two threads
 * that arrive together: the first to hold the lock while the group
 * is not leaving sets it and is the group's exec'er; it kicks the
 * other threads, which leave at their next return to ring 3, waits
 * on the group's channel until it is the only thread, clears the
 * mark in the section that sees the count at one and returns true.
 * A caller that finds the group leaving (the mark, an exit_group or
 * a fatal signal) returns false with nothing changed, and never
 * waits: it gives back what it holds and exits (the reference
 * kernel's de_thread, which answers EAGAIN to a thread already
 * killed). So at most one thread of a group is ever in the wait,
 * and the wait ends: every other thread is leaving. The wait is
 * uninterruptible; a fatal signal sent meanwhile is taken at the
 * new image's first return to ring 3. */
bool proc_exec_sole_thread(struct proc *p)
{
    adaptive_acquire(&proc_lock);
    if (group_leaving(p)) {
        adaptive_release(&proc_lock);
        return false;
    }
    p->exec_pending = 1;                             /* the others leave at their next return to ring 3 */
    for (;;) {
        if (p->nthreads == 1) {
            /* Until proc_vfork_release, an outside reader (procfs)
             * cannot pin p->mm even under proc_lock. */
            p->replacing_mm = true;
            p->exec_pending = 0;
            adaptive_release(&proc_lock);
            return true;
        }
        kick_threads(p, 0);
        uint64_t seq = p->wake_seq;
        adaptive_release(&proc_lock);
        chan_wake(p);                                /* any of them blocked in a wait sees it */
        chan_block(p, seq + 1, SLEEPQ_UNINTERRUPTIBLE);   /* each leaver wakes this channel */
        adaptive_acquire(&proc_lock);
    }
}

/* --- exit, wait, kill, ids ------------------------------------------ */

void sys_exit(uint64_t status)
{
    struct thread *t = me();
    if (t->proc == NULL) {
        printk("user: thread %lu exited with status %lu\n", thread_tid(t), status);
        __atomic_store_n(&user_exit_status, status, __ATOMIC_RELEASE);
    }
    proc_thread_exit(status);
}

void sys_exit_group(uint64_t status)
{
    struct proc *p = me()->proc;
    if (p != NULL) {
        adaptive_acquire(&proc_lock);
        if (!p->group_exit) {
            p->group_exit = 1;
            p->group_exit_code = status;
        }
        kick_threads(p, 0);
        adaptive_release(&proc_lock);
        chan_wake(p);
    }
    sys_exit(status);
}

uint64_t sys_getpid(void)
{
    struct proc *p = me()->proc;
    return p != NULL ? p->pid : 0;
}

uint64_t sys_gettid(void)
{
    return me()->utid;                               /* the pid for a group's first thread */
}

/* The struct rusage this kernel gives (wait4's child, getrusage's
 * who) into the scratch area: all zero. No time is counted per
 * thread or per process (the tick counts per CPU, sched_tick) and no
 * fault, switch or block count is kept, so every field is zero, the
 * two times included (syscall/ABI.md). */
_Static_assert(RUSAGE_LEN <= SCRATCH_LEN, "the scratch area holds a struct rusage");
static void rusage_fill(void)
{
    memset(me()->exec->scratch, 0, RUSAGE_LEN);
}

/* wait4(pid, status, options, rusage): pid > 0 names a child, -1
 * any, 0 any in the caller's process group, less than -1 any in the
 * process group -pid. A zombie marked released is reaped (one not
 * yet marked is a child still running to this call); with WUNTRACED
 * a child stopped since the last report is reported (W_STOPPED), with
 * WCONTINUED one continued (W_CONTINUED), each once; WNOHANG returns
 * 0 instead of waiting; ECHILD when no child matches; a signal to
 * take restarts or interrupts the wait (ERESTARTSYS). With rusage not
 * 0 the child's struct rusage is left in the scratch area when a pid
 * is returned (rusage_fill); the dispatcher checks the pointer and
 * copies it out after the status, so a bad one is EFAULT with the
 * child reaped, as on Linux. */
uint64_t sys_wait4(uint64_t pid, uint32_t options, uint64_t rusage, uint64_t *st)
{
    struct proc *p = me()->proc;
    if (p == NULL)
        return ERR(ECHILD);
    if (options & ~(uint32_t)(WNOHANG | WUNTRACED | WCONTINUED | WAIT_IGNORED))
        return ERR(EINVAL);
    /* Widen before negating a group selector. Linux rejects the
     * one pid whose magnitude cannot be expressed as a pid_t. */
    int64_t want = (int64_t)(int32_t)pid;
    if (want == INT32_MIN)
        return ERR(ESRCH);
    for (;;) {
        adaptive_acquire(&proc_lock);
        bool found = false;
        struct proc *z = NULL, *r = NULL;
        for (struct proc *c = p->children; c != NULL; c = c->sibling) {
            bool match = want == -1 || (want > 0 && c->pid == (uint64_t)want) ||
                         (want == 0 && c->pgid == p->pgid) || (want < -1 && c->pgid == (uint64_t)-want);
            if (!match)
                continue;
            found = true;
            if (c->state == PROC_ZOMBIE) {
                if (proc_collectable(c) == 0)        /* proc/exitmark.c, emitted */
                    continue;                        /* still exiting: its mm, descriptors or filesystem
                                                        context not yet dropped (proc_thread_exit) */
                z = c;
                break;
            }
            if (c->stop_report != 0 &&
                ((c->stop_report == W_CONTINUED) ? (options & WCONTINUED) != 0 : (options & WUNTRACED) != 0)) {
                r = c;
                break;
            }
        }
        if (z != NULL) {
            proc_tree_reap(p, z);
            uint64_t zpid = z->pid, status = z->exit_status;
            adaptive_release(&proc_lock);
            proc_put(z);                             /* the table's */
            if (rusage != 0)
                rusage_fill();
            *st = status;
            return zpid;
        }
        if (r != NULL) {
            uint64_t rpid = r->pid, status = r->stop_report;
            r->stop_report = 0;                      /* reported once */
            adaptive_release(&proc_lock);
            if (rusage != 0)
                rusage_fill();
            *st = status;
            return rpid;
        }
        uint64_t seq = p->wake_seq;
        adaptive_release(&proc_lock);
        if (!found)
            return ERR(ECHILD);
        if (options & WNOHANG)
            return 0;
        if (proc_signal_ready())
            return ERR(ERESTARTSYS);                 /* a signal to take, or the group leaving */
        chan_block(p, seq, 0);
    }
}

/* getrusage(who, usage): RUSAGE_SELF, RUSAGE_CHILDREN and
 * RUSAGE_THREAD (who is an int: the register's low 32 bits) fill the
 * scratch area (rusage_fill) for the dispatcher's copy out; any other
 * who is EINVAL, before the pointer is looked at, as on Linux. */
uint64_t sys_getrusage(uint64_t who)
{
    int32_t w = (int32_t)who;
    if (w != (int32_t)RUSAGE_SELF && w != (int32_t)RUSAGE_CHILDREN && w != (int32_t)RUSAGE_THREAD)
        return ERR(EINVAL);
    rusage_fill();
    return 0;
}

/* Whether sig sent now to thread t of target is dropped because
 * target is the first process: on the reference kernel pid 1 takes
 * no signal whose action is the default (syscall/ABI.md, "Signals").
 * Such a signal is dropped as it is sent unless t blocks it, and
 * SIGKILL and SIGSTOP, which no thread blocks, always; one kept
 * because t blocked it is dropped as it is taken, if its action is
 * still SIG_DFL then (proc/sigtake.c, sigtake_step.lean's
 * init_spared). t is the thread named by tkill or tgkill, or for a
 * send to the group its first thread, whose id is the pid (none once
 * it has exited: then nothing blocks). proc_lock held. */
static bool init_drops(struct proc *target, struct thread *t, uint64_t sig)
{
    if (target->pid != INIT_PID || target->sig[sig - 1].handler != SIG_DFL)
        return false;
    if (t == THREAD_NONE)
        for (struct thread *u = target->threads; u != THREAD_NONE; u = u->group_next)
            if (u->utid == target->pid) {
                t = u;
                break;
            }
    return t == THREAD_NONE || (t->sigmask & SIGBIT(sig)) == 0;
}

/* Post sig from sender `from` to target; proc_lock held. True when
 * something was posted and the target's channel is to be woken after
 * the release; a stop or continue the parent is told of sets
 * *wake_parent, whose channel the caller wakes too (a wait4 with
 * WUNTRACED or WCONTINUED). */
static bool post_signal(struct proc *target, uint64_t sig, struct sigsender from, struct proc **wake_parent)
{
    bool wake = false;
    if (sig == SIGCONT) {                            /* continues as it is sent, whatever its disposition */
        clear_pending(target, STOP_SIGNALS);
        if (target->stopped != 0) {
            target->stopped = 0;
            target->stop_report = W_CONTINUED;
            notify_parent(target, true);
            *wake_parent = target->parent;
            wake = true;                             /* the parked threads re-test (proc_park_stopped) */
        }
    } else if (is_stop_signal(sig)) {
        clear_pending(target, SIGBIT(SIGCONT));
    }
    if (proc_signal_ignored(target, sig) || init_drops(target, THREAD_NONE, sig))
        return wake;                                 /* dropped as it is sent */
    if (sig == SIGKILL) {
        if (target->pending == 0)
            target->pending = sig;                   /* fatal now: it cannot be caught or blocked */
        kick_threads(target, 0);
    } else {
        sig_post_group(target, sig, from);           /* a second while pending keeps the first's sender;
                                                        taken by a thread that does not block it */
        kick_threads(target, sig);
    }
    return true;
}

/* Under proc_lock, where the target and its parent are on the table:
 * the wakes post_signal asked for. */
static void finish_post(struct proc *target, bool wake, struct proc *wake_parent)
{
    if (wake)
        chan_wake(target);
    if (wake_parent != NULL)
        chan_wake(wake_parent);
}

/* ITIMER_REAL. Keep absolute times in microseconds on the same clock
 * as clock_gettime. Round only the sleep, so neither a short interval
 * nor a delayed wake shifts the phase of later expirations. */
#define TICK_US ((uint64_t)TICK_MS * 1000)
#define USEC_PER_SEC 1000000ull

struct timer_time {
    int64_t sec, usec;
};

struct real_timer {
    struct timer_time interval, value;
};
_Static_assert(sizeof(struct real_timer) == ITIMER_LEN && ITIMER_LEN <= SCRATCH_LEN,
               "the x86_64 itimerval in scratch");

static bool timer_valid(struct timer_time t)
{
    return t.sec >= 0 && t.usec >= 0 && t.usec < 1000000;
}

static uint64_t timer_us(struct timer_time t)
{
    /* Saturate at the signed nanosecond limit before multiplying. */
    uint64_t max = INT64_MAX / 1000;
    if ((uint64_t)t.sec > (max - t.usec) / USEC_PER_SEC)
        return max;
    return t.sec * USEC_PER_SEC + t.usec;
}

static struct timer_time timer_timeval(uint64_t us)
{
    return (struct timer_time){ us / USEC_PER_SEC, us % USEC_PER_SEC };
}

/* The worker takes no process reference into its wait. A change
 * between its scan and enrolment makes the word comparison fail. */
static uint64_t timer_seq;
static struct wchan timer_chan(void)
{
    return (struct wchan){ (uint64_t)&timer_seq, 1 };
}

static uint64_t real_itimer(uint32_t which, const struct real_timer *update)
{
    if (which != 0)
        return which <= 2 ? ERR(ENOSYS) : ERR(EINVAL);

    struct proc *p = me()->proc;
    adaptive_acquire(&proc_lock);
    uint64_t now = clock_ns(CLOCK_MONOTONIC) / 1000;
    uint64_t left = p->alarm_deadline == 0 ? 0 :
                    p->alarm_deadline > now ? p->alarm_deadline - now : 1;
    struct real_timer old = { timer_timeval(p->alarm_interval), timer_timeval(left) };
    if (update != NULL) {
        uint64_t delay = timer_us(update->value);
        p->alarm_deadline = delay ? now + delay : 0;
        p->alarm_interval = delay ? timer_us(update->interval) : 0;
        __atomic_add_fetch(&timer_seq, 1, __ATOMIC_RELEASE);
    }
    adaptive_release(&proc_lock);
    if (update != NULL)
        sleepq_wake(timer_chan(), 1);
    memcpy(me()->exec->scratch, &old, sizeof old);
    return 0;
}

uint64_t sys_getitimer(uint64_t which)
{
    return real_itimer(which, NULL);
}

uint64_t sys_setitimer(uint64_t which, uint64_t given)
{
    struct real_timer update = { 0 };
    if (given)
        memcpy(&update, me()->exec->scratch, sizeof update);
    if (!timer_valid(update.value) || !timer_valid(update.interval))
        return ERR(EINVAL);
    return real_itimer(which, &update);
}

static void alarm_worker(void *unused)
{
    (void)unused;
    for (;;) {
        adaptive_acquire(&proc_lock);
        uint64_t seq = __atomic_load_n(&timer_seq, __ATOMIC_ACQUIRE);
        uint64_t now = clock_ns(CLOCK_MONOTONIC) / 1000;
        uint64_t next = 0;
        for (struct proc *p = all_procs; p != NULL; p = p->next_all) {
            if (p->state != PROC_LIVE || !p->alarm_deadline)
                continue;
            if (p->alarm_deadline <= now) {
                uint64_t period = p->alarm_interval;
                uint64_t late = now - p->alarm_deadline;
                p->alarm_deadline = period ? now + period - late % period : 0;
                struct proc *parent = NULL;
                bool wake = post_signal(p, SIGALRM, KERNEL_SENDER, &parent);
                finish_post(p, wake, parent);
            }
            if (p->alarm_deadline && (!next || p->alarm_deadline < next))
                next = p->alarm_deadline;
        }
        adaptive_release(&proc_lock);
        uint64_t ticks = next ? (next - now + TICK_US - 1) / TICK_US : 0;
        sleepq_wait(timer_chan(), &timer_seq, seq, ticks, SLEEPQ_UNINTERRUPTIBLE);
    }
}

void proc_send(struct proc *p, uint64_t sig)
{
    struct proc *wp = NULL, *me_p = me()->proc;
    adaptive_acquire(&proc_lock);
    struct sigsender from = { SI_USER, me_p ? (uint32_t)me_p->pid : 0, me_p ? me_p->cred.ruid : 0 };
    bool wake = p->state == PROC_LIVE && post_signal(p, sig, from, &wp);
    finish_post(p, wake, wp);
    adaptive_release(&proc_lock);
}

struct proc *me_proc(void) { return me()->proc; }

static bool may_signal(struct proc *p, struct proc *q, uint64_t sig)
{
    if (!p)
        return false;
    struct credentials *a = &p->cred, *b = &q->cred;
    return p == q || !a->euid || a->ruid == b->ruid || a->ruid == b->suid ||
           a->euid == b->ruid || a->euid == b->suid || (sig == SIGCONT && p->sid == q->sid);
}

/* Under proc_lock: sig to every live group of process group pgid;
 * the channels are woken here, under the lock, as every signal's are
 * (finish_post; a sleep-queue lock ranks below proc:
 * concurrency/LOCKORDER). The count of groups found. */
static uint64_t send_pgrp_locked(uint64_t pgid, uint64_t sig, struct sigsender from)
{
    uint64_t n = 0;
    for (struct proc *q = all_procs; q != NULL; q = q->next_all) {
        if (q->state != PROC_LIVE || q->pgid != pgid)
            continue;
        n++;
        if (sig == 0)
            continue;
        struct proc *wp = NULL;
        bool wake = post_signal(q, sig, from, &wp);
        finish_post(q, wake, wp);
    }
    return n;
}

void proc_send_pgrp(uint64_t pgid, uint64_t sig)
{
    if (pgid == 0)
        return;
    adaptive_acquire(&proc_lock);
    send_pgrp_locked(pgid, sig, KERNEL_SENDER);     /* the terminal's characters */
    adaptive_release(&proc_lock);
}

/* kill(pid, sig): pid > 0 names a group; 0 the caller's process
 * group; -1 every live group but init and the caller's own; less
 * than -1 the process group -pid. ESRCH when nothing matched; 0 is
 * the probe. */
uint64_t sys_kill(uint64_t pid, uint32_t sig)
{
    if (sig > NSIG)
        return ERR(EINVAL);
    int64_t v = (int64_t)(int32_t)pid;
    if (v == INT32_MIN)
        return ERR(ESRCH);
    struct proc *p = me()->proc;
    if (p == NULL)
        return ERR(EPERM);
    adaptive_acquire(&proc_lock);
    struct sigsender from = { SI_USER, (uint32_t)p->pid, p->cred.ruid };
    if (v > 0) {
        struct proc *target = proc_table_find((uint64_t)v);
        if (target == NULL || target->state != PROC_LIVE) {
            adaptive_release(&proc_lock);
            return ERR(ESRCH);
        }
        if (!may_signal(p, target, sig)) {
            adaptive_release(&proc_lock);
            return ERR(EPERM);
        }
        struct proc *wp = NULL;
        bool wake = sig != 0 && post_signal(target, sig, from, &wp);
        finish_post(target, wake, wp);               /* a thread of it blocked in wait4 or vfork leaves */
        adaptive_release(&proc_lock);
        return 0;
    }
    bool matched = false, sent = false;
    uint64_t pgid = v == 0 ? p->pgid : (uint64_t)-v;
    for (struct proc *q = all_procs; q; q = q->next_all) {
        if (q->state != PROC_LIVE || (v == -1 ? q->pid == INIT_PID || q == p : q->pgid != pgid))
            continue;
        matched = true;
        if (!may_signal(p, q, sig))
            continue;
        sent = true;
        if (sig) {
            struct proc *wp = NULL;
            bool wake = post_signal(q, sig, from, &wp);
            finish_post(q, wake, wp);
        }
    }
    adaptive_release(&proc_lock);
    return !matched ? ERR(ESRCH) : sent || v == -1 ? 0 : ERR(EPERM);
}

/* tkill(tid, sig) and tgkill(tgid, tid, sig): a signal to one thread,
 * found by its user id among the live groups under proc_lock (tgid
 * must be its group's pid when given). sig 0 is a probe. SIGKILL is
 * fatal to the group as kill's is; another signal joins the thread's
 * own pending set, taken before the group's, and the thread is kicked
 * out of a wait it is in. */
static uint64_t kill_thread(uint64_t tgid, int32_t tid, uint32_t sig)
{
    if (sig > NSIG || tid <= 0)
        return ERR(EINVAL);
    adaptive_acquire(&proc_lock);
    struct thread *t = THREAD_NONE;
    struct proc *g = NULL;
    for (struct proc *q = all_procs; q != NULL && t == THREAD_NONE; q = q->next_all) {
        if (q->state != PROC_LIVE || (tgid != 0 && q->pid != tgid))
            continue;
        for (struct thread *u = q->threads; u != THREAD_NONE; u = u->group_next)
            if (u->utid == (uint64_t)tid) {
                t = u;
                g = q;
                break;
            }
    }
    if (t == THREAD_NONE) {
        adaptive_release(&proc_lock);
        return ERR(ESRCH);
    }
    if (!may_signal(me()->proc, g, sig)) {
        adaptive_release(&proc_lock);
        return ERR(EPERM);
    }
    if (sig == 0 || init_drops(g, t, sig)) {
        adaptive_release(&proc_lock);
        return 0;                                    /* a probe, or dropped as it is sent */
    }
    if (sig == SIGKILL) {
        if (g->pending == 0)
            g->pending = sig;
        kick_threads(g, 0);
    } else {
        struct proc *me_p = me()->proc;
        sig_post_thread(t, sig, me_p != NULL ? (uint32_t)me_p->pid : 0);   /* si_code SI_TKILL */
        if ((t->sigmask & (UINT64_C(1) << (sig - 1))) == 0)
            sleepq_kick(t, SLEEPQ_INTR);
    }
    chan_wake(g);
    adaptive_release(&proc_lock);
    return 0;
}

uint64_t sys_tkill(int32_t tid, uint32_t sig) { return kill_thread(0, tid, sig); }

bool proc_thread_live(uint64_t tid)
{
    bool found = false;
    adaptive_acquire(&proc_lock);
    for (struct proc *q = all_procs; q != NULL && !found; q = q->next_all) {
        if (q->state != PROC_LIVE)
            continue;
        for (struct thread *u = q->threads; u != THREAD_NONE; u = u->group_next)
            if (u->utid == tid) {
                found = true;
                break;
            }
    }
    adaptive_release(&proc_lock);
    return found;
}

uint64_t sys_tgkill(int32_t tgid, int32_t tid, uint32_t sig)
{
    if (tgid <= 0)
        return ERR(EINVAL);
    return kill_thread(tgid, tid, sig);
}

/* --- Process groups and sessions (proc/INVARIANTS.md) --------------- */

/* Under proc_lock: a live or zombie group with the pid, or NULL. */
static struct proc *find_any(uint64_t pid)
{
    return proc_table_find(pid);                     /* the table holds both until a wait4 */
}

/* setpgid(pid, pgid): the caller (pid 0) or a child of the caller
 * that has not exec'd joins process group pgid (0: its own pid),
 * which must exist in its session unless it is its own; a session
 * leader cannot move. ESRCH, EPERM, EACCES, EINVAL as on Linux. */
uint64_t sys_setpgid(int32_t pid, int32_t group)
{
    struct proc *p = me()->proc;
    if (p == NULL)
        return ERR(EPERM);
    if (group == 0)
        group = pid;
    if (group < 0)
        return ERR(EINVAL);
    adaptive_acquire(&proc_lock);
    struct proc *target = pid == 0 ? p : proc_table_find(pid);
    if (target == NULL || target->state != PROC_LIVE || (target != p && target->parent != p)) {
        adaptive_release(&proc_lock);
        return ERR(ESRCH);
    }
    uint64_t pgid = group == 0 ? target->pid : (uint64_t)group;
    uint64_t r = 0;
    if (target != p && target->sid != p->sid)
        r = ERR(EPERM);
    else if (target != p && target->did_exec)
        r = ERR(EACCES);
    else if (target->sid == target->pid)
        r = ERR(EPERM);                              /* a session leader stays in its group */
    else if (pgid != target->pid) {
        bool exists = false;
        for (struct proc *q = all_procs; q != NULL && !exists; q = q->next_all)
            exists = q->pgid == pgid && q->sid == target->sid;
        if (!exists)
            r = ERR(EPERM);
    }
    if (r == 0)
        target->pgid = pgid;
    adaptive_release(&proc_lock);
    return r;
}

uint64_t sys_getpgid(int32_t pid)
{
    struct proc *p = me()->proc;
    if (p == NULL)
        return 0;
    adaptive_acquire(&proc_lock);
    struct proc *target = pid == 0 ? p : find_any(pid);
    uint64_t r = target != NULL ? target->pgid : ERR(ESRCH);
    adaptive_release(&proc_lock);
    return r;
}

uint64_t sys_getsid(int32_t pid)
{
    struct proc *p = me()->proc;
    if (p == NULL)
        return 0;
    adaptive_acquire(&proc_lock);
    struct proc *target = pid == 0 ? p : find_any(pid);
    uint64_t r = target != NULL ? target->sid : ERR(ESRCH);
    adaptive_release(&proc_lock);
    return r;
}

/* setsid: the caller, not a process group leader, starts a session
 * and a process group of its own, both named by its pid, with no
 * controlling terminal. EPERM when a group with its pid exists. */
uint64_t sys_setsid(void)
{
    struct proc *p = me()->proc;
    if (p == NULL)
        return ERR(EPERM);
    adaptive_acquire(&proc_lock);
    for (struct proc *q = all_procs; q != NULL; q = q->next_all)
        if (q->pgid == p->pid) {
            adaptive_release(&proc_lock);
            return ERR(EPERM);
        }
    p->pgid = p->sid = p->pid;
    p->ctty = NULL;
    adaptive_release(&proc_lock);
    return p->pid;
}

/* --- Stopping and continuing (proc/signal.c calls these) ------------ */

/* The current thread took stop signal sig by its default: the group
 * stops, unless it is leaving or already stopped. Every thread is
 * kicked out of its wait to park (proc_park_stopped); the parent is
 * told. No lock held. */
void proc_stop_group(struct proc *p, uint64_t sig)
{
    adaptive_acquire(&proc_lock);
    if (p->stopped == 0 && !group_leaving(p)) {
        p->stopped = sig;
        p->stop_report = W_STOPPED(sig);
        kick_threads(p, 0);
        notify_parent(p, true);
        if (p->parent != NULL)
            chan_wake(p->parent);
    }
    adaptive_release(&proc_lock);
}

/* Block while the group is stopped: on its channel, which SIGCONT's
 * sender and a fatal signal's wake; uninterruptibly, since the
 * signals that would interrupt it are the ones waiting for the
 * continue. The caller re-examines the group afterwards. */
void proc_park_stopped(struct proc *p)
{
    for (;;) {
        adaptive_acquire(&proc_lock);
        bool go = p->stopped == 0 || group_leaving(p);
        uint64_t seq = p->wake_seq;
        adaptive_release(&proc_lock);
        if (go)
            return;
        chan_block(p, seq, SLEEPQ_UNINTERRUPTIBLE);
    }
}

bool proc_pgrp_orphaned(struct proc *p)
{
    adaptive_acquire(&proc_lock);
    bool o = pgrp_orphaned_locked(p->pgid, NULL);
    adaptive_release(&proc_lock);
    return o;
}

bool proc_is_stopped(struct proc *p)
{
    return __atomic_load_n(&p->stopped, __ATOMIC_ACQUIRE) != 0;
}

/* --- The controlling terminal ------------------------------------------ */

/* Under proc_lock: the terminal's session ends. SIGHUP and SIGCONT
 * to the foreground group; every group of the session loses the
 * terminal; the terminal is free for another session. */
static void hangup_locked(struct tty *tty)
{
    if (tty->pgrp != 0) {
        send_pgrp_locked(tty->pgrp, SIGHUP, KERNEL_SENDER);
        send_pgrp_locked(tty->pgrp, SIGCONT, KERNEL_SENDER);
    }
    for (struct proc *q = all_procs; q != NULL; q = q->next_all)
        if (q->ctty == tty)
            q->ctty = NULL;
    tty->session = 0;
    tty->pgrp = 0;
}

void proc_tty_hangup_locked(struct tty *tty)
{
    __atomic_store_n(&tty->hungup, true, __ATOMIC_RELEASE);
    hangup_locked(tty);
}

/* Under proc_lock: is tty the caller's controlling terminal? */
static bool is_ctty(struct proc *p, struct tty *tty)
{
    return p->ctty == tty && tty->session == p->sid;
}

uint64_t proc_tty_check(struct tty *tty, uint64_t sig)
{
    struct thread *t = me();
    struct proc *p = t->proc;
    if (p == NULL)
        return 0;
    adaptive_acquire(&proc_lock);
    if (!is_ctty(p, tty) || tty->pgrp == p->pgid) {
        adaptive_release(&proc_lock);
        return 0;                                    /* not ours, or we are the foreground: go ahead */
    }
    uint64_t r;
    if ((t->sigmask & SIGBIT(sig)) != 0 || proc_signal_ignored(p, sig)) {
        r = sig == SIGTTIN ? ERR(EIO) : 0;           /* the signal would not stop us: a read is refused,
                                                        a write or a change goes ahead, as on Linux */
    } else if (pgrp_orphaned_locked(p->pgid, NULL)) {
        r = ERR(EIO);                                /* an orphaned group is not stopped: refused */
    } else {
        /* the background group stops; the call restarts after */
        send_pgrp_locked(p->pgid, sig, KERNEL_SENDER);
        r = ERR(ERESTARTSYS);
    }
    adaptive_release(&proc_lock);
    return r;
}

uint64_t proc_tty_ioctl(struct tty *tty, uint64_t req, uint64_t arg, void *buf)
{
    struct proc *p = me()->proc;
    if (p == NULL)
        return ERR(ENOTTY);
    uint32_t g = 0;
    uint64_t r = 0;
    if (req == TIOCSPGRP) {
        r = proc_tty_check(tty, SIGTTOU);            /* a background caller is stopped first, as on Linux */
        if (r == ERR(EIO))
            return ERR(ENOTTY);
        if (r != 0)
            return r;
        memcpy(&g, buf, sizeof g);
    }
    adaptive_acquire(&proc_lock);
    switch (req) {
    case TIOCGPGRP:
        if (!is_ctty(p, tty)) {
            r = ERR(ENOTTY);
            break;
        }
        g = (uint32_t)tty->pgrp;
        memcpy(buf, &g, sizeof g);
        break;
    case TIOCGSID:
        if (!is_ctty(p, tty)) {
            r = ERR(ENOTTY);
            break;
        }
        g = (uint32_t)tty->session;
        memcpy(buf, &g, sizeof g);
        break;
    case TIOCSPGRP: {
        if (!is_ctty(p, tty)) {
            r = ERR(ENOTTY);
            break;
        }
        if ((int32_t)g < 0) {
            r = ERR(EINVAL);
            break;
        }
        bool exists = false, ours = false;
        for (struct proc *q = all_procs; q != NULL && !ours; q = q->next_all)
            if (q->pgid == g) {
                exists = true;
                ours = q->sid == p->sid;
            }
        if (!ours) {
            r = exists ? ERR(EPERM) : ERR(ESRCH);    /* the group must be one of this session's */
            break;
        }
        tty->pgrp = g;
        break;
    }
    case TIOCSCTTY:
        if (tty->hungup) {
            r = ERR(EIO);
            break;
        }
        if (p->sid == p->pid && tty->session == p->sid)
            break;                                   /* already ours */
        if (p->sid != p->pid || p->ctty != NULL) {
            r = ERR(EPERM);                          /* a session leader with no terminal yet */
            break;
        }
        if (tty->session != 0) {
            if (arg != 1) {
                r = ERR(EPERM);                      /* another session's, unless told to steal it */
                break;
            }
            for (struct proc *q = all_procs; q != NULL; q = q->next_all)
                if (q->ctty == tty)
                    q->ctty = NULL;
        }
        tty->session = p->sid;
        tty->pgrp = p->pgid;
        p->ctty = tty;
        break;
    case TIOCNOTTY:
        if (p->ctty != tty) {
            r = ERR(ENOTTY);
            break;
        }
        if (p->sid == p->pid)
            hangup_locked(tty);                      /* the leader gives it up: the session's is over */
        else
            p->ctty = NULL;
        break;
    default:
        r = ERR(ENOTTY);
    }
    adaptive_release(&proc_lock);
    return r;
}

/* --- init ----------------------------------------------------------- */

static const char *init_name;

/* init's first thread: the console on descriptors 0, 1 and 2, as
 * Linux's kernel opens /dev/console for its init, then the image. */
static void init_main(void *arg)
{
    (void)arg;
    struct proc *p = me()->proc;
    struct vnode *cons = NULL;
    uint64_t r = vfs_lookup(NULL, "/dev/console", true, &cons);
    if (IS_ERR(r))
        panic("init: no /dev/console in the initramfs: %lu", (uint64_t)-r);
    for (unsigned fd = 0; fd < 3; fd++) {
        struct file *f = NULL;
        r = file_open_vnode(cons, fd == 0 ? O_RDONLY : O_WRONLY, &f);
        if (IS_ERR(r) || fd_install(p->files, f, false, fd) != fd)
            panic("init: could not open the console as descriptor %u", fd);
    }
    vnode_put(cons);
    _Alignas(16) struct trap_frame f;
    r = exec_image_kernel(init_name, &f);
    if (r != 0)
        panic("init: exec of %s failed: %lu", init_name, (uint64_t)-r);
    user_return_to(&f);
}

void proc_start_init(const char *name)
{
    thread_create("alarm", alarm_worker, NULL, USER_THREAD_PRIO);
    init_name = name;
    struct space *S = space_create();
    struct mm *m = S != NULL ? mm_new(S, NULL) : NULL;
    if (m == NULL)
        panic("init: no space");
    struct vnode *root = vfs_root();
    struct fscontext *fs = fscontext_new(root);
    vnode_put(root);
    struct fdtable *files = fdtable_new();
    if (fs == NULL || files == NULL)
        panic("init: no memory for its files");
    struct proc *p = proc_new(NULL, m, files, fs, false);
    if (p == NULL || p->pid != INIT_PID)
        panic("init: could not make pid %u", INIT_PID);
    adaptive_acquire(&proc_lock);                    /* made and listed in one section, as clone's */
    struct thread *t = thread_create_proc("init", p, S, p->pid, init_main, USER_THREAD_PRIO);
    proc_tree_thread_join(p, t);
    adaptive_release(&proc_lock);
}
