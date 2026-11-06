/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Processes; proc/proc.h. Trusted; axiom entry in
 * arch/x86_64/INVARIANTS.md is not needed (no asm, no hardware) but
 * the guarantees are proc/INVARIANTS.md's and are argued there.
 *
 * Locking. proc_lock guards every group's fields but the wait
 * channel's; it is never held across a block and nothing is taken
 * under it. A group's wait channel is a sleep-queue lock hashed from
 * the group (scheduler/sleepq.h): a waiter takes it, consumes the
 * permit if one is there, else enrols itself and blocks holding it
 * (the thread switched to publishes BLOCKED and serves it: PLAN.md,
 * "Blocking across CPUs"); a waker takes it, wakes every enrolled
 * thread or leaves the permit. The condition itself is re-tested
 * under proc_lock after every wake. So a wake between a waiter's
 * test and its block is never lost.
 *
 * Exit. A thread leaves its group under proc_lock; the last one out
 * fixes the status, makes the group a zombie, moves its children to
 * init (or frees them when init is gone: they are reaped by nobody),
 * then, the lock released, drops the group's space reference and
 * wakes the parent's channel, and calls thread_exit. The zombie is
 * freed by the wait4 that collects it. Group exit (exit_group, a
 * fatal signal, an exec by another thread) is a flag each thread of
 * the group sees at its next return to ring 3 (proc_return_to_user)
 * or when its wait returns, and leaves by the same path. */
#include <stddef.h>
#include "proc/proc.h"
#include "syscall/syscall.h"
#include "syscall/dispatch_prims.h"
#include "threads/thread.h"
#include "threads/thread_prims.h"
#include "scheduler/ccb.h"
#include "scheduler/sched.h"
#include "scheduler/sleepq.h"
#include "concurrency/adaptive.h"
#include "concurrency/corelock.h"
#include "arch/x86_64/hal/intr.h"
#include "arch/x86_64/hal/trap.h"
#include "arch/x86_64/hal/user.h"
#include "memory_management/slab_alloc/slab.h"
#include "vm/space.h"
#include "devices/console/console.h"
#include "lib/string.h"
#include "lib/panic.h"

#define SIGSEGV 11
#define INIT_PID 1
#define USER_THREAD_PRIO 1

struct adaptive proc_lock = ADAPTIVE_INIT;           /* class proc, concurrency/LOCKORDER */
static struct proc *all_procs;                       /* under proc_lock */
static struct proc *init_proc;                       /* pid 1 while it lives, under proc_lock */
static uint64_t next_pid;

static struct thread *me(void) { return this_ccb()->current; }

struct proc *proc_current(void)
{
    return me()->proc;
}

/* --- The wait channel --------------------------------------------- */

static uint64_t proc_chan(struct proc *p)
{
    return ((uint64_t)p >> 6) % NSLEEPQ + 1;
}

/* Block on p's channel unless a permit is waiting. The caller has
 * tested its condition under proc_lock and released it; a waker that
 * ran in between left the permit. Returns with no lock held. */
static void chan_block(struct proc *p)
{
    uint64_t ch = proc_chan(p);
    struct thread *t = me();
    corelock_acquire(SQ_LOCK(ch));                   /* preemption off */
    if (p->wake_pending) {
        p->wake_pending = 0;
        corelock_release(SQ_LOCK(ch));
        return;
    }
    t->chan_next = p->waiters;
    p->waiters = t;
    __atomic_store_n(&this_ccb()->block_lock, ch, __ATOMIC_RELEASE);
    bool was = intr_disable();
    schedule(SCHED_BLOCK);                           /* the lock is served after BLOCKED is published */
    intr_set(was);
}

/* Wake every thread blocked on p's channel, or leave the permit. */
static void chan_wake(struct proc *p)
{
    uint64_t ch = proc_chan(p);
    corelock_acquire(SQ_LOCK(ch));
    struct thread *t = p->waiters;
    p->waiters = THREAD_NONE;
    if (t == THREAD_NONE)
        p->wake_pending = 1;
    while (t != THREAD_NONE) {
        struct thread *n = t->chan_next;
        t->chan_next = THREAD_NONE;
        sched_wake(t);                               /* BLOCKED: it switched holding this lock */
        t = n;
    }
    corelock_release(SQ_LOCK(ch));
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

static struct proc *proc_new(struct proc *parent, struct space *S)
{
    struct proc *p = kmalloc(sizeof *p);
    if (p == NULL)
        return NULL;
    memset(p, 0, sizeof *p);
    p->state = PROC_LIVE;
    p->nthreads = 1;
    p->space = S;
    adaptive_acquire(&proc_lock);
    p->sig = sig_table_new(parent != NULL ? parent->sig : NULL);
    if (p->sig == NULL) {
        adaptive_release(&proc_lock);
        kfree(p);
        return NULL;
    }
    if (parent != NULL) {                            /* the user half's bookkeeping goes with the space */
        p->brk_start = parent->brk_start;
        p->brk = parent->brk;
        p->mmap_next = parent->mmap_next;
        p->mmap_pages = parent->mmap_pages;
    }
    p->pid = ++next_pid;
    p->parent = parent;
    if (parent != NULL) {
        p->sibling = parent->children;
        parent->children = p;
    }
    p->next_all = all_procs;
    all_procs = p;
    if (p->pid == INIT_PID)
        init_proc = p;
    adaptive_release(&proc_lock);
    return p;
}

/* Unlink a group from its parent's children; proc_lock held. */
static void unlink_child(struct proc *parent, struct proc *z)
{
    struct proc **pp = &parent->children;
    while (*pp != z) {
        if (*pp == NULL)
            panic("proc: pid %lu is not a child of pid %lu", z->pid, parent->pid);
        pp = &(*pp)->sibling;
    }
    *pp = z->sibling;
}

/* Unlink from the table of all groups; proc_lock held. */
static void unlink_all(struct proc *z)
{
    struct proc **pp = &all_procs;
    while (*pp != z) {
        if (*pp == NULL)
            panic("proc: pid %lu is not in the table", z->pid);
        pp = &(*pp)->next_all;
    }
    *pp = z->next_all;
}

static struct proc *find_pid(uint64_t pid)
{
    for (struct proc *p = all_procs; p != NULL; p = p->next_all)
        if (p->pid == pid)
            return p;
    return NULL;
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
        t->clear_child_tid = 0;
    }
    adaptive_acquire(&proc_lock);
    bool last = --p->nthreads == 0;
    struct proc *parent = NULL;
    struct space *S = NULL;
    bool wake_exec = p->exec_pending != 0 && !last;
    if (last) {
        p->state = PROC_ZOMBIE;
        if (p->pending != 0)
            p->exit_status = W_SIGNALED(p->pending);
        else if (p->group_exit)
            p->exit_status = W_EXITCODE(p->group_exit_code);
        else
            p->exit_status = W_EXITCODE(code);
        /* The children go to init, or, when init is gone, vanish. */
        struct proc *c = p->children;
        p->children = NULL;
        while (c != NULL) {
            struct proc *n = c->sibling;
            if (init_proc != NULL && init_proc != p) {
                c->parent = init_proc;
                c->sibling = init_proc->children;
                init_proc->children = c;
            } else {
                c->parent = NULL;
                if (c->state == PROC_ZOMBIE) {
                    unlink_all(c);
                    proc_free(c);                        /* slab: thread context, lock order proc > slab */
                }
            }
            c = n;
        }
        S = p->space;
        p->space = NULL;
        parent = p->parent;
        if (parent != NULL && !proc_signal_ignored(parent, SIGCHLD))
            parent->sigpending |= UINT64_C(1) << (SIGCHLD - 1);
        if (p == init_proc)
            init_proc = NULL;
        if (parent == NULL) {
            unlink_all(p);                           /* nobody waits: freed below */
        }
        p->vfork_done = 1;
    }
    adaptive_release(&proc_lock);
    if (last) {
        space_put(S);                                /* evicts this CPU's lazy root; we stay in the kernel */
        if (parent != NULL) {
            chan_wake(parent);
        } else {
            printk("proc: pid %lu exited with status %lx and no parent\n", p->pid, p->exit_status);
            proc_free(p);
        }
    } else if (wake_exec) {
        chan_wake(p);                                /* the exec'ing thread waits on the group's channel */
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
    adaptive_release(&proc_lock);
    chan_wake(p);
    proc_thread_exit(0);
}

/* --- clone ---------------------------------------------------------- */

static uint64_t do_clone(uint64_t flags, uint64_t stack, uint64_t tls)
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

    struct space *S;
    struct proc *child_proc;
    if (thread) {
        S = p->space;
        child_proc = p;
    } else {
        if (share_vm) {
            S = space_get(p->space);
        } else {
            S = space_fork(p->space);                /* an eager copy until copy-on-write (PLAN.md, item 9) */
            if (S == NULL)
                return ERR(ENOMEM);
        }
        child_proc = proc_new(p, S);
        if (child_proc == NULL) {
            space_put(S);
            return ERR(ENOMEM);
        }
    }
    _Alignas(16) struct trap_frame f = *user_frame(t);
    f.rax = 0;
    if (stack != 0)
        f.rsp = stack;
    struct thread *c;
    uint64_t id = thread ? 0 : child_proc->pid;      /* a group's first thread has its pid */
    if (thread) {
        adaptive_acquire(&proc_lock);
        p->nthreads++;
        id = ++next_pid;                             /* a thread's id is from the pids' counter, as on Linux */
        adaptive_release(&proc_lock);
    }
    struct user_init u = {
        .utid = id, .fs_base = (flags & CLONE_SETTLS) ? tls : t->fs_base, .sigmask = t->sigmask,
        /* the alternate stack goes with a copy of the memory it is in, not with a thread sharing it */
        .alt_sp = share_vm ? 0 : t->alt_sp, .alt_size = share_vm ? 0 : t->alt_size,
    };
    c = thread_create_user_frame(thread ? "thread" : "proc", child_proc, S, &f,
                                 t->fpu,                     /* saved on this entry: the parent's registers */
                                 &u, USER_THREAD_PRIO);
    (void)c;
    uint64_t result = id;
    if (flags & CLONE_VFORK) {
        for (;;) {
            adaptive_acquire(&proc_lock);
            bool done = child_proc->vfork_done != 0 || group_leaving(p);
            adaptive_release(&proc_lock);
            if (done)
                break;
            chan_block(p);                           /* the child wakes its parent's channel */
        }
    }
    return result;
}

uint64_t sys_clone(uint64_t flags, uint64_t stack, uint64_t ptid, uint64_t ctid, uint64_t tls)
{
    if (ptid != 0 || ctid != 0)
        return ERR(EINVAL);                          /* the *_SETTID writes wait for futexes (item 12) */
    if ((flags & CLONE_SETTLS) && tls >= USER_TOP)
        return ERR(EPERM);
    return do_clone(flags, stack, tls);
}

uint64_t sys_fork(void)
{
    return do_clone(SIGCHLD, 0, 0);
}

uint64_t sys_vfork(void)
{
    return do_clone(CLONE_VM | CLONE_VFORK | SIGCHLD, 0, 0);
}

void proc_vfork_release(struct proc *p)
{
    adaptive_acquire(&proc_lock);
    p->vfork_done = 1;
    struct proc *parent = p->parent;
    adaptive_release(&proc_lock);
    if (parent != NULL)
        chan_wake(parent);
}

void proc_exec_sole_thread(struct proc *p)
{
    for (;;) {
        adaptive_acquire(&proc_lock);
        if (p->nthreads == 1) {
            p->exec_pending = 0;
            adaptive_release(&proc_lock);
            return;
        }
        p->exec_pending = 1;                         /* the others leave at their next return to ring 3 */
        adaptive_release(&proc_lock);
        chan_wake(p);                                /* any of them blocked in a wait sees it */
        chan_block(p);                               /* each leaver wakes this channel */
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

uint64_t sys_wait4(uint64_t pid, uint64_t options, uint64_t rusage, uint64_t *st)
{
    struct proc *p = me()->proc;
    if (p == NULL)
        return ERR(ECHILD);
    if (rusage != 0)
        return ERR(EINVAL);                          /* no accounting yet */
    if (options & ~(uint64_t)WNOHANG)
        return ERR(EINVAL);
    int64_t want = (int64_t)pid;
    for (;;) {
        adaptive_acquire(&proc_lock);
        bool found = false;
        struct proc *z = NULL;
        for (struct proc *c = p->children; c != NULL; c = c->sibling) {
            if (want != -1 && (uint64_t)want != c->pid)
                continue;
            found = true;
            if (c->state == PROC_ZOMBIE) {
                z = c;
                break;
            }
        }
        if (z != NULL) {
            unlink_child(p, z);
            unlink_all(z);
            uint64_t zpid = z->pid, status = z->exit_status;
            adaptive_release(&proc_lock);
            proc_free(z);
            *st = status;
            return zpid;
        }
        adaptive_release(&proc_lock);
        if (!found)
            return ERR(ECHILD);
        if (options & WNOHANG)
            return 0;
        if (proc_signal_ready())
            return ERR(EINTR);                       /* a signal to take, or the group leaving */
        chan_block(p);
    }
}

uint64_t sys_kill(uint64_t pid, uint64_t sig)
{
    if (sig > NSIG)
        return ERR(EINVAL);
    adaptive_acquire(&proc_lock);
    struct proc *target = find_pid(pid);
    if (target == NULL || target->state != PROC_LIVE) {
        adaptive_release(&proc_lock);
        return ERR(ESRCH);
    }
    if (sig == 0) {                                  /* the probe: the group exists */
        adaptive_release(&proc_lock);
        return 0;
    }
    if (proc_signal_ignored(target, sig)) {          /* dropped as it is sent */
        adaptive_release(&proc_lock);
        return 0;
    }
    if (sig == SIGKILL) {
        if (target->pending == 0)
            target->pending = sig;                   /* fatal now: it cannot be caught or blocked */
    } else {
        target->sigpending |= UINT64_C(1) << (sig - 1);   /* taken by a thread that does not block it */
    }
    adaptive_release(&proc_lock);
    chan_wake(target);                               /* a thread of it blocked in wait4 or vfork leaves */
    return 0;
}

/* --- init ----------------------------------------------------------- */

static const char *init_name;

static void init_main(void *arg)
{
    (void)arg;
    _Alignas(16) struct trap_frame f;
    uint64_t r = exec_image_kernel(init_name, &f);
    if (r != 0)
        panic("init: exec of %s failed: %lu", init_name, (uint64_t)-r);
    user_return_to(&f);
}

void proc_start_init(const char *name)
{
    init_name = name;
    struct space *S = space_create();
    if (S == NULL)
        panic("init: no space");
    struct proc *p = proc_new(NULL, S);
    if (p == NULL || p->pid != INIT_PID)
        panic("init: could not make pid %u", INIT_PID);
    thread_create_proc("init", p, S, p->pid, init_main, USER_THREAD_PRIO);
}
