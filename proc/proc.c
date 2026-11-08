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
#include "files/vfs.h"
#include "files/fd.h"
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

/* Under proc_lock: t joins p's list; t leaves it. */
static void thread_join_group(struct proc *p, struct thread *t)
{
    t->group_next = p->threads;
    p->threads = t;
}

static void thread_leave_group(struct proc *p, struct thread *t)
{
    for (struct thread **pp = &p->threads; *pp != THREAD_NONE; pp = &(*pp)->group_next) {
        if (*pp == t) {
            *pp = t->group_next;
            t->group_next = THREAD_NONE;
            return;
        }
    }
}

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
    kfree(p->reserve);
    kfree(p->sig);
    kfree(p);
}

/* A new group over space S with the descriptor table and filesystem
 * context given (their references become the group's). */
static struct proc *proc_new(struct proc *parent, struct space *S, struct fdtable *files,
                             struct fscontext *fs)
{
    struct proc *p = kmalloc(sizeof *p);
    if (p == NULL)
        return NULL;
    memset(p, 0, sizeof *p);
    p->state = PROC_LIVE;
    p->nthreads = 1;
    p->space = S;
    p->files = files;
    p->fs = fs;
    adaptive_acquire(&proc_lock);
    p->sig = sig_table_new(parent != NULL ? parent->sig : NULL);
    p->reserve = kmalloc(USER_RESERVE_MAX * sizeof *p->reserve);
    if (p->sig == NULL || p->reserve == NULL) {
        adaptive_release(&proc_lock);
        kfree(p->reserve);
        kfree(p->sig);
        kfree(p);
        return NULL;
    }
    p->mm_lock = (struct adaptive)ADAPTIVE_INIT;
    if (parent != NULL) {                            /* the user half's bookkeeping goes with the space */
        p->brk_start = parent->brk_start;
        p->brk = parent->brk;
        p->mmap_next = parent->mmap_next;
        p->mmap_pages = parent->mmap_pages;
        p->nreserve = parent->nreserve;
        memcpy(p->reserve, parent->reserve, parent->nreserve * sizeof *p->reserve);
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
        sleepq_wake((struct wchan){ (uint64_t)p->space, t->clear_child_tid }, 1);   /* the futex's key (sys.c) */
        t->clear_child_tid = 0;
    }
    adaptive_acquire(&proc_lock);
    bool last = --p->nthreads == 0;
    thread_leave_group(p, t);
    struct proc *parent = NULL;
    struct space *S = NULL;
    struct fdtable *files = NULL;
    struct fscontext *fs = NULL;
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
        files = p->files;
        fs = p->fs;
        p->files = NULL;
        p->fs = NULL;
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
        fdtable_put(files);                          /* the last share closes every descriptor */
        fscontext_put(fs);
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
    kick_threads(p, 0);
    adaptive_release(&proc_lock);
    chan_wake(p);
    proc_thread_exit(0);
}

/* --- clone ---------------------------------------------------------- */

static uint64_t do_clone(uint64_t flags, uint64_t stack, uint64_t tls, uint64_t ctid)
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
        /* The other shareable resources: shared or copied by flag
         * (proc/INVARIANTS.md; files/fd.h), before proc_lock is taken. */
        struct fdtable *files = (flags & CLONE_FILES) ? fdtable_get(p->files) : fdtable_copy(p->files);
        struct fscontext *fs = (flags & CLONE_FS) ? fscontext_get(p->fs) : fscontext_copy(p->fs);
        if (files == NULL || fs == NULL) {
            if (files != NULL)
                fdtable_put(files);
            if (fs != NULL)
                fscontext_put(fs);
            space_put(S);
            return ERR(ENOMEM);
        }
        child_proc = proc_new(p, S, files, fs);
        if (child_proc == NULL) {
            fdtable_put(files);
            fscontext_put(fs);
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
        .clear_child_tid = (flags & CLONE_CHILD_CLEARTID) ? ctid : 0,   /* checked by the dispatcher */
    };
    c = thread_create_user_frame(thread ? "thread" : "proc", child_proc, S, &f,
                                 t->fpu,                     /* saved on this entry: the parent's registers */
                                 &u, USER_THREAD_PRIO);
    adaptive_acquire(&proc_lock);
    thread_join_group(child_proc, c);                /* listed before clone returns its id */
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
    }
    return result;
}

/* clone, with the two user pointers the dispatcher checked: ptid is
 * written after the call by clone_settid when CLONE_PARENT_SETTID
 * was set (the flag is remembered in the thread), ctid is the
 * child's word for the clear and futex wake at its exit when
 * CLONE_CHILD_CLEARTID was set. CLONE_CHILD_SETTID is not honoured
 * (musl does not ask; syscall/ABI.md). */
uint64_t sys_clone(uint64_t flags, uint64_t stack, uint64_t ptid, uint64_t ctid, uint64_t tls)
{
    (void)ptid;
    if ((flags & CLONE_SETTLS) && tls >= USER_TOP)
        return ERR(EPERM);
    me()->settid = (flags & CLONE_PARENT_SETTID) != 0;
    return do_clone(flags, stack, tls, ctid);
}

uint64_t clone_settid(uint64_t p, uint64_t tid)
{
    struct thread *t = me();
    if (!t->settid)
        return 0;
    t->settid = 0;
    return copy_out_word(p, tid);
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
        kick_threads(p, 0);
        uint64_t seq = p->wake_seq;
        adaptive_release(&proc_lock);
        chan_wake(p);                                /* any of them blocked in a wait sees it */
        chan_block(p, seq + 1, SLEEPQ_UNINTERRUPTIBLE);   /* each leaver wakes this channel */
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
        uint64_t seq = p->wake_seq;
        adaptive_release(&proc_lock);
        if (!found)
            return ERR(ECHILD);
        if (options & WNOHANG)
            return 0;
        if (proc_signal_ready())
            return ERR(EINTR);                       /* a signal to take, or the group leaving */
        chan_block(p, seq, 0);
    }
}

/* Post sig to target; proc_lock held. True when something was posted
 * and the target's channel is to be woken after the release. */
static bool post_signal(struct proc *target, uint64_t sig)
{
    if (proc_signal_ignored(target, sig))            /* dropped as it is sent */
        return false;
    if (sig == SIGKILL) {
        if (target->pending == 0)
            target->pending = sig;                   /* fatal now: it cannot be caught or blocked */
        kick_threads(target, 0);
    } else {
        target->sigpending |= UINT64_C(1) << (sig - 1);   /* taken by a thread that does not block it */
        kick_threads(target, sig);
    }
    return true;
}

void proc_send(struct proc *p, uint64_t sig)
{
    adaptive_acquire(&proc_lock);
    bool wake = p->state == PROC_LIVE && post_signal(p, sig);
    adaptive_release(&proc_lock);
    if (wake)
        chan_wake(p);
}

struct proc *me_proc(void) { return me()->proc; }

void proc_send_pid(uint64_t pid, uint64_t sig)
{
    adaptive_acquire(&proc_lock);
    struct proc *target = find_pid(pid);
    bool wake = target != NULL && target->state == PROC_LIVE && post_signal(target, sig);
    adaptive_release(&proc_lock);
    if (wake)
        chan_wake(target);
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
    bool wake = post_signal(target, sig);
    adaptive_release(&proc_lock);
    if (wake)
        chan_wake(target);                           /* a thread of it blocked in wait4 or vfork leaves */
    return 0;
}

/* tkill(tid, sig) and tgkill(tgid, tid, sig): a signal to one thread,
 * found by its user id among the live groups under proc_lock (tgid
 * must be its group's pid when given). sig 0 is a probe. SIGKILL is
 * fatal to the group as kill's is; another signal joins the thread's
 * own pending set, taken before the group's, and the thread is kicked
 * out of a wait it is in. */
static uint64_t kill_thread(uint64_t tgid, uint64_t tid, uint64_t sig)
{
    if (sig > NSIG || tid == 0 || tid > (uint64_t)INT32_MAX)
        return ERR(EINVAL);
    adaptive_acquire(&proc_lock);
    struct thread *t = THREAD_NONE;
    struct proc *g = NULL;
    for (struct proc *q = all_procs; q != NULL && t == THREAD_NONE; q = q->next_all) {
        if (q->state != PROC_LIVE || (tgid != 0 && q->pid != tgid))
            continue;
        for (struct thread *u = q->threads; u != THREAD_NONE; u = u->group_next)
            if (u->utid == tid) {
                t = u;
                g = q;
                break;
            }
    }
    if (t == THREAD_NONE) {
        adaptive_release(&proc_lock);
        return ERR(ESRCH);
    }
    if (sig == 0) {
        adaptive_release(&proc_lock);
        return 0;
    }
    if (sig == SIGKILL) {
        if (g->pending == 0)
            g->pending = sig;
        kick_threads(g, 0);
    } else {
        t->sigpending |= UINT64_C(1) << (sig - 1);
        if ((t->sigmask & (UINT64_C(1) << (sig - 1))) == 0)
            sleepq_kick(t, SLEEPQ_INTR);
    }
    adaptive_release(&proc_lock);
    chan_wake(g);
    return 0;
}

uint64_t sys_tkill(uint64_t tid, uint64_t sig) { return kill_thread(0, tid, sig); }

uint64_t sys_tgkill(uint64_t tgid, uint64_t tid, uint64_t sig)
{
    if (tgid == 0 || tgid > (uint64_t)INT32_MAX)
        return ERR(EINVAL);
    return kill_thread(tgid, tid, sig);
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
    uint64_t r = vfs_lookup(NULL, "/dev/console", &cons);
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
    init_name = name;
    struct space *S = space_create();
    if (S == NULL)
        panic("init: no space");
    struct vnode *root = vfs_root();
    struct fscontext *fs = fscontext_new(root);
    vnode_put(root);
    struct fdtable *files = fdtable_new();
    if (fs == NULL || files == NULL)
        panic("init: no memory for its files");
    struct proc *p = proc_new(NULL, S, files, fs);
    if (p == NULL || p->pid != INIT_PID)
        panic("init: could not make pid %u", INIT_PID);
    struct thread *t = thread_create_proc("init", p, S, p->pid, init_main, USER_THREAD_PRIO);
    adaptive_acquire(&proc_lock);
    thread_join_group(p, t);
    adaptive_release(&proc_lock);
}
