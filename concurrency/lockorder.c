/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The lock order checked at run time: the wrappers the link binds
 * callers of the adaptive lock, of the core lock, of the cross-call,
 * of thread_exit and of user_return_prepare to
 * (concurrency/lockorder.h says how, and what panics). Trusted C, a
 * check. The scheduler's checked queue bound relies on its returning
 * paths (concurrency/INVARIANTS.md, the end of "Rank order"). */
#include <stdbool.h>
#include <stdint.h>
#include "concurrency/lockorder.h"
#include "concurrency/adaptive.h"
#include "concurrency/corelock.h"
#include "concurrency/corelock_prims.h"
#include "concurrency/xcall.h"
#include "scheduler/ccb.h"
#include "scheduler/sleepq.h"
#include "time/callout_prims.h"
#include "vm/kva_region_prims.h"
#include "vm/slot_arena.h"
#include "threads/thread_alloc_prims.h"
#include "threads/thread.h"
#include "threads/thread_prims.h"
#include "arch/x86_64/hal/intr.h"
#include "lib/panic.h"
#include "devices/console/console.h"
#include "devices/virtio/virtq.h"
#include "random/random.h"

#if !LOCKORDER_CHECK
#error "lockorder.c is built only with LOCKORDER_CHECK=1"
#endif

_Static_assert(ADAPTIVE_NCLASS <= 64, "the set is one word");

/* LOCKORDER's names, in enum adaptive_class's order. */
static const char *const class_name[ADAPTIVE_NCLASS] = {
    [ADAPTIVE_PROC] = "proc",   [ADAPTIVE_MM] = "mm",
    [ADAPTIVE_FD] = "fd",       [ADAPTIVE_FS] = "fs",
    [ADAPTIVE_FILE] = "file",   [ADAPTIVE_PIPE] = "pipe",
    [ADAPTIVE_KVA] = "kva",     [ADAPTIVE_SPACE] = "space",
    [ADAPTIVE_SLAB] = "slab",   [ADAPTIVE_FRAME] = "frame",
    [ADAPTIVE_TTY] = "tty",     [ADAPTIVE_DEMO] = "demo",
    [ADAPTIVE_EPOLL] = "epoll", [ADAPTIVE_MOUNT] = "mount",
    [ADAPTIVE_FUSE] = "fuse",
    [ADAPTIVE_TMPFS] = "tmpfs",
};

static const char *name_of(uint64_t c)
{
    return c < ADAPTIVE_NCLASS ? class_name[c] : "?";
}

/* The classes whose being held forbids taking c: c and every later
 * class, and the other of kva and space. */
static uint64_t forbidding(uint64_t c)
{
    uint64_t f = ~((UINT64_C(1) << c) - 1);
    if (c == ADAPTIVE_KVA)
        f |= UINT64_C(1) << ADAPTIVE_SPACE;
    if (c == ADAPTIVE_SPACE)
        f |= UINT64_C(1) << ADAPTIVE_KVA;
    return f;
}

/* LOCKORDER's layers, outermost first, for the mixed order of a core
 * lock taken while an adaptive one is held: a class's key is its
 * layer and its rank, and a core class may be taken holding an
 * adaptive one only at a key after the adaptive one's. */
enum layer {
    L_SYSCALL, L_PROC, L_FILES, L_VM, L_MM, L_THREADS, L_TIME,
    L_SCHEDULER, L_DEVICES, L_CONCURRENCY, L_ARCH
};

#define KEY(layer, rank) ((uint64_t)(layer) << 8 | (rank))

static const uint64_t class_key[ADAPTIVE_NCLASS] = {
    [ADAPTIVE_PROC] = KEY(L_PROC, 0),  [ADAPTIVE_MM] = KEY(L_PROC, 1),
    [ADAPTIVE_FD] = KEY(L_FILES, 0),   [ADAPTIVE_FS] = KEY(L_FILES, 1),
    [ADAPTIVE_FILE] = KEY(L_FILES, 2), [ADAPTIVE_PIPE] = KEY(L_FILES, 3),
    [ADAPTIVE_KVA] = KEY(L_VM, 0),     [ADAPTIVE_SPACE] = KEY(L_VM, 0),
    [ADAPTIVE_SLAB] = KEY(L_MM, 0),    [ADAPTIVE_FRAME] = KEY(L_MM, 1),
    [ADAPTIVE_TTY] = KEY(L_DEVICES, 0), [ADAPTIVE_DEMO] = KEY(L_ARCH, 0),
    [ADAPTIVE_EPOLL] = KEY(L_FILES, 4), [ADAPTIVE_MOUNT] = KEY(L_FILES, 5),
    [ADAPTIVE_FUSE] = KEY(L_FILES, 6),
    [ADAPTIVE_TMPFS] = KEY(L_FILES, 7),
};

static struct thread *checked_self(uint64_t c, void *caller)
{
    if (c >= ADAPTIVE_NCLASS)
        panic("lock order: a lock of class %lu, no class, caller %p", c, caller);
    struct thread *t = thread_self();
    if (t == THREAD_NONE)
        panic("lock order: %s taken with no current thread, caller %p", name_of(c), caller);
    if (t->lock_entries != 0 && !intr_enabled())
        panic("lock order: %s taken in an interrupt stub, caller %p, thread %lu", name_of(c),
              caller, thread_tid(t));
    return t;
}

/* The core classes, in LOCKORDER's order (layer, then rank): kvaregion
 * (vm 1), kstack (vm 2), slotarena (vm 3), tcache (threads 0),
 * callout (time 0), sleepq (scheduler 0), rq (scheduler 1), console
 * (devices 1), random (devices 2),
 * pcicfg (devices 3), virtq (devices 4). No two share a layer and a rank, so the order is
 * total. A slot arena's lock is any arena's that slot_arena_init has
 * made (vm/slot_arena_table.c). */
enum core_class {
    CORE_KVAREGION, CORE_KSTACK, CORE_SLOTARENA, CORE_TCACHE, CORE_CALLOUT,
    CORE_SLEEPQ, CORE_RQ, CORE_CONSOLE, CORE_RANDOM, CORE_PCICFG, CORE_VIRTQ, CORE_NCLASS
};

static const char *const core_name[CORE_NCLASS] = {
    [CORE_KVAREGION] = "kvaregion", [CORE_KSTACK] = "kstack",
    [CORE_SLOTARENA] = "slotarena",
    [CORE_TCACHE] = "tcache",       [CORE_CALLOUT] = "callout",
    [CORE_SLEEPQ] = "sleepq",       [CORE_RQ] = "rq",
    [CORE_CONSOLE] = "console",     [CORE_RANDOM] = "random",
    [CORE_PCICFG] = "pcicfg",
    [CORE_VIRTQ] = "virtq",
};

static const uint64_t core_key[CORE_NCLASS] = {
    [CORE_KVAREGION] = KEY(L_VM, 1),      [CORE_KSTACK] = KEY(L_VM, 2),
    [CORE_SLOTARENA] = KEY(L_VM, 3),
    [CORE_TCACHE] = KEY(L_THREADS, 0),    [CORE_CALLOUT] = KEY(L_TIME, 0),
    [CORE_SLEEPQ] = KEY(L_SCHEDULER, 0),  [CORE_RQ] = KEY(L_SCHEDULER, 1),
    [CORE_CONSOLE] = KEY(L_DEVICES, 1), [CORE_RANDOM] = KEY(L_DEVICES, 2),
    [CORE_PCICFG] = KEY(L_DEVICES, 3),
    [CORE_VIRTQ] = KEY(L_DEVICES, 4),
};

/* The scheduler's core classes, honorary leaf locks everywhere (the
 * owner, 2026-11-15; LOCKORDER): below every lock of every layer,
 * taken on a holder's behalf by a preemption, a block or a wake, and
 * nothing but each other taken under them. The exemption is by layer,
 * so a class added to the scheduler layer is one of them. */
static bool core_leaf(uint64_t c)
{
    return core_key[c] >> 8 == L_SCHEDULER;
}

/* console_lock is devices/console/printk.c's, global for the emitted
 * console_write; kstack_lock is file-local where it is defined, and
 * the link reads it from a copy of kstack.o in which the one symbol
 * is made global (the root Makefile, LOCKORDER_GLOBAL). */
extern struct corelock console_lock;
extern struct corelock kstack_lock;
extern struct corelock pci_cfg_lock;  /* devices/pci/pci.c */
extern struct corelock virtq_lock[];   /* devices/virtio/virtq_glue.c */

#if LOCKORDER_SELFTEST
/* The boot exercise's core instances, of classes console and rq. */
__attribute__((unused)) static struct corelock selftest_console = CORELOCK_INIT;
__attribute__((unused)) static struct corelock selftest_rq = CORELOCK_INIT;
#endif

/* A core lock's class, from its address: every instance there is. */
static uint64_t core_class(struct corelock *l, void *caller)
{
    if (l >= &sleepq_lock[0] && l < &sleepq_lock[NSLEEPQ + 1])
        return CORE_SLEEPQ;
    if (l >= &callout_lock[0] && l < &callout_lock[MAX_CPUS])
        return CORE_CALLOUT;
    for (uint64_t i = 0; i < MAX_CPUS; i++)
        if (l == &ccb[i].rq_lock || l == &ccb[i].pin_lock)
            return CORE_RQ;
    if (l == &kva_region_lock)
        return CORE_KVAREGION;
    if (l == &kstack_lock)
        return CORE_KSTACK;
    if (slot_arena_owns_lock(l))
        return CORE_SLOTARENA;
    if (l == &thread_cache_lock)
        return CORE_TCACHE;
    if (l == &console_lock)
        return CORE_CONSOLE;
    if (l == &random_lock)
        return CORE_RANDOM;
    if (l == &pci_cfg_lock)
        return CORE_PCICFG;
    if (l >= &virtq_lock[0] && l < &virtq_lock[VIRTQ_LOCKS])
        return CORE_VIRTQ;
#if LOCKORDER_SELFTEST
    if (l == &selftest_console)
        return CORE_CONSOLE;
    if (l == &selftest_rq)
        return CORE_RQ;
#endif
    panic("lock order: a core lock at %p in no class of LOCKORDER, caller %p", (void *)l,
          caller);
}

/* What a CPU holds of the core locks, in the order it took them. A
 * core lock is held by a CPU: preemption is off from its acquire to
 * its release, and the sleep-queue lock a blocker holds across the
 * switch is served on the same CPU by the thread switched to. Only
 * the CPU writes its record, masked, so an interrupt between two
 * writes sees none of them half done. */
#define CORE_DEPTH 16

struct core_held {
    uint64_t n;                        /* the count of core locks */
    struct corelock *lock[CORE_DEPTH];
    uint8_t cls[CORE_DEPTH];
};

static struct core_held core_held[MAX_CPUS];

static struct core_held *core_mine(void)
{
    uint64_t id = cpu_id();
    if (id >= MAX_CPUS)
        panic("lock order: cpu %lu out of range", id);
    return &core_held[id];
}

/* The first core lock this CPU holds, or "" when none. Masked. */
static const char *core_first_held(void)
{
    struct core_held *h = core_mine();
    return h->n == 0 ? "" : core_name[h->cls[0]];
}

/* Taking l of class c: the order against what this CPU holds. A class
 * after c held panics; so does c itself held, but for sleepq, whose
 * instances a requeue nests in index order (sleepq.c, the lower
 * first), where the index must be above every one held; so does any
 * class but a scheduler one held under a scheduler one (a leaf). */
static void core_check(struct core_held *h, struct corelock *l, uint64_t c, void *caller)
{
    for (uint64_t i = 0; i < h->n; i++) {
        uint64_t d = h->cls[i];
        bool bad = d > c || (d == c && (c != CORE_SLEEPQ || h->lock[i] >= l)) ||
                   (core_leaf(d) && !core_leaf(c));
        if (bad)
            panic("lock order: %s taken holding %s, caller %p, cpu %lu", core_name[c],
                  core_name[d], caller, cpu_id());
    }
}

/* Taking a core lock of class c against the adaptive classes the
 * thread holds: c's key must be after each one's, but for the
 * scheduler's classes, which are leaves. Only in the thread's own
 * context: not in a stub (masked inside an entry), whose lock is not
 * the interrupted thread's, and not before the scheduler. */
static void mixed_check(uint64_t c, void *caller)
{
    if (core_leaf(c))
        return;
    struct thread *t = thread_self();
    if (t == THREAD_NONE || (t->lock_entries != 0 && !intr_enabled()))
        return;
    for (uint64_t s = t->lock_classes; s != 0; s &= s - 1) {
        uint64_t a = (uint64_t)__builtin_ctzll(s);
        if (core_key[c] <= class_key[a])
            panic("lock order: core %s taken holding %s, caller %p, thread %lu", core_name[c],
                  name_of(a), caller, thread_tid(t));
    }
}

void __wrap_corelock_acquire(struct corelock *l)
{
    void *caller = __builtin_return_address(0);
    uint64_t c = core_class(l, caller);
    mixed_check(c, caller);
    preempt_disable();      /* the CPU checked is the one taking it */
    bool was = intr_disable();
    struct core_held *h = core_mine();
    core_check(h, l, c, caller);
    intr_set(was);
    __real_corelock_acquire(l);
    was = intr_disable();
    if (h->n == CORE_DEPTH)
        panic("lock order: more than %d core locks held, caller %p", CORE_DEPTH, caller);
    h->lock[h->n] = l;
    h->cls[h->n] = (uint8_t)c;
    h->n++;
    intr_set(was);
    preempt_enable();       /* the lock's own reference stays */
}

/* Before the lock half: after it, preemption may come back on. */
static void core_drop(struct corelock *l, void *caller)
{
    bool was = intr_disable();
    struct core_held *h = core_mine();
    uint64_t i = h->n;
    while (i > 0 && h->lock[i - 1] != l)
        i--;
    if (i == 0)
        panic("lock order: core %s released and not held on cpu %lu, caller %p",
              core_name[core_class(l, caller)], cpu_id(), caller);
    for (; i < h->n; i++) {
        h->lock[i - 1] = h->lock[i];
        h->cls[i - 1] = h->cls[i];
    }
    h->n--;
    intr_set(was);
}

void __wrap_corelock_release(struct corelock *l)
{
    core_drop(l, __builtin_return_address(0));
    __real_corelock_release(l);
}

void __wrap_corelock_serve(struct corelock *l)
{
    core_drop(l, __builtin_return_address(0));
    __real_corelock_serve(l);
}

void __wrap_xcall_issue(struct xcall *r, enum xcall_op op, uint64_t arg, uint64_t arg2,
                        uint64_t cpus)
{
    void *caller = __builtin_return_address(0);
    bool was = intr_disable();
    if (core_mine()->n != 0)
        panic("lock order: cross-call issued holding %s, caller %p, cpu %lu",
              core_first_held(), caller, cpu_id());
    intr_set(was);
    __real_xcall_issue(r, op, arg, arg2, cpus);
}

#if LOCKORDER_SELFTEST
/* The boot exercise (LOCKORDER_SELFTEST, which case): 1, a tty-class
 * lock under the demo lock; 2, rq under console; 3, a cross-call
 * under console; 4, a tty-class lock under console; 5, console under
 * the demo lock; 6, rq under the demo lock, which passes (a scheduler
 * class is a leaf), and says so after the demo lock's release. */
__attribute__((unused)) static struct adaptive selftest_lock = ADAPTIVE_INIT(ADAPTIVE_TTY);
static uint64_t selftest_done;
__attribute__((unused)) static uint64_t selftest_said;
#endif

void __wrap_adaptive_acquire(struct adaptive *l)
{
    void *caller = __builtin_return_address(0);
    uint64_t c = l->cls;
    struct thread *t = checked_self(c, caller);
    bool was = intr_disable();
    if (core_mine()->n != 0)
        panic("lock order: %s taken holding core %s, caller %p, thread %lu", name_of(c),
              core_first_held(), caller, thread_tid(t));
    intr_set(was);
    uint64_t bad = t->lock_classes & forbidding(c);
    if (bad != 0)
        panic("lock order: %s taken holding %s, caller %p, thread %lu",
              name_of(c), name_of((uint64_t)__builtin_ctzll(bad)), caller, thread_tid(t));
    __real_adaptive_acquire(l);
    t->lock_classes |= UINT64_C(1) << c;
#if LOCKORDER_SELFTEST == 1
    if (c == ADAPTIVE_DEMO && __atomic_exchange_n(&selftest_done, 1, __ATOMIC_ACQ_REL) == 0) {
        __wrap_adaptive_acquire(&selftest_lock);
        __wrap_adaptive_release(&selftest_lock);
    }
#elif LOCKORDER_SELFTEST == 5 || LOCKORDER_SELFTEST == 6
    if (c == ADAPTIVE_DEMO && __atomic_exchange_n(&selftest_done, 1, __ATOMIC_ACQ_REL) == 0) {
        struct corelock *k = LOCKORDER_SELFTEST == 5 ? &selftest_console : &selftest_rq;
        __wrap_corelock_acquire(k);
        __wrap_corelock_release(k);
#if LOCKORDER_SELFTEST == 5
        panic("lock order: the boot exercise 5 did not panic");
#endif
    }
#endif
}

void __wrap_adaptive_release(struct adaptive *l)
{
    void *caller = __builtin_return_address(0);
    uint64_t c = l->cls;
    struct thread *t = thread_self();
    if (c >= ADAPTIVE_NCLASS || t == THREAD_NONE || (t->lock_classes & (UINT64_C(1) << c)) == 0)
        panic("lock order: %s released and not held, caller %p", name_of(c), caller);
    __real_adaptive_release(l);
    t->lock_classes &= ~(UINT64_C(1) << c);
#if LOCKORDER_SELFTEST == 6
    /* After the demo lock's release, printk's console lock is legal. */
    if (c == ADAPTIVE_DEMO && __atomic_load_n(&selftest_done, __ATOMIC_ACQUIRE) != 0 &&
        __atomic_exchange_n(&selftest_said, 1, __ATOMIC_ACQ_REL) == 0)
        printk("lock order: the boot exercise 6 passed: rq taken holding demo\n");
#elif LOCKORDER_SELFTEST > 1 && LOCKORDER_SELFTEST < 5
    /* After the demo lock's release: no adaptive lock is held. */
    if (c == ADAPTIVE_DEMO && __atomic_exchange_n(&selftest_done, 1, __ATOMIC_ACQ_REL) == 0) {
        __wrap_corelock_acquire(&selftest_console);
#if LOCKORDER_SELFTEST == 2
        __wrap_corelock_acquire(&selftest_rq);
#elif LOCKORDER_SELFTEST == 3
        struct xcall req;
        __wrap_xcall_issue(&req, XCALL_TEST_COUNT, 0, 0, 0);
#else
        __wrap_adaptive_acquire(&selftest_lock);
#endif
        panic("lock order: the boot exercise %d did not panic", LOCKORDER_SELFTEST);
    }
#endif
}

static void none_held(const char *where, void *caller)
{
    struct thread *t = thread_self();
    if (t != THREAD_NONE && t->lock_classes != 0)
        panic("lock order: thread %lu %s holding %s (classes %lx), caller %p", thread_tid(t),
              where, name_of((uint64_t)__builtin_ctzll(t->lock_classes)), t->lock_classes,
              caller);
}

void __wrap_thread_exit(void)
{
    none_held("exits", __builtin_return_address(0));
    __real_thread_exit();
}

void __wrap_user_return_prepare(struct trap_frame *f)
{
    __real_user_return_prepare(f);
    none_held("returns to ring 3", __builtin_return_address(0));
}

/* An entry is counted on the thread it interrupts, which is current
 * from the stub's first instruction to its last: a stub does not
 * switch. A handler that unmasks (a fault from ring 3) may block and
 * move, and returns on the same thread, so the count is the
 * thread's, not the CPU's. Before the scheduler there is no thread
 * to count on, and no adaptive lock is taken. */
void __wrap_intr_dispatch(struct trap_frame *f)
{
    struct thread *t = thread_self();
    if (t != THREAD_NONE)
        t->lock_entries++;
    __real_intr_dispatch(f);
    if (t != THREAD_NONE)
        t->lock_entries--;
}
