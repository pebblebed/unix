/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The lock order checked at run time: the wrappers the link binds
 * callers of the adaptive lock, of the core lock, of the cross-call,
 * of thread_exit and of user_return_prepare to
 * (concurrency/lockorder.h says how, and what panics). Trusted C, a
 * check. The scheduler's checked queue bound relies on its returning
 * paths (concurrency/INVARIANTS.md, the end of "Rank order"). */
#include <stdbool.h>
#include <stddef.h>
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

_Static_assert(ADAPTIVE_NCLASS <= 64, "the set is one word");

/* LOCKORDER's names, in enum adaptive_class's order. */
static const char *const class_name[ADAPTIVE_NCLASS] = {
    [ADAPTIVE_PROC] = "proc",         [ADAPTIVE_MM] = "mm",
    [ADAPTIVE_FD] = "fd",             [ADAPTIVE_FS] = "fs",
    [ADAPTIVE_FILE] = "file",         [ADAPTIVE_PIPE] = "pipe",
    [ADAPTIVE_UNIXNAME] = "unixname", [ADAPTIVE_EPOLL] = "epoll",
    [ADAPTIVE_MOUNT] = "mount",       [ADAPTIVE_FUSE] = "fuse",
    [ADAPTIVE_BLK] = "blk",
    [ADAPTIVE_TMPFS] = "tmpfs",       [ADAPTIVE_TMPNODE] = "tmpnode",
    [ADAPTIVE_KVA] = "kva",           [ADAPTIVE_SPACE] = "space",
    [ADAPTIVE_SLAB] = "slab",         [ADAPTIVE_FRAME] = "frame",
    [ADAPTIVE_TTY] = "tty",           [ADAPTIVE_DEMO] = "demo",
};

static const char *name_of(uint64_t c)
{
    return c < ADAPTIVE_NCLASS ? class_name[c] : "?";
}

/* The classes whose being held forbids taking c: c and every later
 * class, and the other of each equal-rank pair (pipe/unixname,
 * tmpfs/tmpnode, kva/space). */
static uint64_t forbidding(uint64_t c)
{
    uint64_t f = ~((UINT64_C(1) << c) - 1);
    if (c == ADAPTIVE_PIPE)
        f |= UINT64_C(1) << ADAPTIVE_UNIXNAME;
    if (c == ADAPTIVE_UNIXNAME)
        f |= UINT64_C(1) << ADAPTIVE_PIPE;
    if (c == ADAPTIVE_TMPFS)
        f |= UINT64_C(1) << ADAPTIVE_TMPNODE;
    if (c == ADAPTIVE_TMPNODE)
        f |= UINT64_C(1) << ADAPTIVE_TMPFS;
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

/* The bitmask of adaptive classes whose (layer, rank) is at or after
 * ckey, so holding any of them forbids taking a non-leaf core lock of
 * key ckey. Computed at compile time from the adaptive classes' keys
 * so mixed_check tests the set in one mask, independent of
 * ADAPTIVE_NCLASS (PEB-1129). */
#define FORBID_IF(cls, akey, ckey) ((uint64_t)((ckey) <= (akey)) << (cls))
#define CORE_FORBID(ckey) ( \
    FORBID_IF(ADAPTIVE_PROC,     KEY(L_PROC, 0),    ckey) | \
    FORBID_IF(ADAPTIVE_MM,       KEY(L_PROC, 1),    ckey) | \
    FORBID_IF(ADAPTIVE_FD,       KEY(L_FILES, 0),   ckey) | \
    FORBID_IF(ADAPTIVE_FS,       KEY(L_FILES, 1),   ckey) | \
    FORBID_IF(ADAPTIVE_FILE,     KEY(L_FILES, 2),   ckey) | \
    FORBID_IF(ADAPTIVE_PIPE,     KEY(L_FILES, 3),   ckey) | \
    FORBID_IF(ADAPTIVE_UNIXNAME, KEY(L_FILES, 3),   ckey) | \
    FORBID_IF(ADAPTIVE_EPOLL,    KEY(L_FILES, 4),   ckey) | \
    FORBID_IF(ADAPTIVE_MOUNT,    KEY(L_FILES, 5),   ckey) | \
    FORBID_IF(ADAPTIVE_FUSE,     KEY(L_FILES, 6),   ckey) | \
    FORBID_IF(ADAPTIVE_TMPFS,    KEY(L_FILES, 7),   ckey) | \
    FORBID_IF(ADAPTIVE_BLK,      KEY(L_FILES, 8),   ckey) | \
    FORBID_IF(ADAPTIVE_TMPNODE,  KEY(L_FILES, 7),   ckey) | \
    FORBID_IF(ADAPTIVE_KVA,      KEY(L_VM, 0),      ckey) | \
    FORBID_IF(ADAPTIVE_SPACE,    KEY(L_VM, 0),      ckey) | \
    FORBID_IF(ADAPTIVE_SLAB,     KEY(L_MM, 0),      ckey) | \
    FORBID_IF(ADAPTIVE_FRAME,    KEY(L_MM, 1),      ckey) | \
    FORBID_IF(ADAPTIVE_TTY,      KEY(L_DEVICES, 0), ckey) | \
    FORBID_IF(ADAPTIVE_DEMO,     KEY(L_ARCH, 0),    ckey))

_Static_assert(CORE_FORBID(0) == (~UINT64_C(0) >> (64 - ADAPTIVE_NCLASS)),
               "CORE_FORBID must list every enum adaptive_class");

/* Whether the CPU is masked where an adaptive lock of class c may not
 * be touched: masked at all, but for the boot CPU's bring-up before
 * its first unmask (boot_cpu_unmasked, lockorder.h), which is never
 * inside an entry and uses only the frame, slab and kva locks
 * (pinned statically by tools/bringupcheck.py). A stub is masked
 * inside an entry, so it is among these. On the unmasked path
 * intr_enabled() short-circuits first. */
static bool masked_wrongly(const struct thread *t, uint64_t c)
{
    if (intr_enabled())
        return false;
    if (t->lock_entries != 0 || boot_cpu_unmasked)
        return true;
    return c != ADAPTIVE_FRAME && c != ADAPTIVE_SLAB && c != ADAPTIVE_KVA;
}

static struct thread *checked_self(uint64_t c, void *caller)
{
    if (c >= ADAPTIVE_NCLASS)
        panic("lock order: a lock of class %lu, no class, caller %p", c, caller);
    struct thread *t = thread_self();
    if (t == THREAD_NONE)
        panic("lock order: %s taken with no current thread, caller %p", name_of(c), caller);
    if (masked_wrongly(t, c)) {
        if (t->lock_entries != 0)
            panic("lock order: %s taken in an interrupt stub, caller %p, thread %lu", name_of(c),
                  caller, thread_tid(t));
        panic("lock order: %s taken with interrupts masked, caller %p, thread %lu", name_of(c),
              caller, thread_tid(t));
    }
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

#define CORE_KEY_KVAREGION KEY(L_VM, 1)
#define CORE_KEY_KSTACK    KEY(L_VM, 2)
#define CORE_KEY_SLOTARENA KEY(L_VM, 3)
#define CORE_KEY_TCACHE    KEY(L_THREADS, 0)
#define CORE_KEY_CALLOUT   KEY(L_TIME, 0)
#define CORE_KEY_SLEEPQ    KEY(L_SCHEDULER, 0)
#define CORE_KEY_RQ        KEY(L_SCHEDULER, 1)
#define CORE_KEY_CONSOLE   KEY(L_DEVICES, 1)
#define CORE_KEY_RANDOM    KEY(L_DEVICES, 2)
#define CORE_KEY_PCICFG    KEY(L_DEVICES, 3)
#define CORE_KEY_VIRTQ     KEY(L_DEVICES, 4)

static const uint64_t core_key[CORE_NCLASS] = {
    [CORE_KVAREGION] = CORE_KEY_KVAREGION, [CORE_KSTACK] = CORE_KEY_KSTACK,
    [CORE_SLOTARENA] = CORE_KEY_SLOTARENA,
    [CORE_TCACHE] = CORE_KEY_TCACHE,       [CORE_CALLOUT] = CORE_KEY_CALLOUT,
    [CORE_SLEEPQ] = CORE_KEY_SLEEPQ,       [CORE_RQ] = CORE_KEY_RQ,
    [CORE_CONSOLE] = CORE_KEY_CONSOLE,     [CORE_RANDOM] = CORE_KEY_RANDOM,
    [CORE_PCICFG] = CORE_KEY_PCICFG,
    [CORE_VIRTQ] = CORE_KEY_VIRTQ,
};

/* The adaptive classes whose being held forbids taking each core
 * class (0 for the scheduler leaves, which are exempt). */
static const uint64_t core_forbidding[CORE_NCLASS] = {
    [CORE_KVAREGION] = CORE_FORBID(CORE_KEY_KVAREGION),
    [CORE_KSTACK] = CORE_FORBID(CORE_KEY_KSTACK),
    [CORE_SLOTARENA] = CORE_FORBID(CORE_KEY_SLOTARENA),
    [CORE_TCACHE] = CORE_FORBID(CORE_KEY_TCACHE),
    [CORE_CALLOUT] = CORE_FORBID(CORE_KEY_CALLOUT),
    [CORE_SLEEPQ] = 0,
    [CORE_RQ] = 0,
    [CORE_CONSOLE] = CORE_FORBID(CORE_KEY_CONSOLE),
    [CORE_RANDOM] = CORE_FORBID(CORE_KEY_RANDOM),
    [CORE_PCICFG] = CORE_FORBID(CORE_KEY_PCICFG),
    [CORE_VIRTQ] = CORE_FORBID(CORE_KEY_VIRTQ),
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

/* A core lock's class, from its address, in constant time: every
 * instance there is. Run-queue locks come first because every
 * scheduler pass takes them; the ccb array's stride and field
 * offsets locate both locks without scanning MAX_CPUS (PEB-1129). */
static uint64_t core_class(struct corelock *l, void *caller)
{
    uintptr_t a = (uintptr_t)l;
    uintptr_t ccb_base = (uintptr_t)&ccb[0];
    if (a >= ccb_base && a < (uintptr_t)&ccb[MAX_CPUS]) {
        uintptr_t off = (a - ccb_base) % sizeof(ccb[0]);
        if (off == offsetof(struct ccb, rq_lock) || off == offsetof(struct ccb, pin_lock))
            return CORE_RQ;
    }
    if (l >= &sleepq_lock[0] && l < &sleepq_lock[NSLEEPQ + 1])
        return CORE_SLEEPQ;
    if (l >= &callout_lock[0] && l < &callout_lock[MAX_CPUS])
        return CORE_CALLOUT;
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

/* What a run-queue-class lock may be taken under: one core lock, the
 * sleep-queue lock a blocker holds across its pass. The scheduler's
 * bound on a checked pass counts core_check's trips at its acquires
 * and the record at its serve (scheduler/whole4_pass.lean), and both
 * are asserted here, not assumed (the owner, 2026-11-27: a panic
 * before a state nobody has read). */
#define RQ_UNDER 1
/* And what a LENDER may take one under (LOCKORDER, "Lending";
 * PEB-1099): two, both sleep-queue locks, its own lock's chain and
 * the chain of the one hop its walk stands at
 * (concurrency/gatelock2.c, lend_walk: the loan it makes there
 * requeues the thread lent to, sched_requeue_lent). A lender says
 * so: its requeue runs between lender_enter and lender_leave
 * (scheduler/lender_prims.h), masked, with its CPU's word
 * ccb.lender set; a pass and a stub never set the word and keep
 * RQ_UNDER (PEB-1165: the lender's run-queue tenure is masked, so
 * that it is the requeue's own section and no stub's length). */
#define RQ_UNDER_LENT 2

/* Taking l of class c: the order against what this CPU holds. A class
 * after c held panics; so does c itself held, but for sleepq, whose
 * instances a requeue nests in index order (sleepq.c, the lower
 * first), where the index must be above every one held; so does any
 * class but a scheduler one held under a scheduler one (a leaf); so
 * does a run-queue-class lock taken with more than RQ_UNDER held,
 * but by a lender (its CPU's ccb.lender set) with at most
 * RQ_UNDER_LENT, every one a sleep-queue lock; and such a lender
 * with interrupts on panics too: the bracket that sets the word
 * masks first, and this is where that is checked in a kernel that
 * runs (of a lender at a hop; one at its own lock holds one chain
 * lock and takes this path's first test only). */
static void core_check(struct core_held *h, struct corelock *l, uint64_t c, void *caller,
                       bool unmasked)
{
    if (c == CORE_RQ && h->n > RQ_UNDER) {
        /* The word is read here, on the deep path alone: a pass's
         * admission, at most RQ_UNDER deep, does not pay for it. */
        bool lent = ccb[cpu_id()].lender != 0 && h->n <= RQ_UNDER_LENT;
        for (uint64_t k = 0; lent && k < h->n; k++)
            lent = h->cls[k] == CORE_SLEEPQ;
        if (!lent)
            panic("lock order: rq taken holding %lu core locks, more than %d (a lender's %d "
                  "sleep-queue locks), the first %s, caller %p, cpu %lu", h->n, RQ_UNDER,
                  RQ_UNDER_LENT, core_name[h->cls[0]], caller, cpu_id());
        if (unmasked)
            panic("lock order: a lender's rq taken with interrupts on, caller %p, cpu %lu",
                  caller, cpu_id());
    }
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
    uint64_t bad = t->lock_classes & core_forbidding[c];
    if (bad != 0)
        panic("lock order: core %s taken holding %s, caller %p, thread %lu", core_name[c],
              name_of((uint64_t)__builtin_ctzll(bad)), caller, thread_tid(t));
}

void __wrap_corelock_acquire(struct corelock *l)
{
    void *caller = __builtin_return_address(0);
    uint64_t c = core_class(l, caller);
    mixed_check(c, caller);
    preempt_disable();      /* the CPU checked is the one taking it */
    bool was = intr_disable();
    struct core_held *h = core_mine();
    core_check(h, l, c, caller, was);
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

/* The lock served is the blocker's, the one core lock this CPU holds
 * at a pass's finish: anything else held there panics. */
void __wrap_corelock_serve(struct corelock *l)
{
    bool was = intr_disable();
    struct core_held *h = core_mine();
    if (h->n != 1 || h->lock[0] != l)
        panic("lock order: a core lock at %p served on cpu %lu holding %lu core locks, not it "
              "alone, caller %p", (void *)l, cpu_id(), h->n, __builtin_return_address(0));
    h->n = 0;
    intr_set(was);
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
}

void __wrap_adaptive_release(struct adaptive *l)
{
    void *caller = __builtin_return_address(0);
    uint64_t c = l->cls;
    struct thread *t = thread_self();
    if (c >= ADAPTIVE_NCLASS || t == THREAD_NONE || (t->lock_classes & (UINT64_C(1) << c)) == 0)
        panic("lock order: %s released and not held, caller %p", name_of(c), caller);
    if (masked_wrongly(t, c))
        panic("lock order: %s released with interrupts masked, caller %p, thread %lu", name_of(c),
              caller, thread_tid(t));
    __real_adaptive_release(l);
    t->lock_classes &= ~(UINT64_C(1) << c);
}

static void none_held(const char *where, void *caller)
{
    struct thread *t = thread_self();
    if (t != THREAD_NONE && t->lock_classes != 0)
        panic("lock order: thread %lu %s holding %s (classes %lx), caller %p", thread_tid(t),
              where, name_of((uint64_t)__builtin_ctzll(t->lock_classes)), t->lock_classes,
              caller);
}

void lockorder_pager(void)
{
    none_held("enters pager", __builtin_return_address(0));
    bool was = intr_disable();
    if (core_mine()->n)
        panic("pager holding core %s", core_first_held());
    intr_set(was);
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
