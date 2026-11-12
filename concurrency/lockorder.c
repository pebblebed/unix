/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The lock order checked at run time: the wrappers the link binds
 * callers of the adaptive lock, of thread_exit and of
 * user_return_prepare to (concurrency/lockorder.h says how, and what
 * panics). Trusted C, a check; nothing proved relies on it. */
#include <stdint.h>
#include "concurrency/lockorder.h"
#include "concurrency/adaptive.h"
#include "threads/thread.h"
#include "threads/thread_prims.h"
#include "arch/x86_64/hal/intr.h"
#include "lib/panic.h"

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

#if LOCKORDER_SELFTEST
/* The boot exercise: a tty-class lock taken under the demo lock. */
static struct adaptive selftest_lock = ADAPTIVE_INIT(ADAPTIVE_TTY);
static uint64_t selftest_done;
#endif

void __wrap_adaptive_acquire(struct adaptive *l)
{
    void *caller = __builtin_return_address(0);
    uint64_t c = l->cls;
    struct thread *t = checked_self(c, caller);
    uint64_t bad = t->lock_classes & forbidding(c);
    if (bad != 0)
        panic("lock order: %s taken holding %s, caller %p, thread %lu",
              name_of(c), name_of((uint64_t)__builtin_ctzll(bad)), caller, thread_tid(t));
    __real_adaptive_acquire(l);
    t->lock_classes |= UINT64_C(1) << c;
#if LOCKORDER_SELFTEST
    if (c == ADAPTIVE_DEMO && __atomic_exchange_n(&selftest_done, 1, __ATOMIC_ACQ_REL) == 0) {
        __wrap_adaptive_acquire(&selftest_lock);
        __wrap_adaptive_release(&selftest_lock);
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
