/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The system calls a static musl program makes before main and the
 * small ones a shell needs (syscall/ABI.md): the structure copies
 * through the thread's scratch area, the heap and the mmap area, the
 * TLS base, signal dispositions and masks (stored; delivery is item
 * 12's next step), limits, the clock, a sleep, the ids, the no-ops.
 * Trusted C with no hardware facts, like proc/proc.c; the guarantees
 * are proc/INVARIANTS.md's. The proved dispatcher
 * (syscall/dispatch.lean) checks every pointer before a primitive
 * here sees it, and the copies themselves are emitted
 * (syscall/ucopy.c: copy_in_scratch and copy_out_scratch, the chunk
 * copies, getrandom's); nothing in this file calls the HAL's copies.
 * sys_set_tid_address receives NULL or a checked word, and sys_futex
 * hands its checked word to the sleep queue unchanged, and to the
 * HAL's read fault-in when the queue could not read it.
 *
 * The ordered list under mm->lock covers the image, stack,
 * heap and mmap area. The heap grows up to brk_start + USER_BRK_MAX.
 * New mappings descend from USER_MMAP_TOP without reusing holes.
 * MAP_FIXED requires continuous ownership within that mmap area.
 * Anonymous ranges use lazy zero entries, with tables deferred
 * for reservations. File pages start absent. Only an absent leaf
 * sends a fault to the list, and backing I/O runs unlocked. */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "proc/proc.h"
#include "files/fd.h"
#include "files/vfs.h"
#include "files/fdcall_prims.h"
#include "proc/sigmask_prims.h"
#include "proc/sigtake_prims.h"
#include "syscall/syscall.h"
#include "syscall/dispatch_prims.h"
#include "syscall/ucopy_prims.h"
#include "threads/thread.h"
#include "threads/thread_prims.h"
#include "scheduler/ccb.h"
#include "scheduler/sched.h"
#include "scheduler/sleepq.h"
#include "concurrency/adaptive.h"
#include "concurrency/lockorder.h"
#include "arch/x86_64/hal/user.h"
#include "arch/x86_64/hal/uaccess_wrap_prims.h"
#include "arch/x86_64/hal/intr.h"
#include "arch/x86_64/hal/apic.h"
#include "arch/x86_64/hal/smp.h"
#include "arch/x86_64/hal/cpu_prims.h"
#include "arch/x86_64/hal/page.h"
#include "arch/x86_64/boot/layout.h"
#include "memory_management/page_alloc/frame.h"
#include "vm/space.h"
#include "vm/mremap.h"
#include "proc/mremap.h"
#include "time/callout.h"
#include "time/epoch.h"
#include "random/random.h"
#include "devices/console/console.h"
#include "lib/string.h"
#include "lib/panic.h"

/* The heap's bound and the mmap area's (proc/proc.h has the
 * layout). */
#define USER_BRK_MAX   (64ull << 20)                        /* bytes of heap */

#define TICK_NS ((uint64_t)TICK_MS * 1000000ull)

static struct thread *me(void) { return thread_self(); }
static uint8_t *scratch(void) { return me()->exec->scratch; }

/* The structure copies, copy_in_scratch and copy_out_scratch, are
 * emitted (syscall/ucopy.c, from syscall/ucopy.lean). */

/* --- Signals: dispositions and masks (stored) ---------------------- */

uint64_t sys_rt_sigaction(uint32_t sig, bool has_act, bool has_oact, uint64_t setsize)
{
    struct proc *p = me()->proc;
    if (p == NULL)
        return ERR(EPERM);
    if (setsize != SIGSET_LEN)
        return ERR(EINVAL);
    struct sigact act = { 0 }, old = { 0 };
    if (has_act)
        memcpy(&act, scratch(), sizeof act);
    adaptive_acquire(&proc_lock);
    /* Emitted (proc/sigtake.c): refused for a number that is no
     * signal, and for a new action for SIGKILL or SIGSTOP. */
    uint64_t r = sig_action_swap(p, sig, has_act, &act, &old);
    adaptive_release(&proc_lock);
    if (r != 0)
        return r;
    if (has_oact)
        memcpy(scratch(), &old, sizeof old);
    return 0;
}

uint64_t sys_rt_sigprocmask(uint32_t how, bool has_set, bool has_oset, uint64_t setsize)
{
    struct thread *t = me();
    if (setsize != SIGSET_LEN)
        return ERR(EINVAL);
    uint64_t old = t->sigmask, set = 0;
    if (has_set) {
        memcpy(&set, scratch(), sizeof set);
        uint64_t r = sigmask_how(t, how, set);       /* emitted: SIGKILL and SIGSTOP never blocked */
        if (r != 0)
            return r;
    }
    if (has_oset)
        memcpy(scratch(), &old, sizeof old);
    return 0;
}

/* --- Limits, the clock, a sleep, uname ------------------------------ */

uint64_t sys_prlimit64(int32_t pid, uint32_t resource, bool has_new, bool has_old)
{
    if (pid < 0)
        return ERR(ESRCH);
    if (pid != 0 && (uint64_t)pid != me()->proc->pid)
        return ERR(EPERM);
    if (resource >= RLIM_NLIMITS)
        return ERR(EINVAL);
    uint64_t lim[2] = { RLIM_INFINITY, RLIM_INFINITY };
    if (resource == RLIMIT_STACK)
        lim[0] = lim[1] = USER_STACK_SIZE;
    else if (resource == RLIMIT_NOFILE)
        lim[0] = lim[1] = FD_MAX;                    /* the table's size, by name (files/fd.h) */
    (void)has_new;                                   /* accept updates without changing the fixed limits */
    if (has_old)
        memcpy(scratch(), lim, sizeof lim);
    return 0;
}

/* Time since boot in ticks of the boot CPU's timer, whose period is
 * TICK_MS: CLOCK_MONOTONIC and CLOCK_BOOTTIME. */
static uint64_t now_ns(void)
{
    return __atomic_load_n(&ccb[0].ticks, __ATOMIC_RELAXED) * TICK_NS;
}

/* CLOCK_REALTIME: the epoch the CMOS clock gave at the tick count's
 * zero (time/epoch.h, written before the other CPUs started and never
 * again) plus the same ticks, so it never goes backwards either.
 * gettimeofday and time are this clock in musl, which asks
 * clock_gettime for them (syscall/ABI.md). Exported (proc/proc.h):
 * the tmpfs's times. */
uint64_t clock_ns(uint64_t clk)
{
    uint64_t ns = now_ns();
    if (clk == CLOCK_REALTIME)
        ns += boot_epoch * 1000000000ull;
    return ns;
}

uint64_t sys_time(void)
{
    uint64_t sec = clock_ns(CLOCK_REALTIME) / 1000000000ull;
    memcpy(scratch(), &sec, sizeof sec);
    return sec;
}

uint64_t sys_timeval(void)
{
    uint64_t ns = clock_ns(CLOCK_REALTIME);
    uint64_t tv[2] = { ns / 1000000000ull, ns % 1000000000ull / 1000 };
    memcpy(scratch(), tv, sizeof tv);
    return 0;
}

uint64_t sys_timezone(void)
{
    memset(scratch(), 0, 8);
    return 0;
}

uint64_t sys_clock_gettime(uint32_t clk)
{
    if (clk != CLOCK_REALTIME && clk != CLOCK_MONOTONIC && clk != CLOCK_BOOTTIME)
        return ERR(EINVAL);
    uint64_t ns = clock_ns(clk);
    uint64_t ts[2] = { ns / 1000000000ull, ns % 1000000000ull };
    memcpy(scratch(), ts, sizeof ts);
    return 0;
}

/* A sleep of `ticks` on a channel of the thread's own, which only the
 * timer and a signal end. A signal ends it with ERESTARTNOHAND and the
 * deadline kept in the thread: a handler run makes the call EINTR
 * (proc/signal.c, which forgets the deadline); otherwise (a stop and
 * a continue, or a signal another thread took) the call is restarted
 * and sleeps to the deadline kept, not for its whole time again, as
 * Linux's restart block does. The deadline is the boot CPU's tick,
 * the clock clock_gettime reads; a timeout counts the sleeping CPU's
 * own ticks, which can run ahead of the boot CPU's (under QEMU each
 * CPU's timer keeps its own pace), so the sleep goes on until the
 * boot CPU's clock has reached the deadline. */
static uint64_t sleep_for(uint64_t ticks)
{
    struct thread *t = me();
    uint64_t deadline = __atomic_load_n(&ccb[0].ticks, __ATOMIC_RELAXED) + ticks;
    struct wchan c = { (uint64_t)t, 2 };
    for (;;) {
        if (sleepq_wait(c, NULL, 0, ticks, 0) == SLEEPQ_INTR) {
            t->sleep_deadline = deadline;
            return ERR(ERESTARTNOHAND);
        }
        uint64_t now = __atomic_load_n(&ccb[0].ticks, __ATOMIC_RELAXED);
        if (now >= deadline)
            return 0;
        ticks = deadline - now;
    }
}

/* The restart of an interrupted sleep: true with *ticks the time left
 * to its deadline (0 when it has passed), the deadline forgotten. */
static bool sleep_resumed(uint64_t *ticks)
{
    struct thread *t = me();
    uint64_t d = t->sleep_deadline, now = __atomic_load_n(&ccb[0].ticks, __ATOMIC_RELAXED);
    if (d == 0)
        return false;
    t->sleep_deadline = 0;
    *ticks = d > now ? d - now : 0;
    return true;
}

uint64_t sys_nanosleep(void)
{
    uint64_t ticks;
    if (sleep_resumed(&ticks))
        return ticks == 0 ? 0 : sleep_for(ticks);
    uint64_t ts[2];
    memcpy(ts, scratch(), sizeof ts);
    if (ts[1] >= 1000000000ull || ts[0] > (uint64_t)1 << 40)
        return ERR(EINVAL);
    uint64_t ns = ts[0] * 1000000000ull + ts[1];
    ticks = (ns + TICK_NS - 1) / TICK_NS;
    ticks += 1;                                      /* the first tick may be partly gone */
    return sleep_for(ticks);
}

/* clock_nanosleep: CLOCK_REALTIME and CLOCK_MONOTONIC both advance
 * with the tick; TIMER_ABSTIME sleeps until the time named on the
 * clock named, nothing if it has passed. */
uint64_t sys_clock_nanosleep(uint32_t clock, uint64_t flags)
{
    if (clock != CLOCK_REALTIME && clock != CLOCK_MONOTONIC)
        return ERR(EINVAL);
    if ((flags & ~(uint64_t)TIMER_ABSTIME) != 0)
        return ERR(EINVAL);
    uint64_t ticks;
    if (sleep_resumed(&ticks))
        return ticks == 0 ? 0 : sleep_for(ticks);
    uint64_t ts[2];
    memcpy(ts, scratch(), sizeof ts);
    if (ts[1] >= 1000000000ull || ts[0] > (uint64_t)1 << 40)
        return ERR(EINVAL);
    uint64_t ns = ts[0] * 1000000000ull + ts[1];
    if (flags & TIMER_ABSTIME) {
        uint64_t now = clock_ns(clock);
        if (ns <= now)
            return 0;
        ns -= now;
    }
    ticks = (ns + TICK_NS - 1) / TICK_NS + 1;
    return sleep_for(ticks);
}

/* --- futex (syscall/ABI.md; PLAN.md decision 12) -------------------- */

/* Both clocks advance with the boot CPU. Keep the deadline across
 * fault retries and saturate valid large times instead of wrapping. */
static bool futex_deadline(uint64_t clock, bool absolute, uint64_t *deadline)
{
    uint64_t ts[2];
    memcpy(ts, scratch(), sizeof ts);
    if (ts[0] > INT64_MAX || ts[1] >= 1000000000ull)
        return false;
    uint64_t ns = ts[0] > (INT64_MAX - ts[1]) / 1000000000ull
                ? INT64_MAX : ts[0] * 1000000000ull + ts[1];
    *deadline = absolute ? ns : clock_ns(clock) + ns;
    return true;
}

static struct vma *lookup(struct mm *, uint64_t);
_Static_assert(_Alignof(struct space) >= 2, "even private futex namespace");

static bool futex_chan(struct mm *m, uint64_t addr, struct wchan *out)
{
    struct vma *v = lookup(m, addr);
    if (!v || v->end - addr < 4)
        return false;
    bool shared = v->vn && (v->flags & MAP_SHARED);
    if (shared && (!(v->vn->obj_id & 1) || v->file_off > (1ull << 63) - (v->end - v->va)))
        panic("invalid shared futex mapping");
    out->a = futex_domain((uintptr_t)m->space, shared ? v->vn->obj_id : 0, shared);
    out->b = futex_offset(addr, v->va, v->file_off, shared);
    return true;
}

static bool futex_keys(bool priv, uint64_t a, uint64_t b, struct wchan *c,
                       struct wchan *d, struct futex_check *check)
{
    struct proc *p = me()->proc;
    *check = (struct futex_check){0};
    if (priv) {
        *c = (struct wchan){ (uintptr_t)p->space, a };
        if (d)
            *d = (struct wchan){ (uintptr_t)p->space, b };
        return true;
    }
    struct mm *m = p->mm;
    adaptive_acquire(&m->lock);
    bool ok = futex_chan(m, a, c) && (!d || futex_chan(m, b, d));
    check->edits = &m->edits;
    check->saved = m->edits;
    adaptive_release(&m->lock);
    return ok;
}

void futex_clear_wake(uint64_t addr)
{
    struct wchan c;
    struct futex_check check;
    if (futex_keys(false, addr, 0, &c, NULL, &check))
        sleepq_wake(c, 1);
}

uint64_t sys_futex(uint64_t w, uint64_t op, uint64_t val, bool timeout, uint64_t a3, uint64_t uaddr2,
                   uint64_t val3, bool bad_word)
{
    struct proc *p = me()->proc;
    if (p == NULL)
        return ERR(EPERM);
    uint32_t cmd = (uint32_t)op & FUTEX_CMD_MASK;
    bool priv = op & FUTEX_PRIVATE_FLAG;
    bool realtime = op & FUTEX_CLOCK_REALTIME;
    uint64_t clock = realtime ? CLOCK_REALTIME : CLOCK_MONOTONIC;
    uint64_t deadline = 0;
    if (timeout && !futex_deadline(clock, cmd == FUTEX_WAIT_BITSET, &deadline))
        return ERR(EINVAL);
    if (realtime && cmd != FUTEX_WAIT_BITSET)
        return ERR(ENOSYS);
    uint32_t mask = cmd == FUTEX_WAIT_BITSET || cmd == FUTEX_WAKE_BITSET
                  ? (uint32_t)val3 : FUTEX_BITSET_MATCH_ANY;
    if (!mask || (w & 3))
        return ERR(EINVAL);
    if (bad_word)
        return ERR(EFAULT);
    struct wchan c;
    struct futex_check check;
    switch (cmd) {
    case FUTEX_WAIT:
    case FUTEX_WAIT_BITSET: {
        if (!w)
            return ERR(EFAULT);
        me()->futex_bitset = mask;
        unsigned tries = 0;
        for (;;) {
            if (!futex_keys(priv, w, 0, &c, NULL, &check))
                return ERR(EFAULT);
            uint64_t ticks = 0;
            if (timeout) {
                uint64_t now = clock_ns(clock);
                if (now >= deadline) {
                    /* Compare under the lock even at expiry. A zero
                     * budget checks the word without moving anyone. */
                    struct futex_batch batch = { .check = check, .addr = w,
                                                 .expected = (uint32_t)val };
                    uint64_t r = sleepq_requeue(c, c, 0, 0, &batch);
                    if (r == ERR(EFAULT) && tries++ < UACCESS_COW_TRIES &&
                        (batch.check.stale || uaccess_fault_in_read((const void *)w, 4)))
                        continue;
                    return r ? r : ERR(ETIMEDOUT);
                }
                ticks = (deadline - now + TICK_NS - 1) / TICK_NS + 1;
            }
            uint64_t r = sleepq_wait_user(c, w, (uint32_t)val, ticks, &check);
            struct thread *t = me();
            if (t->moved_space) {
                space_header_put(t->moved_space);
                t->moved_space = NULL;
            }
            if (r == SLEEPQ_FAULT && tries++ < UACCESS_COW_TRIES &&
                (check.stale || uaccess_fault_in_read((const void *)w, sizeof(uint32_t)) != 0))
                continue;
            switch (r) {
            case SLEEPQ_AGAIN:   return ERR(EAGAIN);
            case SLEEPQ_FAULT:   return ERR(EFAULT);
            case SLEEPQ_TIMEOUT:
                if (clock_ns(clock) < deadline)
                    continue;                       /* a faster local timer */
                return ERR(ETIMEDOUT);
            case SLEEPQ_INTR:
                if (cmd == FUTEX_WAIT_BITSET)
                    return timeout ? ERR(ERESTARTNOHAND) : ERR(ERESTARTSYS);
                return ERR(EINTR);
            default:             return 0;
            }
        }
    }
    case FUTEX_WAKE:
    case FUTEX_WAKE_BITSET: {
        if (!futex_keys(priv, w, 0, &c, NULL, &check))
            return ERR(EFAULT);
        /* Linux tests the signed limit after its first match. */
        uint64_t want = (int32_t)val > 0 ? (uint32_t)val : 1, woken = 0;
        while (want > 0) {
            uint64_t n = want < FUTEX_BATCH ? want : FUTEX_BATCH;
            uint64_t got = sleepq_wake_mask(c, n, mask);
            woken += got;
            if (got < n)
                break;
            want -= got;
        }
        return woken;
    }
    case FUTEX_REQUEUE:
    case FUTEX_CMP_REQUEUE: {
        if (uaddr2 & 3)
            return ERR(EINVAL);
        if (uaddr2 > USER_TOP - 4 || (cmd == FUTEX_CMP_REQUEUE && !w))
            return ERR(EFAULT);
        if (val > (uint64_t)INT32_MAX || a3 > (uint64_t)INT32_MAX)
            return ERR(EINVAL);
        struct wchan d;
        struct space *drops[FUTEX_BATCH];
        unsigned tries = 0;
retry:
        if (!futex_keys(priv, w, uaddr2, &c, &d, &check))
            return ERR(EFAULT);
        struct futex_batch batch = { .check = check, .drops = drops,
            .addr = cmd == FUTEX_CMP_REQUEUE ? w : 0, .expected = (uint32_t)val3 };
        uint64_t nwake = val, nmove = a3, done = 0;
        bool same = wchan_eq(c, d);
        if (same && nwake > THREADS_MAX)
            nwake = THREADS_MAX;
        while (nwake + nmove > 0 || batch.addr) {
            uint64_t kw = nwake < FUTEX_BATCH ? nwake : FUTEX_BATCH;
            bool final = same && kw == nwake;
            uint64_t km = final || nmove < FUTEX_BATCH - kw ? nmove : FUTEX_BATCH - kw;
            uint64_t got = sleepq_requeue(c, d, kw, km, &batch);
            while (batch.count)
                space_header_put(drops[--batch.count]);
            if (IS_ERR(got)) {
                if (got == ERR(EFAULT) && batch.addr && tries++ < UACCESS_COW_TRIES &&
                    (batch.check.stale || uaccess_fault_in_read((const void *)w, 4)))
                    goto retry;
                return got;
            }
            batch.addr = 0;
            done += got;
            if (final || got < kw + km)
                break;
            nwake -= kw;
            nmove -= km;
        }
        return done;
    }
    default:
        return ERR(ENOSYS);                          /* WAKE_OP and the PI forms */
    }
}

static void uts_field(uint8_t *buf, unsigned i, const char *s)
{
    uint64_t n = strlen(s);
    if (n >= UTS_FIELD)
        n = UTS_FIELD - 1;
    memcpy(buf + i * UTS_FIELD, s, n);
}

uint64_t sys_uname(void)
{
    uint8_t *b = scratch();
    memset(b, 0, UTS_LEN);
    uts_field(b, 0, "Punix");
    uts_field(b, 1, "punix");
    uts_field(b, 2, "6.12.0-punix");
    uts_field(b, 3, "#1 SMP Punix");
    uts_field(b, 4, "x86_64");
    uts_field(b, 5, "(none)");
    return 0;
}

/* sched_getaffinity(pid, len) (syscall/ABI.md): nothing pins a user
 * thread, so the mask of any live thread is the online CPUs, 0 up to
 * smp_online() - 1, written into the scratch area as CPUMASK_LEN
 * bytes; the answer is the bytes the dispatcher copies out, len cut
 * to CPUMASK_LEN, at most CPUMASK_LEN. Linux's checks in its order:
 * len (an unsigned int) too short for the online CPUs or not a
 * multiple of 8 is EINVAL; pid (a pid_t) neither 0, the caller, nor
 * a live thread's id is ESRCH. */
_Static_assert(CPUMASK_LEN * 8 >= MAX_CPUS && CPUMASK_LEN <= SCRATCH_LEN, "the mask in the scratch area");
uint64_t sys_sched_getaffinity(uint64_t pid, uint64_t len)
{
    uint32_t l = (uint32_t)len;
    int32_t id = (int32_t)pid;
    uint64_t n = smp_online();
    if ((uint64_t)l * 8 < n || (l & 7) != 0)
        return ERR(EINVAL);
    if (id < 0 || (id != 0 && !proc_thread_live((uint64_t)id)))
        return ERR(ESRCH);
    uint8_t *b = scratch();
    memset(b, 0, CPUMASK_LEN);
    for (uint64_t i = 0; i < n; i++)
        b[i / 8] |= (uint8_t)(1u << (i % 8));
    return l < CPUMASK_LEN ? l : CPUMASK_LEN;
}

/* --- The TLS base, the tid word, the robust list ------------------ */

uint64_t sys_arch_prctl_get_fs(void)
{
    uint64_t v = me()->fs_base;
    memcpy(scratch(), &v, sizeof v);
    return 0;
}

uint64_t sys_arch_prctl(uint64_t code, uint64_t addr)
{
    if (code == ARCH_SET_FS) {
        if (addr >= USER_TOP)
            return ERR(EPERM);
        me()->fs_base = addr;                        /* loaded on the return to ring 3 */
        return 0;
    }
    if (code == ARCH_SET_GS || code == ARCH_GET_GS)
        return ERR(EINVAL);                          /* the user GS base stays 0 */
    return ERR(EINVAL);
}

uint64_t sys_set_tid_address(uint64_t p)
{
    me()->clear_child_tid = p;
    return me()->utid;
}

uint64_t sys_set_robust_list(uint64_t head, uint64_t len)
{
    (void)head; (void)len;                           /* kept nowhere: nothing reads it until futexes */
    return 0;
}

/* --- The heap and the mmap area ------------------------------------- */

/* Pages [va, va + n pages) of S, unmapped, made n zero pages with
 * prot: the page tables first, all of them or none (space_reserve;
 * PLAN.md, m3), then each page a mapping of the zero frame,
 * copy-on-write where prot is writable (space_map_zero). No frame is
 * taken but the tables' (and the zero frame's, once): a page gets
 * its own at its first write, by the fault. False with nothing
 * mapped when the tables or the zero frame cannot be had; nothing is
 * undone, there being nothing made but tables, which stay, empty, as
 * Linux keeps its page tables. */
static bool map_zero_pages(struct space *S, uintptr_t va, uint64_t n, uint64_t prot)
{
    if (!space_reserve(S, va, n))
        return false;                                /* no frames for the page tables: nothing was made (m3) */
    return space_map_zero(S, va, n, prot);
}

/* The reference kernel's refusal at the call (its overcommit
 * heuristic, mode 0): n pages asked writable in one request, more
 * than the machine has frames, without MAP_NORESERVE. Anything
 * smaller is given untouched and its writes find frames or do not
 * (arch/x86_64/hal/user.c, user_fault: SIGKILL). */
static bool overcommitted(uint64_t n, uint64_t prot, uint64_t flags)
{
    return (prot & PROT_WRITE) != 0 && (flags & MAP_NORESERVE) == 0 && n > frame_total;
}

/* Unmap whatever is mapped in [va, va + n pages) and give up the
 * frames: vm's, which knows a shared frame from the space's own
 * (vm/space.h, space_unmap_pages). */
static void unmap_pages(struct space *S, uintptr_t va, uint64_t n)
{
    space_unmap_pages(S, va, n);
    space_trim_range(S, va, n);                      /* and the page tables that emptied (PLAN.md, m3b) */
}

static uint64_t page_up(uint64_t x) { return (x + PAGE_SIZE - 1) & ~(uint64_t)(PAGE_SIZE - 1); }

/* The user half's bookkeeping is under the mm's lock (proc/mm.h):
 * the counters, the reservations, and the sequence of lookups and
 * vm calls each call makes, so two threads mapping at once see one
 * another's work, whether they are of one group or of two groups on
 * one space (clone with CLONE_VM and without CLONE_THREAD: one mm,
 * PLAN.md, m6). The space's lock is taken under it by the vm calls,
 * frame under that. The group's mm is read under no lock: it changes
 * only at exec and at the last thread's exit, each by the group's
 * one remaining thread. */
static struct mm *mm_lock(void)
{
    struct proc *p = me()->proc;
    if (p == NULL)
        return NULL;
    struct mm *m = p->mm;
    adaptive_acquire(&m->lock);
    return m;
}

static void mm_unlock(struct mm *m) { adaptive_release(&m->lock); }

/* prctl. The dispatcher checks the options, arguments and ranges.
 * A full fifteen bytes without a NUL is a successful truncation. */
uint64_t prctl_name_in(uint64_t p)
{
    memset(scratch(), 0, 16);
    uint64_t r = copy_in_str((char *)scratch(), p, 15);
    return r != 0 && r != ERR(E2BIG);
}

uint64_t sys_set_name(void)
{
    struct thread *t = me();
    memcpy(t->comm, scratch(), sizeof t->comm);
    if (t->proc && t->utid == t->proc->pid) {
        adaptive_acquire(&proc_lock);
        memcpy(t->proc->comm, t->comm, sizeof t->comm);
        adaptive_release(&proc_lock);
    }
    return 0;
}

uint64_t sys_get_name(void)
{
    memcpy(scratch(), me()->comm, sizeof me()->comm);
    return 0;
}

uint64_t sys_set_no_new_privs(void)
{
    me()->no_new_privs = true;
    return 0;
}

uint64_t sys_get_no_new_privs(void)
{
    return me()->no_new_privs;
}

uint64_t sys_set_dumpable(uint64_t value)
{
    struct mm *m = mm_lock();
    if (!m)
        return ERR(EPERM);
    m->dumpable = value;
    mm_unlock(m);
    return 0;
}

uint64_t sys_get_dumpable(void)
{
    struct mm *m = mm_lock();
    if (!m)
        return ERR(EPERM);
    uint64_t value = m->dumpable;
    mm_unlock(m);
    return value;
}

/* --- Ordered mappings and private faults               ------------ */

static uint64_t space_prot_of(uint64_t prot)
{
    if (!prot)
        return SPACE_PROT_NONE;
    return (prot & PROT_WRITE) ? SPACE_PROT_W : (prot & PROT_EXEC) ? SPACE_PROT_X : SPACE_PROT_R;
}

static struct vma *lookup(struct mm *m, uint64_t p)
{
    for (struct vma *v = m->head; v; v = v->next) {
        uint64_t tag = vma_classify(v->va, v->end, p);
        if (tag != 3)
            return tag ? v : NULL;
    }
    return NULL;
}

static bool covered(struct mm *m, uint64_t a, uint64_t b)
{
    for (struct vma *v = m->head; v && a < b; v = v->next) {
        if (v->va > a)
            return false;
        if (a < v->end)
            a = v->end;
    }
    return a >= b;
}

static bool contiguous(const struct vma *l, const struct vma *r)
{
    return l->end == r->va && l->prot == r->prot && l->flags == r->flags &&
           l->vn == r->vn && l->handle == r->handle && l->file_end == r->file_end &&
           (!l->vn || l->file_off + (l->end - l->va) == r->file_off);
}

static struct vma slice(struct vma v, uint64_t a, uint64_t b)
{
    if (v.vn)
        v.file_off += a - v.va;
    v.va = a;
    v.end = b;
    return v;
}

static void retire(struct vma **list, struct vma *v)
{
    v->next = *list;
    *list = v;
}

static void count_run(struct vma *last, uint64_t *count, struct vma v)
{
    if (*count && contiguous(last, &v))
        last->end = v.end;
    else {
        *last = v;
        ++*count;
    }
}

/* Only needed within three of the limit. Include merges across
 * either boundary, even if both cuts are in the same record. */
static bool room(struct mm *m, uint64_t a, uint64_t b, const struct vma *in,
                 bool protect, uint64_t prot)
{
    if (m->nvma + 3 <= USER_VMA_MAX)
        return true;
    struct vma last = {0};
    uint64_t count = 0;
    for (struct vma *v = m->head; v; v = v->next) {
        if (v->va < a)
            count_run(&last, &count, slice(*v, v->va, v->end < a ? v->end : a));
        if (v->end <= a)
            continue;
        if (in) {
            count_run(&last, &count, *in);
            in = NULL;
        }
        if (protect && v->va < b) {
            struct vma mid = slice(*v, v->va > a ? v->va : a, v->end < b ? v->end : b);
            mid.prot = prot;
            count_run(&last, &count, mid);
        }
        if (v->end > b)
            count_run(&last, &count, slice(*v, v->va > b ? v->va : b, v->end));
    }
    if (in)
        count_run(&last, &count, *in);
    return count <= USER_VMA_MAX;
}

/* On return all nodes on dead, including unused allocations, belong
 * to the caller for disposal after unlocking. */
static bool edit(struct mm *m, uint64_t a, uint64_t b, const struct vma *in,
                 bool protect, uint64_t prot, struct vma **dead)
{
    if (!room(m, a, b, in, protect, prot))
        return false;
    struct vma *parts[2] = {NULL, NULL}, *add = NULL;
    uint64_t cuts[2] = {a, b};
    for (unsigned i = 0; i < 2; i++) {
        struct vma *v = lookup(m, cuts[i]);
        if (v && vma_classify(v->va, v->end, cuts[i]) == 2) {
            struct vma right = slice(*v, cuts[i], v->end);
            if (!(parts[i] = vma_copy(&right)))
                goto fail;
        }
    }
    if (in && !(add = vma_copy(in)))
        goto fail;
    uint64_t pages = (b - a) / PAGE_SIZE;
    struct space *s = m->space;
    /* Exec builds metadata before the first PTE. Even a very large
     * bss needs no page tables until its first fault. */
    bool image = in && (in->flags & (VMA_IMAGE | VMA_STACK));
    bool zero = in && !image && !in->vn && in->prot;
    if (zero && (!space_zero_frame() || !space_reserve(s, a, pages)))
        goto fail;
    if (protect && prot) {
        for (struct vma *v = m->head; v && v->va < b; v = v->next) {
            if (v->end <= a)
                continue;
            uint64_t lo = a > v->va ? a : v->va, hi = b < v->end ? b : v->end;
            uint64_t n = (hi - lo) / PAGE_SIZE;
            if ((prot & PROT_WRITE) && !(v->prot & PROT_WRITE) &&
                (!(v->flags & VMA_MAYWRITE) || overcommitted(n, prot, v->flags)))
                goto fail;
            if (!v->vn && !(v->flags & VMA_IMAGE) && !v->prot && (!space_zero_frame() || !space_reserve(s, lo, n)))
                goto fail;
        }
    }

    if (m->edits >= UINT64_MAX - 1)
        panic("mm edit sequence overflow");
    __atomic_add_fetch(&m->edits, 1, __ATOMIC_SEQ_CST);
    struct vma **at = &m->head, *prev = NULL;
    while (*at && (*at)->end <= a) {
        prev = *at;
        at = &prev->next;
    }
    struct vma **mid = at;
    for (unsigned i = 0; i < 2; i++) {
        while (*at && (*at)->end <= cuts[i])
            at = &(*at)->next;
        if (parts[i]) {
            struct vma *v = *at;
            rmap_link(m, parts[i], v);
            parts[i]->next = v->next;
            v->next = parts[i];
            v->end = cuts[i];
            at = &v->next;
            m->nvma++;
            if (!i)
                prev = v;
        }
        if (!i)
            mid = at;
    }
    if (protect) {
        for (struct vma *v = *mid; v && v->va < b; v = v->next) {
            if (v->prot == prot)
                continue;
            bool shared = v->vn && (v->flags & MAP_SHARED);
            if (shared && (prot & PROT_WRITE) && v->vn->ops->page_dirty) {
                struct page_cache *c = v->vn->cache;
                adaptive_acquire(c->lock);
                v->vn->ops->page_dirty(v->vn);
                adaptive_release(c->lock);
            }
            uint64_t sp = space_prot_of(prot);
            if (shared && (prot & PROT_WRITE) && v->vn->ops->page_expose)
                sp = SPACE_PROT_R; /* first write takes the object lock */
            for (uint64_t p = v->va; p < v->end; ) {
                uint64_t q = space_next_mapped(s, p, v->end);
                if (!v->vn && !(v->flags & VMA_IMAGE) && prot && p < q &&
                    !space_map_zero(s, p, (q - p) / PAGE_SIZE, sp))
                    panic("mprotect lost reserved tables");
                if (q == v->end)
                    break;
                space_protect_user(s, q, sp, shared);
                p = q + PAGE_SIZE;
            }
            v->prot = prot;
        }
    } else {
        if (zero)
            space_remap_zero(s, a, pages, space_prot_of(in->prot));
        else if (!image && (!in || a >= m->mmap_next))
            unmap_pages(s, a, pages);
        while (*mid && (*mid)->va < b) {
            struct vma *v = *mid;
            *mid = v->next;
            rmap_remove(v, NULL);
            retire(dead, v);
            m->nvma--;
        }
        if (add) {
            rmap_link(m, add, NULL);
            add->next = *mid;
            *mid = add;
            m->nvma++;
        }

    }
    struct vma *v = prev ? prev : *mid;
    while (v && v->next && v->end <= b) {
        struct vma *r = v->next;
        if (!contiguous(v, r)) {
            v = r;
            continue;
        }
        v->end = r->end;
        v->next = r->next;
        rmap_remove(r, v);
        retire(dead, r);
        m->nvma--;
    }
    __atomic_add_fetch(&m->edits, 1, __ATOMIC_SEQ_CST);
    return true;
fail:
    if (protect && prot)
        space_trim_range(m->space, a, (b - a) / PAGE_SIZE);
    for (unsigned i = 0; i < 2; i++)
        if (parts[i])
            retire(dead, parts[i]);
    if (add)
        retire(dead, add);
    return false;
}

/* Single owner, no public mmap accounting. Failure after
 * any number of splices unwinds through mm_put. */
bool mm_image_insert(struct mm *m, const struct vma *v)
{
    struct vma *dead = NULL;
    adaptive_acquire(&m->lock);
    bool ok = edit(m, v->va, v->end, v, false, 0, &dead);
    mm_unlock(m);
    vma_drain(dead);
    return ok;
}

uint64_t sys_brk(uint64_t addr)
{
    struct mm *m = mm_lock();
    if (!m)
        return ERR(EPERM);
    struct vma *dead = NULL;
    if (addr && addr >= m->brk_start && addr <= m->brk_start + USER_BRK_MAX &&
        addr <= USER_MMAP_TOP) {
        uint64_t a = page_up(m->brk), b = page_up(addr);
        struct vma heap = { .va = a, .end = b, .prot = PROT_READ | PROT_WRITE,
            .flags = MAP_PRIVATE | MAP_ANONYMOUS | VMA_HEAP | VMA_MAYWRITE };
        if (a == b || (a < b ? edit(m, a, b, &heap, false, 0, &dead) :
                               edit(m, b, a, NULL, false, 0, &dead)))
            m->brk = addr;
    }
    uint64_t result = m->brk;
    mm_unlock(m);
    vma_drain(dead);
    return result;
}

static bool same_record(const struct vma *v, const struct vma *snap)
{
    return v && v->va == snap->va && v->end == snap->end && v->prot == snap->prot &&
           v->flags == snap->flags && v->vn == snap->vn && v->handle == snap->handle &&
           v->file_off == snap->file_off && v->file_end == snap->file_end;
}

static bool dying(void)
{
    struct proc *p = me()->proc;
    return p && (__atomic_load_n(&p->pending, __ATOMIC_ACQUIRE) ||
                 __atomic_load_n(&p->group_exit, __ATOMIC_ACQUIRE) ||
                 __atomic_load_n(&p->exec_pending, __ATOMIC_ACQUIRE));
}

static struct frame *fault_frame(void)
{
    return __atomic_load_n(&frame_nfree, __ATOMIC_RELAXED) > USER_FRAME_RESERVE ?
           frame_alloc(FRAME_OWNER_USER) : FRAME_NONE;
}

static uint64_t fault_attempt(struct mm *m, uintptr_t page, uint64_t kind)
{
    lockorder_pager();
    struct space *s = m->space;
    uint64_t need = kind & SPACE_FAULT_WRITE ? PROT_WRITE :
                    kind & SPACE_FAULT_EXEC ? PROT_EXEC : PROT_READ;
    for (;;) {
        if (dying())
            return SPACE_FAULT_INTERRUPTED;
        adaptive_acquire(&m->lock);
        struct vma *v = lookup(m, page);
        if (!v || !(v->prot & need)) {
            uint64_t r = v ? SPACE_FAULT_DENIED : SPACE_FAULT_NO;
            mm_unlock(m);
            return r;
        }
        uint64_t r = space_fault(s, page, kind);
        if (r == SPACE_FAULT_NO && (kind & SPACE_FAULT_WRITE) && v->vn &&
            (v->flags & MAP_SHARED) && v->vn->ops->page_expose) {
            struct page_cache *c = v->vn->cache;
            adaptive_acquire(c->lock);
            if (c->invalidating) {
                uint64_t seq = c->seq;
                struct vnode *held = vnode_get(v->vn);
                adaptive_release(c->lock);
                mm_unlock(m);
                cache_wait(c, seq);
                vnode_put(held);
                continue;
            }
            v->vn->ops->page_expose(v->handle, v->file_off + page - v->va);
            adaptive_release(c->lock);
            space_protect_user(s, page, SPACE_PROT_W, true);
            mm_unlock(m);
            return SPACE_FAULT_OK;
        }
        if (r != SPACE_FAULT_ABSENT || !v->vn) {
            if (r == SPACE_FAULT_ABSENT)
                r = map_zero_pages(s, page, 1, space_prot_of(v->prot)) ?
                    space_fault(s, page, kind) : SPACE_FAULT_NOMEM;
            mm_unlock(m);
            return r;
        }
        struct vma snap = *v;
        snap.next = NULL;
        struct vnode *vn = snap.vn;
        struct page_cache *c = vn->cache;
        uint64_t epoch = 0, edits = m->edits;
        if (c) {
            adaptive_acquire(c->lock);
            if (c->invalidating) {
                uint64_t seq = c->seq;
                vnode_get(vn);
                adaptive_release(c->lock);
                mm_unlock(m);
                cache_wait(c, seq);
                vnode_put(vn);
                continue;
            }
            epoch = c->epoch;
            adaptive_release(c->lock);
        }
        vma_pin(&snap);
        mm_unlock(m);

        lockorder_pager();
        uint64_t off = snap.file_off + (page - snap.va);
        bool shared = snap.flags & MAP_SHARED;
        bool clipped = snap.file_end > off && snap.file_end - off < PAGE_SIZE;
        struct frame *f = NULL;
        struct page_info info = {0};
        uint64_t err = 0;
        bool cached = false;
        if (c) {
            adaptive_acquire(c->lock);
            if (rmap_current(epoch, c->epoch, c->invalidating) && off < vn->size) {
                info.valid = vn->size - off;
                err = vn->ops->page_fetch ? vn->ops->page_fetch(snap.handle, off, &f) :
                                            vn->ops->page_get(vn, off, shared, &f);
                cached = f != NULL;
            }
            adaptive_release(c->lock);
        }
        if (!err && (!c || (info.valid && (!f || clipped)))) {
            struct frame *src = f;
            f = fault_frame();
            if (!f)
                err = ERR(ENOMEM);
            else if (!c)
                err = vn->ops->page_read(vn, snap.handle, off, f, &info);
            else if (src) {
                for (unsigned i = 0; i < PAGE_SIZE; i++)
                    ((uint8_t *)frame_virt(f))[i] =
                        __atomic_load_n((uint8_t *)frame_virt(src) + i, __ATOMIC_RELAXED);
            } else
                memset(frame_virt(f), 0, PAGE_SIZE);
            if (src)
                frame_drop(src);
            if (!err && clipped) {
                uint64_t keep = snap.file_end - off;
                memset((uint8_t *)frame_virt(f) + keep, 0, PAGE_SIZE - keep);
            }
        }

        adaptive_acquire(&m->lock);
        if (c)
            adaptive_acquire(c->lock);
        uint64_t old;
        bool current = (!c || (rmap_current(epoch, c->epoch, c->invalidating) &&
                               (off < vn->size) == (info.valid != 0))) &&
                       edits == m->edits && same_record(lookup(m, page), &snap) &&
                       !space_lookup(s, page, &old);
        bool data = !err && info.valid && off < snap.file_end;
        switch (pager_decide(current, data)) {
        case 0:
            break;  /* stale, including stale errors */
        case 1:
            if (shared && (snap.prot & PROT_WRITE)) {
                if (!vn->ops->page_expose)
                    vn->ops->page_dirty(vn);
                else if (!(kind & SPACE_FAULT_WRITE))
                    snap.prot &= ~PROT_WRITE;
            }
            r = space_try_map(s, page, f, space_file_prot(space_prot_of(snap.prot), shared,
                              pager_cacheable(cached, clipped)));
            if (r == SPACE_FAULT_OK && shared && (snap.prot & PROT_WRITE) && vn->ops->page_expose)
                vn->ops->page_expose(snap.handle, off);
            break;
        case 2:
            r = err == ERR(ENOMEM) ? SPACE_FAULT_NOMEM :
                err == ERR(EINTR) && dying() ? SPACE_FAULT_INTERRUPTED : SPACE_FAULT_BUS;
            break;
        default:
            panic("pager_decide: invalid result");
        }
        if (c)
            adaptive_release(c->lock);
        mm_unlock(m);
        if (f && r != SPACE_FAULT_OK)
            frame_drop(f);
        vma_drop(&snap);
        /* A prefault for copyout needs the COW step too. */
        if (r != SPACE_FAULT_ABSENT &&
            !(r == SPACE_FAULT_OK && cached && !clipped && !shared &&
              (kind & SPACE_FAULT_WRITE)))
            return r;
        r = space_fault(s, page, kind);
        if (r == SPACE_FAULT_NO && (kind & SPACE_FAULT_WRITE))
            continue;
        if (r != SPACE_FAULT_ABSENT)
            return r == SPACE_FAULT_NO ? SPACE_FAULT_DENIED : r;
    }
}

uint64_t proc_fault(struct mm *m, uintptr_t page, uint64_t kind)
{
    uint64_t r = fault_attempt(m, page, kind);
    if (r == SPACE_FAULT_NOMEM && frame_reclaim(USER_FRAME_RESERVE, NULL))
        r = fault_attempt(m, page, kind);
    return r;
}

bool proc_fault_in(uintptr_t va, uint64_t n, uint64_t kind)
{
    lockorder_pager();
    if (!n)
        return true;
    if (va >= USER_TOP || n > USER_TOP - va)
        return false;
    struct thread *t = me();
    for (uintptr_t p = va & ~(PAGE_SIZE - 1); p < va + n; p += PAGE_SIZE) {
        if (dying())
            return false;
        uint64_t r = space_fault_in(t->space, p, PAGE_SIZE, kind, NULL);
        if ((r == SPACE_FAULT_ABSENT || r == SPACE_FAULT_NOMEM ||
             (r == SPACE_FAULT_NO && (kind & SPACE_FAULT_WRITE))) && t->proc)
            r = proc_fault(t->proc->mm, p, kind);
        if (r != SPACE_FAULT_OK)
            return false;
    }
    return true;
}

uint64_t sys_mmap(uint64_t addr, uint64_t len, uint64_t prot, uint64_t flags, uint32_t fd, uint64_t off)
{
    bool anon = flags & MAP_ANONYMOUS, fixed = flags & MAP_FIXED;
    if (off & (PAGE_SIZE - 1))
        return ERR(EINVAL);
    struct file *f = anon ? NULL : fd_file(fd);
    if (!anon && !f)
        return ERR(EBADF);
    uint64_t r = ERR(EINVAL);
    struct vma *dead = NULL;
    if (f && file_is_path(f)) {
        r = ERR(EBADF);
        goto out;
    }
    if (!len || (prot & ~7ull) || !(flags & (MAP_SHARED | MAP_PRIVATE)) ||
        (flags & MAP_SHARED && flags & MAP_PRIVATE) || (fixed && (addr & (PAGE_SIZE - 1))))
        goto out;
    if (len > USER_TOP) {
        r = ERR(ENOMEM);
        goto out;
    }
    uint64_t size = page_up(len), pages = size / PAGE_SIZE;
    if (fixed && (addr >= USER_TOP || size > USER_TOP - addr))
        goto out;
    if (f) {
        if (off >= (1ull << 63) || size > (1ull << 63) - off) {
            r = ERR(EOVERFLOW);
            goto out;
        }
        if (!vma_access(file_readable(f), file_writable(f), (flags & MAP_SHARED) && (prot & PROT_WRITE))) {
            r = ERR(EACCES);
            goto out;
        }
        if ((f->flags & FILE_STREAM) || !f->v || !S_ISREG(f->v->mode) || !f->v->ops->page_read ||
            ((flags & MAP_SHARED) && !f->v->ops->page_get && !f->v->ops->page_map)) {
            r = ERR(ENODEV);
            goto out;
        }
    }
    if ((prot & PROT_WRITE) && (prot & PROT_EXEC)) {
        r = ERR(EPERM);
        goto out;
    }
    if (f && f->v->ops->page_map) {
        r = f->v->ops->page_map(f, flags & MAP_SHARED, prot & PROT_WRITE);
        if (r)
            goto out;
        r = ERR(EINVAL);
    }
    struct mm *m = mm_lock();
    if (!m) {
        r = ERR(EPERM);
        goto out;
    }
    if (fixed) {
        if (addr < m->mmap_next || addr + size > USER_MMAP_TOP || !covered(m, addr, addr + size))
            goto unlock;
    } else {
        uint64_t floor = m->brk_start + USER_BRK_MAX;
        r = ERR(ENOMEM);
        if (m->mmap_next < floor || size > m->mmap_next - floor)
            goto unlock;
        addr = m->mmap_next - size;
    }
    struct vma v = {
        .va = addr, .end = addr + size, .prot = prot ? prot | PROT_READ : 0,
        .flags = (flags & (MAP_PRIVATE | MAP_SHARED | MAP_ANONYMOUS | MAP_NORESERVE)) |
                 (f && (flags & MAP_SHARED) && (!file_writable(f) ||
                  (!f->v->ops->page_dirty && !f->v->ops->page_expose)) ? 0 : VMA_MAYWRITE),
        .vn = f ? f->v : NULL, .handle = f && (file_writable(f) || f->v->ops->page_handle) ? f : NULL,
        .file_off = f ? off : 0, .file_end = f ? UINT64_MAX : 0
    };
    r = ERR(ENOMEM);
    if (!overcommitted(pages, prot, flags) && edit(m, addr, addr + size, &v, false, 0, &dead)) {
        if (!fixed) {
            m->mmap_next = addr;
            if (prot)
                m->mmap_pages += pages;
        }
        r = addr;
    }
unlock:
    mm_unlock(m);
out:
    vma_drain(dead);
    if (f)
        file_put(f);
    return r;
}

uint64_t sys_munmap(uint64_t addr, uint64_t len)
{
    if ((addr & (PAGE_SIZE - 1)) || !len || addr >= USER_TOP || len > USER_TOP - addr)
        return ERR(EINVAL);
    struct mm *m = mm_lock();
    if (!m)
        return ERR(EPERM);
    struct vma *dead = NULL;
    bool ok = edit(m, addr, addr + page_up(len), NULL, false, 0, &dead);
    mm_unlock(m);
    vma_drain(dead);
    return ok ? 0 : ERR(ENOMEM);
}

uint64_t sys_mprotect(uint64_t addr, uint64_t len, uint64_t prot)
{
    if ((addr & (PAGE_SIZE - 1)) || (prot & ~7ull))
        return ERR(EINVAL);
    if (addr >= USER_TOP || len > USER_TOP - addr)
        return ERR(ENOMEM);
    if ((prot & PROT_WRITE) && (prot & PROT_EXEC))
        return ERR(EPERM);
    if (!len)
        return 0;
    struct mm *m = mm_lock();
    if (!m)
        return ERR(EPERM);
    uint64_t b = addr + page_up(len);
    struct vma *dead = NULL;
    if (prot & PROT_WRITE) {
        for (struct vma *v = m->head; v && v->va < b; v = v->next)
            if (addr < v->end && !(v->flags & VMA_MAYWRITE)) {
                mm_unlock(m);
                return ERR(EACCES);
            }
    }
    bool ok = covered(m, addr, b) && edit(m, addr, b, NULL, true, prot ? prot | PROT_READ : 0, &dead);
    mm_unlock(m);
    vma_drain(dead);
    return ok ? 0 : ERR(ENOMEM);
}

/* Pin one description at a time. The next lookup starts at the
 * saved end even if the daemon changed the calling address space. */
static uint64_t sys_msync(uint64_t addr, uint64_t len, uint32_t flags)
{
    enum { ASYNC = 1, INVALIDATE = 2, SYNC = 4 };
    if ((addr & (PAGE_SIZE - 1)) || (flags & ~(ASYNC | INVALIDATE | SYNC)) ||
        ((flags & ASYNC) && (flags & SYNC)))
        return ERR(EINVAL);
    if (!len)
        return 0;
    if (addr >= USER_TOP || len > USER_TOP - addr)
        return ERR(ENOMEM);
    uint64_t end = addr + page_up(len), result = 0;
    while (addr < end) {
        struct mm *m = mm_lock();
        if (!m)
            return ERR(EPERM);
        struct vma *v = m->head;
        while (v && v->end <= addr)
            v = v->next;
        struct file *f = NULL;
        uint64_t lo = 0, hi = 0;
        for (; addr < end && v && v->va < end; v = v->next) {
            if (addr < v->va) {
                result = ERR(ENOMEM);
                addr = v->va;
            }
            uint64_t start = addr;
            addr = v->end < end ? v->end : end;
            if ((flags & SYNC) && (v->flags & MAP_SHARED) && v->vn && v->vn->ops->page_sync) {
                f = file_get(v->handle);
                lo = v->file_off + start - v->va;
                hi = lo + (addr - start);
                break;
            }
        }
        mm_unlock(m);
        if (!f)
            return addr < end ? ERR(ENOMEM) : result;
        uint64_t r = f->v->ops->page_sync(f, lo, hi);
        file_put(f);
        if (r)
            return r;
    }
    return result;
}

uint64_t sys_madvise(uint64_t addr, uint64_t len, uint64_t advice, bool sync)
{
    if (sync)
        return sys_msync(addr, len, advice);
    if ((addr & (PAGE_SIZE - 1)) || addr >= USER_TOP || len > USER_TOP - addr)
        return ERR(EINVAL);
    if (advice != MADV_NORMAL && advice != MADV_DONTNEED && advice != MADV_FREE)
        return ERR(EINVAL);
    struct mm *m = mm_lock();
    if (!m)
        return ERR(EPERM);
    uint64_t b = addr + page_up(len);
    uint64_t r = covered(m, addr, b) ? 0 : ERR(ENOMEM);
    for (struct vma *v = m->head; v && v->va < b && advice == MADV_DONTNEED; v = v->next) {
        uint64_t a = addr > v->va ? addr : v->va, end = b < v->end ? b : v->end;
        if (a >= end)
            continue;
        if (v->vn) {
            unmap_pages(m->space, a, (end - a) / PAGE_SIZE);
            continue;
        }
        while ((a = space_next_mapped(m->space, a, end)) < end) {
            if (!space_zero_frame()) {
                r = ERR(ENOMEM);
                break;
            }
            uint64_t n = 1, cur;
            while (n < SPACE_RUN_MAX && a + n * PAGE_SIZE < end &&
                   space_lookup(m->space, a + n * PAGE_SIZE, &cur))
                n++;
            space_zero_run(m->space, a, n);
            a += n * PAGE_SIZE;
        }
    }
    mm_unlock(m);
    return r;
}

static bool mremap_has_vma(struct mm *m, uint64_t a, uint64_t b)
{
    for (struct vma *v = m->head; v && v->va < b; v = v->next)
        if (v->end > a)
            return true;
    return false;
}

static bool mremap_pre_reserve(struct space *s, uint64_t old_addr, uint64_t dst_addr, uint64_t move_len)
{
    uint64_t npages = move_len / PAGE_SIZE;
    uint64_t off = 0;
    while (off < npages) {
        uintptr_t p = space_next_mapped(s, old_addr + (off << PAGE_SHIFT), old_addr + move_len);
        off = (p - old_addr) >> PAGE_SHIFT;
        if (off >= npages)
            break;
        uint64_t k = npages - off;
        if (k > SPACE_RUN_MAX)
            k = SPACE_RUN_MAX;
        if (!space_reserve(s, dst_addr + (off << PAGE_SHIFT), k)) {
            space_trim_range(s, dst_addr, npages);
            return false;
        }
        off += k;
    }
    return true;
}

static void mremap_coalesce(struct mm *m, uint64_t lo, uint64_t hi, struct vma **dead)
{
    struct vma *v = m->head;
    while (v && v->next && v->va <= hi) {
        struct vma *r = v->next;
        if (v->end >= lo && contiguous(v, r)) {
            v->end = r->end;
            v->next = r->next;
            rmap_remove(r, v);
            retire(dead, r);
            m->nvma--;
            continue;
        }
        v = r;
    }
}

uint64_t sys_mremap(uint64_t old_addr, uint64_t old_size, uint64_t new_size,
                    uint64_t flags, uint64_t new_addr)
{
    uint64_t verr = mremap_validate(old_addr, old_size, new_size, flags, new_addr);
    if (verr != 0)
        return verr;
    uint64_t old_len = page_up(old_size);
    uint64_t new_len = page_up(new_size);
    struct mm *m = mm_lock();
    if (!m)
        return ERR(EPERM);
    struct vma *dead = NULL;
    uint64_t r = ERR(ENOMEM);
    struct vma *v = lookup(m, old_addr);
    uint64_t floor = m->brk_start + USER_BRK_MAX;
    uint64_t gap_free = 0;
    if (v && old_len > 0 && new_len > old_len && old_addr + old_len == v->end &&
        !(v->flags & (VMA_IMAGE | VMA_STACK))) {
        uint64_t lim = (v->flags & VMA_HEAP) ? floor : USER_MMAP_TOP;
        if (old_addr <= lim && new_len <= lim - old_addr &&
            (!v->next || old_addr + new_len <= v->next->va))
            gap_free = 1;
    }
    uint64_t fixed_ok = (new_addr >= floor && new_addr < USER_MMAP_TOP &&
                         new_len <= USER_MMAP_TOP - new_addr) ? 1 : 0;
    uint64_t act = mremap_plan(old_addr, old_len, new_len, flags,
                               v != NULL ? 1 : 0,
                               v ? v->va : 0,
                               v ? v->end : 0,
                               (v && (v->flags & MAP_SHARED)) ? 1 : 0,
                               (v && v->vn) ? 1 : 0,
                               (v && v->vn) ? v->file_off : 0,
                               gap_free, fixed_ok);
    switch (act) {
    case MREMAP_ACT_ERR_EFAULT:
        r = ERR(EFAULT);
        goto unlock;
    case MREMAP_ACT_ERR_EINVAL:
        r = ERR(EINVAL);
        goto unlock;
    case MREMAP_ACT_ERR_ENOMEM:
        r = ERR(ENOMEM);
        goto unlock;
    case MREMAP_ACT_NOOP:
        r = old_addr;
        goto unlock;
    case MREMAP_ACT_SHRINK:
        r = edit(m, old_addr + new_len, old_addr + old_len, NULL, false, 0, &dead)
            ? old_addr : ERR(ENOMEM);
        goto unlock;
    case MREMAP_ACT_GROW_INPLACE: {
        uint64_t ext_va = old_addr + old_len;
        uint64_t ext_len = new_len - old_len;
        uint64_t ext_pages = ext_len / PAGE_SIZE;
        if (!v->vn && overcommitted(ext_pages, v->prot, v->flags)) {
            r = ERR(ENOMEM);
            goto unlock;
        }
        bool zero = !v->vn && !(v->flags & (VMA_IMAGE | VMA_STACK)) && v->prot != 0;
        if (zero && (!space_zero_frame() || !space_reserve(m->space, ext_va, ext_pages))) {
            r = ERR(ENOMEM);
            goto unlock;
        }
        if (m->edits >= UINT64_MAX - 1)
            panic("mm edit sequence overflow");
        __atomic_add_fetch(&m->edits, 1, __ATOMIC_SEQ_CST);
        if (zero && !space_map_zero(m->space, ext_va, ext_pages, space_prot_of(v->prot)))
            panic("mremap grow lost reserved tables");
        v->end = old_addr + new_len;
        if (v->next && contiguous(v, v->next)) {
            struct vma *nxt = v->next;
            v->end = nxt->end;
            v->next = nxt->next;
            rmap_remove(nxt, v);
            retire(&dead, nxt);
            m->nvma--;
        }
        if (v->prot)
            m->mmap_pages += ext_pages;
        __atomic_add_fetch(&m->edits, 1, __ATOMIC_SEQ_CST);
        r = old_addr;
        goto unlock;
    }
    case MREMAP_ACT_MOVE_AUTO:
    case MREMAP_ACT_MOVE_FIXED: {
        bool is_fixed = (act == MREMAP_ACT_MOVE_FIXED);
        bool dontunmap = (flags & MREMAP_DONTUNMAP) != 0;
        bool is_file = v->vn != NULL;
        uint64_t src_prot = v->prot;
        uint64_t src_flags = v->flags;
        uint64_t move_len = old_len < new_len ? old_len : new_len;
        uint64_t dst_addr;
        if (is_fixed) {
            dst_addr = new_addr;
        } else {
            if (m->mmap_next < floor || new_len > m->mmap_next - floor) {
                r = ERR(ENOMEM);
                goto unlock;
            }
            dst_addr = m->mmap_next - new_len;
        }
        uint64_t add_pages = dontunmap ? new_len / PAGE_SIZE
                             : (new_len > old_len ? (new_len - old_len) / PAGE_SIZE : 0);
        if (!is_file && add_pages > 0 && overcommitted(add_pages, src_prot, src_flags)) {
            r = ERR(ENOMEM);
            goto unlock;
        }

        /* Build sorted, deduplicated cut points for [old_addr, old_addr + old_len)
         * and [dst_addr, dst_addr + new_len) so splits inside a single VMA compose. */
        uint64_t cuts[4];
        unsigned ncuts = 0;
        if (!dontunmap && old_len > 0) {
            uint64_t raw[4];
            if (old_addr + old_len <= dst_addr) {
                raw[0] = old_addr; raw[1] = old_addr + old_len;
                raw[2] = dst_addr; raw[3] = dst_addr + new_len;
            } else {
                raw[0] = dst_addr; raw[1] = dst_addr + new_len;
                raw[2] = old_addr; raw[3] = old_addr + old_len;
            }
            for (unsigned i = 0; i < 4; i++)
                if (ncuts == 0 || raw[i] != cuts[ncuts - 1])
                    cuts[ncuts++] = raw[i];
        } else {
            cuts[0] = dst_addr;
            cuts[1] = dst_addr + new_len;
            ncuts = 2;
        }

        struct vma *parts[4] = {NULL, NULL, NULL, NULL};
        struct vma *dst_node = NULL;
        uint64_t nparts = 0;
        bool zero_grow = !is_file && !(src_flags & (VMA_IMAGE | VMA_STACK)) &&
                         src_prot != 0 && new_len > old_len && old_len > 0;
        bool zero_dontunmap = dontunmap && !(src_flags & (VMA_IMAGE | VMA_STACK)) &&
                              src_prot != 0;
        bool rsv_grow = false, rsv_dontunmap = false;

        for (unsigned i = 0; i < ncuts; i++) {
            struct vma *w = lookup(m, cuts[i]);
            if (w && vma_classify(w->va, w->end, cuts[i]) == 2) {
                struct vma right = slice(*w, cuts[i], w->end);
                parts[i] = vma_copy(&right);
                if (!parts[i])
                    goto move_fail;
                nparts++;
            }
        }
        if (m->nvma + (dontunmap || old_len == 0 ? nparts + 1 : nparts) > USER_VMA_MAX)
            goto move_fail;

        struct vma dst_val = *v;
        dst_val.va = dst_addr;
        dst_val.end = dst_addr + new_len;
        dst_val.flags &= ~(uint64_t)(VMA_HEAP | VMA_STACK);
        dst_val.file_off = mremap_new_file_off(is_file ? 1 : 0, v->file_off, old_addr, v->va);
        dst_val.next = NULL;
        dst_node = vma_copy(&dst_val);
        if (!dst_node)
            goto move_fail;

        if ((zero_grow || zero_dontunmap) && !space_zero_frame())
            goto move_fail;
        if (zero_grow) {
            if (!space_reserve(m->space, dst_addr + old_len, (new_len - old_len) / PAGE_SIZE))
                goto move_fail;
            rsv_grow = true;
        }
        if (zero_dontunmap) {
            if (!space_reserve(m->space, old_addr, old_len / PAGE_SIZE))
                goto move_fail;
            rsv_dontunmap = true;
        }

        bool has_dst = is_fixed && mremap_has_vma(m, dst_addr, dst_addr + new_len);
        if (move_len > 0) {
            if (has_dst) {
                if (!mremap_pre_reserve(m->space, old_addr, dst_addr, move_len))
                    goto move_fail;
                space_unmap_pages(m->space, dst_addr, new_len / PAGE_SIZE);
                if (!space_move_pages(m->space, old_addr, dst_addr, move_len / PAGE_SIZE))
                    panic("mremap fixed lost reserved tables");
            } else {
                if (!space_move_pages(m->space, old_addr, dst_addr, move_len / PAGE_SIZE))
                    goto move_fail;
            }
        } else if (has_dst) {
            unmap_pages(m->space, dst_addr, new_len / PAGE_SIZE);
        }

        /* Commit VMA list and rmap links (cannot fail). */
        if (m->edits >= UINT64_MAX - 1)
            panic("mm edit sequence overflow");
        __atomic_add_fetch(&m->edits, 1, __ATOMIC_SEQ_CST);

        struct vma **at = &m->head;
        for (unsigned i = 0; i < ncuts; i++) {
            while (*at && (*at)->end <= cuts[i])
                at = &(*at)->next;
            if (parts[i]) {
                struct vma *w = *at;
                rmap_link(m, parts[i], w);
                parts[i]->next = w->next;
                w->next = parts[i];
                w->end = cuts[i];
                at = &w->next;
                m->nvma++;
            }
        }

        /* Link dst_node BEFORE removing src_vma so file-backed rmap sweep debt
         * is inherited without any unlinked window. */
        struct vma *src_vma = lookup(m, old_addr);
        struct vma *rmap_src = mremap_rmap_inherit(is_file ? 1 : 0, move_len) ? src_vma : NULL;
        rmap_link(m, dst_node, rmap_src);

        /* Splice dst_node into [dst_addr, dst_addr + new_len), removing any overwritten VMAs. */
        struct vma **dp = &m->head;
        while (*dp && (*dp)->end <= dst_addr)
            dp = &(*dp)->next;
        while (*dp && (*dp)->va < dst_addr + new_len) {
            struct vma *w = *dp;
            *dp = w->next;
            rmap_remove(w, NULL);
            retire(&dead, w);
            m->nvma--;
        }
        dst_node->next = *dp;
        *dp = dst_node;
        m->nvma++;

        /* Remove [old_addr, old_addr + old_len) unless MREMAP_DONTUNMAP or old_len == 0. */
        if (!dontunmap && old_len > 0) {
            struct vma **sp = &m->head;
            while (*sp && (*sp)->end <= old_addr)
                sp = &(*sp)->next;
            while (*sp && (*sp)->va < old_addr + old_len) {
                struct vma *w = *sp;
                *sp = w->next;
                rmap_remove(w, NULL);
                retire(&dead, w);
                m->nvma--;
            }
        }

        if (zero_grow && !space_map_zero(m->space, dst_addr + old_len,
                                         (new_len - old_len) / PAGE_SIZE,
                                         space_prot_of(src_prot)))
            panic("mremap move grow lost reserved tables");
        if (zero_dontunmap && !space_map_zero(m->space, old_addr,
                                              old_len / PAGE_SIZE,
                                              space_prot_of(src_prot)))
            panic("mremap dontunmap lost reserved tables");

        if (!dontunmap && old_len > 0) {
            if (old_len > move_len)
                unmap_pages(m->space, old_addr + move_len, (old_len - move_len) / PAGE_SIZE);
            space_trim_range(m->space, old_addr, move_len / PAGE_SIZE);
        }

        if (dst_addr < m->mmap_next)
            m->mmap_next = dst_addr;
        if (src_prot && add_pages > 0)
            m->mmap_pages += add_pages;
        mremap_coalesce(m, dst_addr, dst_addr + new_len, &dead);
        __atomic_add_fetch(&m->edits, 1, __ATOMIC_SEQ_CST);
        r = dst_addr;
        goto unlock;

    move_fail:
        if (rsv_grow)
            space_trim_range(m->space, dst_addr + old_len, (new_len - old_len) / PAGE_SIZE);
        if (rsv_dontunmap)
            space_trim_range(m->space, old_addr, old_len / PAGE_SIZE);
        for (unsigned i = 0; i < ncuts; i++)
            if (parts[i])
                retire(&dead, parts[i]);
        if (dst_node)
            retire(&dead, dst_node);
        r = ERR(ENOMEM);
        goto unlock;
    }
    default:
        panic("mremap_plan: invalid action");
    }
unlock:
    mm_unlock(m);
    vma_drain(dead);
    return r;
}

/* --- The rest ------------------------------------------------------- */

/* The numbers already noted: a bit per number below 512, so each
 * is printed once; set by a read-modify-write, no lock. */
static uint64_t enosys_seen[8];

void sys_enosys(uint64_t nr)
{
    if (nr < 512) {
        uint64_t bit = UINT64_C(1) << (nr % 64);
        if (__atomic_fetch_or(&enosys_seen[nr / 64], bit, __ATOMIC_RELAXED) & bit)
            return;
    }
    printk("syscall: %lu is not implemented (ENOSYS), from pid %lu\n", nr,
           me()->proc != NULL ? me()->proc->pid : 0);
}

uint64_t sys_sched_yield(void)
{
    bool was = intr_disable();
    schedule(SCHED_YIELD);
    intr_set(was);
    return 0;
}

/* The process lock serializes each transition with fork and other
 * setters. Publish the effective pair together for callers holding
 * file locks, which cannot take proc_lock. */
uint64_t cred_effective(void)
{
    struct proc *p = me()->proc;
    return p ? __atomic_load_n(&p->effective, __ATOMIC_ACQUIRE) : 0;
}

struct credentials cred_current(void)
{
    struct proc *p = me()->proc;
    if (!p)
        return (struct credentials){0};
    adaptive_acquire(&proc_lock);
    struct credentials c = p->cred;
    adaptive_release(&proc_lock);
    return c;
}

uint64_t sys_getuid(void) { return cred_current().ruid; }
uint64_t sys_getgid(void) { return cred_current().rgid; }
uint64_t sys_geteuid(void) { return (uint32_t)cred_effective(); }
uint64_t sys_getegid(void) { return cred_effective() >> 32; }

static bool allowed_id(uint32_t x, uint32_t r, uint32_t e, uint32_t s)
{
    return x == UINT32_MAX || x == r || x == e || x == s;
}

static uint64_t change_ids(uint64_t nr, bool root, uint32_t *r, uint32_t *e, uint32_t *s,
                           uint32_t a, uint32_t b, uint32_t d)
{
    if (nr == SYS_setuid || nr == SYS_setgid) {
        if (a == UINT32_MAX)
            return ERR(EINVAL);
        if (!root && a != *r && a != *s)
            return ERR(EPERM);
        if (root)
            *r = *s = a;
        *e = a;
        return 0;
    }
    if (!root && !allowed_id(b, *r, *e, *s))
        return ERR(EPERM);
    if (nr == SYS_setreuid || nr == SYS_setregid) {
        if (!root && a != UINT32_MAX && a != *r && a != *e)
            return ERR(EPERM);
        d = a != UINT32_MAX || (b != UINT32_MAX && b != *r)
            ? (b == UINT32_MAX ? *e : b) : UINT32_MAX;
    } else if (!root && (!allowed_id(a, *r, *e, *s) || !allowed_id(d, *r, *e, *s)))
        return ERR(EPERM);
    if (a != UINT32_MAX)
        *r = a;
    if (b != UINT32_MAX)
        *e = b;
    if (d != UINT32_MAX)
        *s = d;
    return 0;
}

uint64_t sys_setids(uint64_t nr, uint32_t a, uint32_t b, uint32_t d)
{
    struct proc *p = me()->proc;
    if (!p)
        return ERR(EPERM);
    adaptive_acquire(&proc_lock);
    struct credentials *c = &p->cred;
    bool root = !c->euid;
    uint64_t r = nr == SYS_setuid || nr == SYS_setreuid || nr == SYS_setresuid
        ? change_ids(nr, root, &c->ruid, &c->euid, &c->suid, a, b, d)
        : change_ids(nr, root, &c->rgid, &c->egid, &c->sgid, a, b, d);
    __atomic_store_n(&p->effective, c->euid | ((uint64_t)c->egid << 32), __ATOMIC_RELEASE);
    adaptive_release(&proc_lock);
    return r;
}

uint64_t sys_res_snapshot(uint64_t nr)
{
    struct credentials c = cred_current();
    bool u = nr == SYS_getresuid;
    uint32_t ids[] = { u ? c.ruid : c.rgid, u ? c.euid : c.egid, u ? c.suid : c.sgid };
    memcpy(scratch(), ids, sizeof ids);
    return 0;
}

uint64_t sys_resid(unsigned i)
{
    uint32_t id;
    memcpy(&id, scratch() + i * sizeof id, sizeof id);
    return id;
}

/* The snapshot count follows the largest group list. No lock spans
 * a copy to or from userspace. Recheck privilege before committing. */
#define GROUP_BYTES (NGROUPS_MAX_KERNEL * sizeof(uint32_t))
_Static_assert(GROUP_BYTES == 256 && GROUP_BYTES + 4 <= SCRATCH_LEN, "groupList bounds");

uint64_t sys_groups_prepare(uint64_t nr, uint32_t size)
{
    if (nr == SYS_setgroups) {
        if (sys_geteuid() || !me()->proc)
            return ERR(EPERM);
        return size > NGROUPS_MAX_KERNEL ? ERR(EINVAL) : size * sizeof(uint32_t);
    }
    struct credentials c = cred_current();
    if ((int32_t)size < 0 || (size && size < c.ngroups))
        return ERR(EINVAL);
    memcpy(scratch() + GROUP_BYTES, &c.ngroups, sizeof c.ngroups);
    uint64_t n = size ? c.ngroups * sizeof(uint32_t) : 0;
    memcpy(scratch(), c.groups, n);
    return n;
}

uint64_t sys_groups_finish(uint64_t nr, uint64_t n)
{
    if (nr == SYS_getgroups) {
        uint32_t count;
        memcpy(&count, scratch() + GROUP_BYTES, sizeof count);
        return count;
    }
    uint32_t groups[NGROUPS_MAX_KERNEL];
    memcpy(groups, scratch(), n);
    unsigned count = n / sizeof *groups;
    for (unsigned i = 0; i < count; i++) {
        uint32_t gid = groups[i];
        if (gid == UINT32_MAX)
            return ERR(EINVAL);
        unsigned j = i;
        while (j && groups[j - 1] > gid) {
            groups[j] = groups[j - 1];
            j--;
        }
        groups[j] = gid;
    }
    struct credentials *c = &me()->proc->cred;
    adaptive_acquire(&proc_lock);
    bool root = !c->euid;
    if (root) {
        memcpy(c->groups, groups, n);
        c->ngroups = count;
    }
    adaptive_release(&proc_lock);
    return root ? 0 : ERR(EPERM);
}

uint64_t sys_getppid(void)
{
    struct proc *p = me()->proc;
    if (p == NULL)
        return 0;
    adaptive_acquire(&proc_lock);
    uint64_t ppid = p->parent != NULL ? p->parent->pid : 0;
    adaptive_release(&proc_lock);
    return ppid;
}

/* getrandom's bytes: one request of the kernel's generator, ChaCha20
 * under fast key erasure keyed from RDSEED (random/random.h; the
 * generator emitted from random/drbg.lean, its glue trusted). */

/* One chunk of it into the thread's chunk buffer; the copy out is
 * the emitted copy_out_random's (syscall/ucopy.c), which calls this
 * with n <= SYS_WRITE_MAX and gives it no user address. */
_Static_assert(SYS_WRITE_MAX <= RANDOM_REQUEST_MAX, "a chunk is one request");

void random_fill_chunk(uint64_t n)
{
    uint8_t *buf = ucopy_chunk();
    if (n > SYS_WRITE_MAX)
        panic("random_fill_chunk: %lu bytes", n);
    random_bytes(buf, n);
}
