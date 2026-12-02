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
 * The user half beyond the image. exec leaves [brk_start, brk) empty
 * at the page above the image's highest byte and mmap_next at
 * USER_MMAP_TOP, the page below the stack's guard. Private anonymous
 * memory takes a frame when it is first written, not when it is
 * mapped (PLAN.md, m5): a page brk, mmap, mprotect of a reservation
 * or MADV_DONTNEED gives is a mapping of the one zero frame
 * (vm/space.h, space_map_zero), copy-on-write where it is writable,
 * and the write fault copy-on-write already has gives it a zeroed
 * frame of its own (space_fault). So these calls take page tables
 * (space_reserve: all of a range's or none) and no other frame. brk
 * grows the heap by whole such pages, writable, up to USER_BRK_MAX
 * bytes, and shrinks it by unmapping; mmap hands out pages downward
 * from mmap_next, never reusing an address, so a munmap frees frames
 * and leaves a hole. The area ends at the heap's ceiling (brk_start
 * + USER_BRK_MAX), and that bounds a mapping as it bounds a
 * reservation (PROT_NONE: addresses, no page tables); a writable
 * mapping of more pages than the machine has frames is refused
 * unless it says MAP_NORESERVE (overcommitted, below). MAP_FIXED
 * hands out no address: it
 * is taken only where every page is already the caller's, reserved
 * or mapped by mmap (PLAN.md, n1a's Q5), and replaces what is there
 * with zero pages or with a reservation. Both are under
 * the space's lock through the vm calls; the counters are the
 * group's and are read and written by one thread at a time because
 * every mapper takes the lock first. A thread group's threads share
 * them; fork copies them with the space. */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "proc/proc.h"
#include "files/fd.h"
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

uint64_t sys_rt_sigaction(uint64_t sig, bool has_act, bool has_oact, uint64_t setsize)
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

uint64_t sys_rt_sigprocmask(uint64_t how, bool has_set, bool has_oset, uint64_t setsize)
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

uint64_t sys_prlimit64(uint64_t pid, uint64_t resource, bool has_new, bool has_old)
{
    if (pid != 0 && pid != me()->proc->pid)
        return ERR(EPERM);
    if (resource >= RLIM_NLIMITS)
        return ERR(EINVAL);
    uint64_t lim[2] = { RLIM_INFINITY, RLIM_INFINITY };
    if (resource == RLIMIT_STACK)
        lim[0] = lim[1] = (uint64_t)EXEC_STACK_PAGES * PAGE_SIZE;
    else if (resource == RLIMIT_NOFILE)
        lim[0] = lim[1] = FD_MAX;                    /* the table's size, by name (files/fd.h) */
    (void)has_new;                                   /* a new limit is accepted and not kept: nothing
                                                        enforces one yet (syscall/ABI.md) */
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

uint64_t sys_clock_gettime(uint64_t clk)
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
uint64_t sys_clock_nanosleep(uint64_t clock, uint64_t flags)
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

/* The ticks a timespec in the scratch area asks for: at least the
 * time, one tick more for the one partly gone; 0 for none; EINVAL
 * form reported by false. */
static bool timespec_ticks(uint64_t *ticks)
{
    uint64_t ts[2];
    memcpy(ts, scratch(), sizeof ts);
    if (ts[1] >= 1000000000ull || ts[0] > (uint64_t)1 << 40)
        return false;
    uint64_t ns = ts[0] * 1000000000ull + ts[1];
    *ticks = (ns + TICK_NS - 1) / TICK_NS + 1;
    return true;
}

static struct wchan futex_chan(uint64_t uaddr)
{
    return (struct wchan){ (uint64_t)me()->proc->space, uaddr };
}

/* futex(w, op, val, timeout, uaddr2, val3). The dispatcher has
 * checked w; the word is read under the sleep queue's lock by the
 * non-faulting site, so a store by another thread followed by its
 * wake is never missed (scheduler/sleepq.h). The key is the space
 * and the address: private and shared name the same key, there
 * being no shared mapping. A wake or requeue of many is cut into
 * batches of FUTEX_BATCH with the lock dropped between. The same-word
 * move share is a single read-only scan after the final wake batch. */
uint64_t sys_futex(uint64_t w, uint64_t op, uint64_t val, bool timeout, uint64_t a3, uint64_t uaddr2,
                   uint64_t val3)
{
    struct proc *p = me()->proc;
    if (p == NULL)
        return ERR(EPERM);
    if ((w & 3) != 0)
        return ERR(EINVAL);
    uint64_t cmd = op & FUTEX_CMD_MASK;
    struct wchan c = futex_chan(w);
    (void)val3;
    switch (cmd) {
    case FUTEX_WAIT: {
        if (op & FUTEX_CLOCK_REALTIME)
            return ERR(ENOSYS);                      /* an absolute wait; musl asks only with the bitset forms */
        uint64_t ticks = 0;
        if (timeout && !timespec_ticks(&ticks))
            return ERR(EINVAL);
        /* The word is read under the sleep queue's lock, where a
         * fault cannot be answered: one in a page not yet touched
         * (vm/space.h, space_map_zero; the word then reads zero)
         * comes back SLEEPQ_FAULT with the thread not queued and
         * the lock dropped. Here, in thread context, the page is
         * given what a read fault gives it and the wait is made
         * again, whole; a word that is not the program's to read
         * is refused and is EFAULT as it was. The page can go again
         * only by the group's own unmap or MADV_DONTNEED between
         * the two, so the tries are few; UACCESS_COW_TRIES bounds
         * them. */
        for (unsigned tries = 0; ; tries++) {
            uint64_t r = sleepq_wait_user(c, w, (uint32_t)val, ticks);
            if (r == SLEEPQ_FAULT && tries < UACCESS_COW_TRIES &&
                uaccess_fault_in_read((const void *)w, sizeof(uint32_t)) != 0)
                continue;
            switch (r) {
            case SLEEPQ_AGAIN:   return ERR(EAGAIN);
            case SLEEPQ_FAULT:   return ERR(EFAULT);
            case SLEEPQ_TIMEOUT: return ERR(ETIMEDOUT);
            case SLEEPQ_INTR:    return ERR(EINTR);
            default:             return 0;
            }
        }
    }
    case FUTEX_WAKE: {
        if (val > (uint64_t)INT32_MAX)
            return ERR(EINVAL);
        uint64_t want = val, woken = 0;
        while (want > 0) {
            uint64_t n = want < FUTEX_BATCH ? want : FUTEX_BATCH;
            uint64_t got = sleepq_wake(c, n);
            woken += got;
            if (got < n)
                break;
            want -= got;
        }
        return woken;
    }
    case FUTEX_REQUEUE: {
        if ((uaddr2 & 3) != 0 || uaddr2 >= USER_TOP - 4)
            return ERR(EINVAL);
        if (val > (uint64_t)INT32_MAX || a3 > (uint64_t)INT32_MAX)
            return ERR(EINVAL);
        struct wchan d = futex_chan(uaddr2);
        uint64_t nwake = val, nmove = a3, done = 0;
        bool same = wchan_eq(c, d);
        if (same && nwake > THREADS_MAX)
            nwake = THREADS_MAX;
        while (nwake + nmove > 0) {
            uint64_t kw = nwake < FUTEX_BATCH ? nwake : FUTEX_BATCH;
            /* Count sleepers left on the same channel once, under the
             * lock of the final wake batch. A full count leaves them there. */
            if (same && kw == nwake)
                return done + sleepq_requeue(c, d, kw, nmove);
            uint64_t km = nmove < FUTEX_BATCH - kw ? nmove : FUTEX_BATCH - kw;
            uint64_t got = sleepq_requeue(c, d, kw, km);
            done += got;
            if (got < kw + km)
                break;
            nwake -= kw;
            nmove -= km;
        }
        return done;
    }
    default:
        return ERR(ENOSYS);                          /* CMP_REQUEUE, WAKE_OP, the bitset forms, the PI forms */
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
    return (prot & PROT_WRITE) != 0 && (flags & MAP_NORESERVE) == 0 && n > frame_count;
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

/* --- Reservations: the ranges mmap gave with PROT_NONE ------------ */

/* The reservation holding page va, or nreserve. */
static uint64_t reserve_find(const struct mm *m, uint64_t va)
{
    for (uint64_t i = 0; i < m->nreserve; i++)
        if (m->reserve[i].start <= va && va < m->reserve[i].end)
            return i;
    return m->nreserve;
}

/* Take [a, b) out of the reservations, splitting one that straddles
 * it; false, with nothing changed, if the split needs a slot the
 * table lacks. */
static bool reserve_cut(struct mm *m, uint64_t a, uint64_t b)
{
    for (uint64_t i = 0; i < m->nreserve; i++) {
        uint64_t s = m->reserve[i].start, e = m->reserve[i].end;
        if (s < a && b < e && m->nreserve == USER_RESERVE_MAX)
            return false;
    }
    for (uint64_t i = 0; i < m->nreserve; ) {
        uint64_t s = m->reserve[i].start, e = m->reserve[i].end;
        if (b <= s || e <= a) {                      /* apart */
            i++;
        } else if (a <= s && e <= b) {               /* covered: drop it */
            m->reserve[i] = m->reserve[--m->nreserve];
        } else if (s < a && b < e) {                 /* straddled: split */
            m->reserve[i].end = a;
            m->reserve[m->nreserve].start = b;
            m->reserve[m->nreserve].end = e;
            m->nreserve++;
            i++;
        } else if (s < a) {                          /* its tail goes */
            m->reserve[i].end = a;
            i++;
        } else {                                     /* its head goes */
            m->reserve[i].start = b;
            i++;
        }
    }
    return true;
}

/* Whether, once [a, b) is cut out of the reservations, a slot is
 * free for one more: so a reserve_cut of [a, b) and then a
 * reserve_add succeed. */
static bool reserve_room(const struct mm *m, uint64_t a, uint64_t b)
{
    uint64_t n = m->nreserve;
    for (uint64_t i = 0; i < m->nreserve; i++) {
        uint64_t s = m->reserve[i].start, e = m->reserve[i].end;
        if (s < a && b < e)
            n++;                                     /* split */
        else if (a <= s && e <= b)
            n--;                                     /* dropped */
    }
    return n < USER_RESERVE_MAX;
}

bool proc_mm_noaccess(struct proc *p, uint64_t addr)
{
    struct mm *m = p->mm;
    adaptive_acquire(&m->lock);
    uint64_t prot;
    bool r = reserve_find(m, addr) < m->nreserve ||
             space_lookup(m->space, addr & ~(uint64_t)(PAGE_SIZE - 1), &prot) != FRAME_NONE;
    adaptive_release(&m->lock);
    return r;
}

/* Whether every page of [a, b) is reserved: a reservation at a
 * step, so the cost is the reservations', not the range's. */
static bool reserved_all(const struct mm *m, uint64_t a, uint64_t b)
{
    while (a < b) {
        uint64_t i = reserve_find(m, a);
        if (i == m->nreserve)
            return false;
        a = m->reserve[i].end;
    }
    return true;
}

static bool reserve_add(struct mm *m, uint64_t a, uint64_t b)
{
    if (m->nreserve == USER_RESERVE_MAX)
        return false;
    m->reserve[m->nreserve].start = a;
    m->reserve[m->nreserve].end = b;
    m->nreserve++;
    return true;
}

/* --- The calls ----------------------------------------------------- */

uint64_t sys_brk(uint64_t addr)
{
    struct mm *m = mm_lock();
    if (m == NULL)
        return ERR(EPERM);
    uint64_t cur = m->brk;
    if (addr == 0 || addr < m->brk_start || addr > m->brk_start + USER_BRK_MAX) {
        mm_unlock(m);
        return cur;                                  /* Linux: the unchanged break */
    }
    uint64_t old_end = page_up(cur), new_end = page_up(addr);
    if (new_end > old_end) {
        if (!map_zero_pages(m->space, old_end, (new_end - old_end) / PAGE_SIZE, SPACE_PROT_W)) {
            mm_unlock(m);
            return cur;
        }
    } else if (new_end < old_end) {
        unmap_pages(m->space, new_end, (old_end - new_end) / PAGE_SIZE);
    }
    m->brk = addr;
    mm_unlock(m);
    return addr;
}

/* The space's permission for a PROT_ value that is not PROT_NONE. */
static uint64_t space_prot_of(uint64_t prot)
{
    if (prot == PROT_NONE)
        return SPACE_PROT_NONE;
    return (prot & PROT_WRITE) ? SPACE_PROT_W : (prot & PROT_EXEC) ? SPACE_PROT_X : SPACE_PROT_R;
}

/* Whether every page of [a, b) is the caller's own: in the part of
 * the mmap area mmap has handed out, [mmap_next, USER_MMAP_TOP), and
 * reserved or mapped. Nothing else lies there (the heap is below the
 * area's floor, the stack above its top), so a page that is neither
 * is a hole a munmap left. */
static bool mmap_own(struct mm *m, uint64_t a, uint64_t b)
{
    if (a < m->mmap_next || b > USER_MMAP_TOP)
        return false;
    for (uint64_t va = a; va < b; ) {
        uint64_t i = reserve_find(m, va), prot;
        if (i < m->nreserve) {
            va = m->reserve[i].end;                  /* the reservation's pages at once */
            continue;
        }
        if (space_lookup(m->space, va, &prot) == FRAME_NONE)
            return false;
        va += PAGE_SIZE;
    }
    return true;
}

/* mmap with MAP_FIXED (syscall/ABI.md): [a, a + n pages) must be the
 * caller's own (mmap_own), or EINVAL with nothing changed, where Linux
 * maps over anything. What is there goes, as Linux's replace does:
 * the pages are unmapped (each mapping's reference to its frame given
 * up) and the range is a reservation again (PROT_NONE), or each page
 * is replaced by an untouched page in one step to the group's other
 * threads (vm's space_remap_zero, PLAN.md, m5b: a thread touching a
 * page meanwhile finds it as it was or zero, never unmapped), the
 * page tables and the zero frame had before anything is changed, so
 * a page reads zero at its first touch and a failure (ENOMEM: no
 * frame for a page table, no slot for the reservation, or
 * overcommitted) leaves the range as it was. No
 * address is handed out: mmap_next does not move. */
static uint64_t mmap_fixed(uint64_t a, uint64_t n, uint64_t prot, uint64_t flags)
{
    if ((a & (PAGE_SIZE - 1)) != 0 || a >= USER_TOP || n > (USER_TOP - a) / PAGE_SIZE)
        return ERR(EINVAL);
    struct mm *m = mm_lock();
    if (m == NULL)
        return ERR(EPERM);
    uint64_t b = a + n * PAGE_SIZE, ret = ERR(EINVAL);
    if (!mmap_own(m, a, b))
        goto out;
    ret = ERR(ENOMEM);
    if (prot == PROT_NONE) {
        if (!reserve_room(m, a, b))
            goto out;
        reserve_cut(m, a, b);                        /* room: neither can fail */
        unmap_pages(m->space, a, n);
        reserve_add(m, a, b);
    } else {
        if (overcommitted(n, prot, flags))
            goto out;
        if (!space_reserve(m->space, a, n) || space_zero_frame() == FRAME_NONE)
            goto out;                                /* the page tables and the zero frame first:
                                                        space_map_zero then cannot fail */
        if (!reserve_cut(m, a, b))
            goto out;
        space_remap_zero(m->space, a, n, space_prot_of(prot));   /* one step to the group's other
                                                                    threads: no page is seen unmapped */
    }
    ret = a;
out:
    mm_unlock(m);
    return ret;
}

uint64_t sys_mmap(uint64_t addr, uint64_t len, uint64_t prot, uint64_t flags, uint64_t fd, uint64_t off)
{
    if (len == 0 || (off & (PAGE_SIZE - 1)) != 0)
        return ERR(EINVAL);
    if (!(flags & MAP_ANONYMOUS))
        return ERR(EBADF);                           /* no file is open yet (item 13): every fd is bad */
    if ((flags & MAP_SHARED) && (flags & MAP_PRIVATE))
        return ERR(EINVAL);
    if ((prot & PROT_WRITE) && (prot & PROT_EXEC))
        return ERR(EPERM);                           /* W^X, kept at the ABI (syscall/ABI.md) */
    if (len > USER_TOP)
        return ERR(ENOMEM);                          /* more than the user half; page_up would wrap */
    (void)fd;
    uint64_t pages = page_up(len) / PAGE_SIZE;
    if (flags & MAP_FIXED)
        return mmap_fixed(addr, pages, prot, flags);
    struct mm *m = mm_lock();
    if (m == NULL)
        return ERR(EPERM);
    uint64_t ret = ERR(ENOMEM);
    uint64_t floor = m->brk_start + USER_BRK_MAX;    /* the heap's ceiling: the area's floor */
    if (m->mmap_next < floor || pages > (m->mmap_next - floor) / PAGE_SIZE)
        goto out;                                    /* the user half's addresses are spent */
    uint64_t va = m->mmap_next - pages * PAGE_SIZE;
    if (prot != PROT_NONE) {
        if (overcommitted(pages, prot, flags))
            goto out;
        if (!map_zero_pages(m->space, va, pages, space_prot_of(prot)))
            goto out;
        m->mmap_pages += pages;                      /* the pages ever mapped by the kernel's choice:
                                                        counted, bounded by the addresses alone */
    } else if (!reserve_add(m, va, va + pages * PAGE_SIZE)) {
        goto out;                                    /* PROT_NONE: the addresses alone, no frames */
    }
    m->mmap_next = va;
    ret = va;
out:
    mm_unlock(m);
    return ret;
}

uint64_t sys_munmap(uint64_t addr, uint64_t len)
{
    if ((addr & (PAGE_SIZE - 1)) != 0 || len == 0 || addr >= USER_TOP || len > USER_TOP - addr)
        return ERR(EINVAL);
    struct mm *m = mm_lock();
    if (m == NULL)
        return ERR(EPERM);
    uint64_t end = addr + page_up(len);
    if (!reserve_cut(m, addr, end)) {
        mm_unlock(m);
        return ERR(ENOMEM);                          /* Linux: the split would exceed the map count */
    }
    unmap_pages(m->space, addr, (end - addr) / PAGE_SIZE);
    mm_unlock(m);
    return 0;
}

/* mprotect, syscall/ABI.md. Every page of the range must be mapped
 * or reserved (ENOMEM otherwise, nothing changed); W+X is EPERM as
 * mmap's is. A reserved page given a permission becomes a zero page
 * (map_zero_pages: no frame until written) and leaves the
 * reservation; a mapped page's permission is changed
 * by space_protect, which flushes when a right goes (vm/space.h);
 * PROT_NONE on a mapped page keeps the frame and its contents with
 * no access (SPACE_PROT_NONE; PLAN.md, decision 14). A reservation's
 * run asked writable that is more pages than the machine has frames
 * is ENOMEM, as mmap's is (no MAP_NORESERVE is remembered for a
 * reservation). A failure part way (that, or no frame for a run's
 * page tables) leaves the pages so far changed, as Linux does. */
uint64_t sys_mprotect(uint64_t addr, uint64_t len, uint64_t prot)
{
    if ((addr & (PAGE_SIZE - 1)) != 0 || (prot & ~(uint64_t)(PROT_READ | PROT_WRITE | PROT_EXEC)) != 0)
        return ERR(EINVAL);
    if (addr >= USER_TOP || len > USER_TOP - addr)
        return ERR(ENOMEM);
    if ((prot & PROT_WRITE) && (prot & PROT_EXEC))
        return ERR(EPERM);
    if (len == 0)
        return 0;
    struct mm *m = mm_lock();
    if (m == NULL)
        return ERR(EPERM);
    uint64_t end = addr + page_up(len), ret = 0, cur;
    /* The check, from mapped run to mapped run: what lies between
     * must be reserved whole. Neither walk goes a page at a time
     * over what is not mapped (m3). */
    for (uint64_t va = addr; va < end; ) {
        uint64_t next = space_next_mapped(m->space, va, end);
        if (!reserved_all(m, va, next)) {
            ret = ERR(ENOMEM);
            goto out;
        }
        va = next;
        while (va < end && space_lookup(m->space, va, &cur) != FRAME_NONE)
            va += PAGE_SIZE;
    }
    uint64_t sp = space_prot_of(prot);
    for (uint64_t va = addr; va < end; ) {
        if (space_lookup(m->space, va, &cur) != FRAME_NONE) {
            if (cur != sp)
                space_protect_user(m->space, va, sp);    /* a shared frame asked writable: copy-on-write */
            va += PAGE_SIZE;
            continue;
        }
        uint64_t i = reserve_find(m, va);            /* not mapped: reserved, by the check */
        if (i == m->nreserve) {
            ret = ERR(ENOMEM);
            goto out;
        }
        uint64_t run = (m->reserve[i].end < end ? m->reserve[i].end : end) - va;   /* its pages in the range */
        if (prot == PROT_NONE) {                     /* a reserved page stays reserved */
            va += run;
            continue;
        }
        if (overcommitted(run / PAGE_SIZE, prot, 0) || !reserve_cut(m, va, va + run)) {
            ret = ERR(ENOMEM);
            goto out;
        }
        if (!map_zero_pages(m->space, va, run / PAGE_SIZE, sp)) {
            reserve_add(m, va, va + run);            /* back to reserved; a hole if the table is full */
            ret = ERR(ENOMEM);
            goto out;
        }
        va += run;
    }
out:
    mm_unlock(m);
    return ret;
}

/* madvise (syscall/ABI.md). Every page of the range mapped or
 * reserved, or ENOMEM; as Linux, the advice is still taken for the
 * pages that are. MADV_NORMAL and MADV_FREE are taken and nothing
 * done. MADV_DONTNEED gives a mapped page's contents and its frame
 * up: it reads zero afterwards, as a private anonymous page does on
 * Linux, with its permission kept, and is a zero page again (no
 * frame until its next write). A page that is a zero page already
 * is passed over. Each run of other mapped pages, of at most
 * SPACE_RUN_MAX pages, is replaced by zero pages in one step to the
 * group's other threads (vm's space_zero_run, PLAN.md, m5c: each
 * page keeps its permission, each mapping's reference to its old
 * frame is given up, so a frame of the caller's alone is freed and
 * one a fork shares stays the other space's); a thread touching a
 * page of the run meanwhile finds it as it was or zero, never
 * unmapped. The zero frame is had first, so the replace cannot fail.
 * A reserved page has no contents and stays reserved. */
uint64_t sys_madvise(uint64_t addr, uint64_t len, uint64_t advice)
{
    if ((addr & (PAGE_SIZE - 1)) != 0 || addr >= USER_TOP || len > USER_TOP - addr)
        return ERR(EINVAL);
    if (advice != MADV_NORMAL && advice != MADV_DONTNEED && advice != MADV_FREE)
        return ERR(EINVAL);
    struct mm *m = mm_lock();
    if (m == NULL)
        return ERR(EPERM);
    uint64_t ret = 0, end = addr + page_up(len);
    struct frame *z = advice == MADV_DONTNEED ? space_zero_frame() : FRAME_NONE;
    for (uint64_t va = addr; va < end; ) {
        uint64_t prot, cur;
        uint64_t next = space_next_mapped(m->space, va, end);   /* over what is not mapped at a step (m3) */
        if (!reserved_all(m, va, next))
            ret = ERR(ENOMEM);                       /* Linux: a page of the range is not mapped */
        if (next == end)
            break;
        va = next;
        struct frame *f = space_lookup(m->space, va, &prot);
        if (f == FRAME_NONE || advice != MADV_DONTNEED || f == z) {
            va += PAGE_SIZE;                         /* nothing to give up: a zero page reads zero */
            continue;
        }
        if (z == FRAME_NONE) {
            ret = ERR(ENOMEM);                       /* no zero frame was ever made, and none can be */
            break;
        }
        uint64_t n = 1;                              /* the run of such pages */
        while (n < SPACE_RUN_MAX && va + n * PAGE_SIZE < end) {
            f = space_lookup(m->space, va + n * PAGE_SIZE, &cur);
            if (f == FRAME_NONE || f == z)
                break;
            n++;
        }
        space_zero_run(m->space, va, n);             /* z is made: it cannot fail */
        va += n * PAGE_SIZE;
    }
    mm_unlock(m);
    return ret;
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

uint64_t sys_getuid(void) { return 0; }
uint64_t sys_getgid(void) { return 0; }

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
