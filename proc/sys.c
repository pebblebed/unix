/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The system calls a static musl program makes before main and the
 * small ones a shell needs (syscall/ABI.md): the structure copies
 * through the thread's scratch area, the heap and the mmap area, the
 * TLS base, signal dispositions and masks (stored; delivery is item
 * 12's next step), limits, the clock, a sleep, the ids, the no-ops.
 * Trusted C with no hardware facts, like proc/proc.c; the guarantees
 * are proc/INVARIANTS.md's. The proved dispatcher
 * (syscall/dispatch.lean) checks every pointer before a primitive
 * here sees it: copy_in_scratch and copy_out_scratch run under the
 * precondition that their range is inside the user half and at most
 * SCRATCH_LEN, the chunk copies under SYS_WRITE_MAX and the user half,
 * and sys_set_tid_address receives NULL or a checked word.
 *
 * The user half beyond the image. exec leaves [brk_start, brk) empty
 * at the page above the image's highest byte and mmap_next at
 * USER_MMAP_TOP, the page below the stack's guard. brk grows the heap
 * by whole pages of zeroed frames, writable, up to USER_BRK_MAX
 * bytes, and shrinks it by unmapping; mmap hands out pages downward
 * from mmap_next, never reusing an address (USER_MMAP_MAX pages in
 * all), so a munmap frees frames and leaves a hole. Both are under
 * the space's lock through the vm calls; the counters are the
 * group's and are read and written by one thread at a time because
 * every mapper takes the lock first. A thread group's threads share
 * them; fork copies them with the space. */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "proc/proc.h"
#include "syscall/syscall.h"
#include "syscall/dispatch_prims.h"
#include "threads/thread.h"
#include "threads/thread_prims.h"
#include "scheduler/ccb.h"
#include "scheduler/sched.h"
#include "scheduler/sleepq.h"
#include "concurrency/adaptive.h"
#include "arch/x86_64/hal/user.h"
#include "arch/x86_64/hal/intr.h"
#include "arch/x86_64/hal/apic.h"
#include "arch/x86_64/hal/cpu_prims.h"
#include "arch/x86_64/hal/page.h"
#include "arch/x86_64/boot/layout.h"
#include "memory_management/page_alloc/frame.h"
#include "vm/space.h"
#include "time/callout.h"
#include "devices/console/console.h"
#include "lib/string.h"
#include "lib/panic.h"

/* The heap's bound and the mmap area's (proc/proc.h has the
 * layout). */
#define USER_BRK_MAX   (64ull << 20)                        /* bytes of heap */
#define USER_MMAP_MAX  (65536ull)                           /* pages ever mapped: 256 MB */

#define TICK_NS ((uint64_t)TICK_MS * 1000000ull)

static struct thread *me(void) { return this_ccb()->current; }
static uint8_t *scratch(void) { return me()->exec->scratch; }

/* --- The structure copies ------------------------------------------- */

uint64_t copy_in_scratch(uint64_t p, uint64_t n)
{
    if (n > SCRATCH_LEN)
        panic("copy_in_scratch: %lu bytes", n);
    return uaccess_copy_in(scratch(), (const void *)p, n);
}

uint64_t copy_out_scratch(uint64_t q, uint64_t n)
{
    if (n > SCRATCH_LEN)
        panic("copy_out_scratch: %lu bytes", n);
    return uaccess_copy_out((void *)q, scratch(), n);
}

/* --- Signals: dispositions and masks (stored) ---------------------- */

uint64_t sys_rt_sigaction(uint64_t sig, bool has_act, bool has_oact, uint64_t setsize)
{
    struct proc *p = me()->proc;
    if (p == NULL)
        return ERR(EPERM);
    if (setsize != SIGSET_LEN || sig == 0 || sig > NSIG)
        return ERR(EINVAL);
    if (has_act && (sig == SIGKILL || sig == SIGSTOP))
        return ERR(EINVAL);
    struct sigact act;
    if (has_act)
        memcpy(&act, scratch(), sizeof act);
    adaptive_acquire(&proc_lock);
    struct sigact old = p->sig[sig - 1];
    if (has_act)
        p->sig[sig - 1] = act;
    adaptive_release(&proc_lock);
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
        set &= ~((1ull << (SIGKILL - 1)) | (1ull << (SIGSTOP - 1)));   /* never blockable */
        if (how == SIG_BLOCK)
            t->sigmask = old | set;
        else if (how == SIG_UNBLOCK)
            t->sigmask = old & ~set;
        else if (how == SIG_SETMASK)
            t->sigmask = set;
        else
            return ERR(EINVAL);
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
        lim[0] = lim[1] = 1024;
    (void)has_new;                                   /* a new limit is accepted and not kept: nothing
                                                        enforces one yet (syscall/ABI.md) */
    if (has_old)
        memcpy(scratch(), lim, sizeof lim);
    return 0;
}

/* Time since boot in ticks of the boot CPU's timer, whose period is
 * TICK_MS; CLOCK_REALTIME has no epoch yet and reads the same. */
static uint64_t now_ns(void)
{
    return __atomic_load_n(&ccb[0].ticks, __ATOMIC_RELAXED) * TICK_NS;
}

uint64_t sys_clock_gettime(uint64_t clk)
{
    if (clk != CLOCK_REALTIME && clk != CLOCK_MONOTONIC && clk != CLOCK_BOOTTIME)
        return ERR(EINVAL);
    uint64_t ns = now_ns();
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
 * Linux's restart block does. */
static uint64_t sleep_for(uint64_t ticks)
{
    struct thread *t = me();
    uint64_t deadline = __atomic_load_n(&ccb[0].ticks, __ATOMIC_RELAXED) + ticks;
    struct wchan c = { (uint64_t)t, 2 };
    if (sleepq_wait(c, NULL, 0, ticks, 0) != SLEEPQ_INTR)
        return 0;
    t->sleep_deadline = deadline;
    return ERR(ERESTARTNOHAND);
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

/* clock_nanosleep: CLOCK_REALTIME and CLOCK_MONOTONIC are the one
 * clock off the tick; TIMER_ABSTIME sleeps until the time named,
 * nothing if it has passed. */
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
        uint64_t now = now_ns();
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
 * batches of FUTEX_BATCH with the lock dropped between. */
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
        switch (sleepq_wait_user(c, w, (uint32_t)val, ticks)) {
        case SLEEPQ_AGAIN:   return ERR(EAGAIN);
        case SLEEPQ_FAULT:   return ERR(EFAULT);
        case SLEEPQ_TIMEOUT: return ERR(ETIMEDOUT);
        case SLEEPQ_INTR:    return ERR(EINTR);
        default:             return 0;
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
        while (nwake + nmove > 0) {
            uint64_t kw = nwake < FUTEX_BATCH ? nwake : FUTEX_BATCH;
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

/* Map n zeroed, writable-or-not pages at page va of S, or undo and
 * fail. The pages must be unmapped. */
static bool map_zero_pages(struct space *S, uintptr_t va, uint64_t n, uint64_t prot)
{
    for (uint64_t i = 0; i < n; i++) {
        struct frame *f = frame_alloc(FRAME_OWNER_USER);
        if (f == FRAME_NONE) {
            if (i > 0) {
                struct frame *chain = space_unmap_run(S, va, i);
                while (chain != FRAME_NONE) {
                    struct frame *next = chain->vnext;
                    frame_free(chain);
                    chain = next;
                }
            }
            return false;
        }
        memset(frame_virt(f), 0, FRAME_SIZE);
        space_map(S, va + i * PAGE_SIZE, f, prot);
    }
    return true;
}

/* Unmap whatever is mapped in [va, va + n pages), in runs the batch
 * takes, and free the frames. */
static void unmap_pages(struct space *S, uintptr_t va, uint64_t n)
{
    uint64_t i = 0;
    while (i < n) {
        uint64_t prot;
        if (space_lookup(S, va + i * PAGE_SIZE, &prot) == FRAME_NONE) {
            i++;
            continue;
        }
        uint64_t run = 1;
        while (i + run < n && run < SPACE_RUN_MAX &&
               space_lookup(S, va + (i + run) * PAGE_SIZE, &prot) != FRAME_NONE)
            run++;
        struct frame *chain = space_unmap_run(S, va + i * PAGE_SIZE, run);
        while (chain != FRAME_NONE) {
            struct frame *next = chain->vnext;
            frame_free(chain);
            chain = next;
        }
        i += run;
    }
}

static uint64_t page_up(uint64_t x) { return (x + PAGE_SIZE - 1) & ~(uint64_t)(PAGE_SIZE - 1); }

/* The user half's bookkeeping is under the group's mm_lock (proc.h):
 * the counters, the reservations, and the sequence of lookups and
 * vm calls each call makes, so two threads mapping at once see one
 * another's work. The space's lock is taken under it by the vm
 * calls, frame under that. */
static struct proc *mm_lock(void)
{
    struct proc *p = me()->proc;
    if (p != NULL)
        adaptive_acquire(&p->mm_lock);
    return p;
}

static void mm_unlock(struct proc *p) { adaptive_release(&p->mm_lock); }

/* --- Reservations: the ranges mmap gave with PROT_NONE ------------ */

/* The reservation holding page va, or nreserve. */
static uint64_t reserve_find(const struct proc *p, uint64_t va)
{
    for (uint64_t i = 0; i < p->nreserve; i++)
        if (p->reserve[i].start <= va && va < p->reserve[i].end)
            return i;
    return p->nreserve;
}

/* Take [a, b) out of the reservations, splitting one that straddles
 * it; false, with nothing changed, if the split needs a slot the
 * table lacks. */
static bool reserve_cut(struct proc *p, uint64_t a, uint64_t b)
{
    for (uint64_t i = 0; i < p->nreserve; i++) {
        uint64_t s = p->reserve[i].start, e = p->reserve[i].end;
        if (s < a && b < e && p->nreserve == USER_RESERVE_MAX)
            return false;
    }
    for (uint64_t i = 0; i < p->nreserve; ) {
        uint64_t s = p->reserve[i].start, e = p->reserve[i].end;
        if (b <= s || e <= a) {                      /* apart */
            i++;
        } else if (a <= s && e <= b) {               /* covered: drop it */
            p->reserve[i] = p->reserve[--p->nreserve];
        } else if (s < a && b < e) {                 /* straddled: split */
            p->reserve[i].end = a;
            p->reserve[p->nreserve].start = b;
            p->reserve[p->nreserve].end = e;
            p->nreserve++;
            i++;
        } else if (s < a) {                          /* its tail goes */
            p->reserve[i].end = a;
            i++;
        } else {                                     /* its head goes */
            p->reserve[i].start = b;
            i++;
        }
    }
    return true;
}

bool proc_mm_noaccess(struct proc *p, uint64_t addr)
{
    adaptive_acquire(&p->mm_lock);
    uint64_t prot;
    bool r = reserve_find(p, addr) < p->nreserve ||
             space_lookup(p->space, addr & ~(uint64_t)(PAGE_SIZE - 1), &prot) != FRAME_NONE;
    adaptive_release(&p->mm_lock);
    return r;
}

static bool reserve_add(struct proc *p, uint64_t a, uint64_t b)
{
    if (p->nreserve == USER_RESERVE_MAX)
        return false;
    p->reserve[p->nreserve].start = a;
    p->reserve[p->nreserve].end = b;
    p->nreserve++;
    return true;
}

/* --- The calls ----------------------------------------------------- */

uint64_t sys_brk(uint64_t addr)
{
    struct proc *p = mm_lock();
    if (p == NULL)
        return ERR(EPERM);
    uint64_t cur = p->brk;
    if (addr == 0 || addr < p->brk_start || addr > p->brk_start + USER_BRK_MAX) {
        mm_unlock(p);
        return cur;                                  /* Linux: the unchanged break */
    }
    uint64_t old_end = page_up(cur), new_end = page_up(addr);
    if (new_end > old_end) {
        if (!map_zero_pages(p->space, old_end, (new_end - old_end) / PAGE_SIZE, SPACE_PROT_W)) {
            mm_unlock(p);
            return cur;
        }
    } else if (new_end < old_end) {
        unmap_pages(p->space, new_end, (old_end - new_end) / PAGE_SIZE);
    }
    p->brk = addr;
    mm_unlock(p);
    return addr;
}

/* The space's permission for a PROT_ value that is not PROT_NONE. */
static uint64_t space_prot_of(uint64_t prot)
{
    if (prot == PROT_NONE)
        return SPACE_PROT_NONE;
    return (prot & PROT_WRITE) ? SPACE_PROT_W : (prot & PROT_EXEC) ? SPACE_PROT_X : SPACE_PROT_R;
}

uint64_t sys_mmap(uint64_t addr, uint64_t len, uint64_t prot, uint64_t flags, uint64_t fd, uint64_t off)
{
    if (len == 0 || (off & (PAGE_SIZE - 1)) != 0)
        return ERR(EINVAL);
    if (!(flags & MAP_ANONYMOUS))
        return ERR(EBADF);                           /* no file is open yet (item 13): every fd is bad */
    if ((flags & MAP_SHARED) && (flags & MAP_PRIVATE))
        return ERR(EINVAL);
    if (flags & MAP_FIXED)
        return ERR(EINVAL);                          /* not yet (syscall/ABI.md) */
    if ((prot & PROT_WRITE) && (prot & PROT_EXEC))
        return ERR(EPERM);                           /* W^X, kept at the ABI (syscall/ABI.md) */
    (void)addr; (void)fd;
    uint64_t pages = page_up(len) / PAGE_SIZE;
    struct proc *p = mm_lock();
    if (p == NULL)
        return ERR(EPERM);
    uint64_t ret = ERR(ENOMEM);
    if (pages > USER_MMAP_MAX || p->mmap_pages + pages > USER_MMAP_MAX)
        goto out;
    uint64_t va = p->mmap_next - pages * PAGE_SIZE;
    if (prot != PROT_NONE) {
        if (!map_zero_pages(p->space, va, pages, space_prot_of(prot)))
            goto out;
    } else if (!reserve_add(p, va, va + pages * PAGE_SIZE)) {
        goto out;                                    /* PROT_NONE: the addresses alone, no frames */
    }
    p->mmap_next = va;
    p->mmap_pages += pages;
    ret = va;
out:
    mm_unlock(p);
    return ret;
}

uint64_t sys_munmap(uint64_t addr, uint64_t len)
{
    if ((addr & (PAGE_SIZE - 1)) != 0 || len == 0 || addr >= USER_TOP || len > USER_TOP - addr)
        return ERR(EINVAL);
    struct proc *p = mm_lock();
    if (p == NULL)
        return ERR(EPERM);
    uint64_t end = addr + page_up(len);
    if (!reserve_cut(p, addr, end)) {
        mm_unlock(p);
        return ERR(ENOMEM);                          /* Linux: the split would exceed the map count */
    }
    unmap_pages(p->space, addr, (end - addr) / PAGE_SIZE);
    mm_unlock(p);
    return 0;
}

/* mprotect, syscall/ABI.md. Every page of the range must be mapped
 * or reserved (ENOMEM otherwise, nothing changed); W+X is EPERM as
 * mmap's is. A reserved page given a permission gets a zeroed frame
 * and leaves the reservation; a mapped page's permission is changed
 * by space_protect, which flushes when a right goes (vm/space.h);
 * PROT_NONE on a mapped page keeps the frame and its contents with
 * no access (SPACE_PROT_NONE; PLAN.md, decision 14). A failure of
 * frames part way leaves the pages so far changed, as Linux does. */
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
    struct proc *p = mm_lock();
    if (p == NULL)
        return ERR(EPERM);
    uint64_t end = addr + page_up(len), ret = 0, cur;
    for (uint64_t va = addr; va < end; va += PAGE_SIZE) {
        if (space_lookup(p->space, va, &cur) == FRAME_NONE && reserve_find(p, va) == p->nreserve) {
            ret = ERR(ENOMEM);
            goto out;
        }
    }
    uint64_t sp = space_prot_of(prot);
    for (uint64_t va = addr; va < end; ) {
        if (space_lookup(p->space, va, &cur) != FRAME_NONE) {
            if (cur != sp)
                space_protect(p->space, va, sp);
            va += PAGE_SIZE;
            continue;
        }
        if (prot == PROT_NONE) {                     /* a reserved page stays reserved */
            va += PAGE_SIZE;
            continue;
        }
        uint64_t run = PAGE_SIZE;                    /* the reserved run from va, within the range */
        while (va + run < end && space_lookup(p->space, va + run, &cur) == FRAME_NONE)
            run += PAGE_SIZE;
        if (!reserve_cut(p, va, va + run)) {
            ret = ERR(ENOMEM);
            goto out;
        }
        if (!map_zero_pages(p->space, va, run / PAGE_SIZE, sp)) {
            reserve_add(p, va, va + run);            /* back to reserved; a hole if the table is full */
            ret = ERR(ENOMEM);
            goto out;
        }
        va += run;
    }
out:
    mm_unlock(p);
    return ret;
}

uint64_t sys_madvise(uint64_t addr, uint64_t len, uint64_t advice)
{
    if ((addr & (PAGE_SIZE - 1)) != 0 || addr >= USER_TOP || len > USER_TOP - addr)
        return ERR(EINVAL);
    if (advice != MADV_NORMAL && advice != MADV_DONTNEED && advice != MADV_FREE)
        return ERR(EINVAL);
    struct proc *p = mm_lock();
    if (p == NULL)
        return ERR(EPERM);
    uint64_t ret = 0;
    for (uint64_t va = addr; va < addr + page_up(len); va += PAGE_SIZE) {
        uint64_t prot;
        if (space_lookup(p->space, va, &prot) == FRAME_NONE && reserve_find(p, va) == p->nreserve) {
            ret = ERR(ENOMEM);                       /* Linux: a page of the range is not mapped */
            break;
        }
    }
    mm_unlock(p);
    return ret;                                      /* advice taken, nothing done (syscall/ABI.md) */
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

/* getrandom's bytes: a xorshift stream seeded once from the time stamp
 * counter. Not a cryptographic source (syscall/ABI.md). */
static uint64_t rng_state;

uint64_t copy_out_random(uint64_t p, uint64_t n)
{
    uint8_t buf[SYS_WRITE_MAX];
    if (n > SYS_WRITE_MAX)
        panic("copy_out_random: %lu bytes", n);
    uint64_t x = __atomic_load_n(&rng_state, __ATOMIC_RELAXED);
    if (x == 0)
        x = rdtsc() | 1;
    for (uint64_t i = 0; i < n; i++) {
        x ^= x << 13; x ^= x >> 7; x ^= x << 17;
        buf[i] = (uint8_t)x;
    }
    __atomic_store_n(&rng_state, x, __ATOMIC_RELAXED);
    return uaccess_copy_out((void *)p, buf, n);
}
