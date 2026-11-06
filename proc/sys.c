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
#include "lib/string.h"
#include "lib/panic.h"

/* The heap's bound and the mmap area's (proc/proc.h has the
 * layout). */
#define USER_BRK_MAX   (64ull << 20)                        /* bytes of heap */
#define USER_MMAP_MAX  (65536ull)                           /* pages ever mapped: 256 MB */

#define TICK_NS ((uint64_t)TICK_MS * 1000000ull)
#define SLEEP_SLICE_TICKS 2                           /* how long a sleeper may take to notice a signal */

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

uint64_t sys_nanosleep(void)
{
    uint64_t ts[2];
    memcpy(ts, scratch(), sizeof ts);
    if (ts[1] >= 1000000000ull || ts[0] > (uint64_t)1 << 40)
        return ERR(EINVAL);
    uint64_t ns = ts[0] * 1000000000ull + ts[1];
    uint64_t ticks = (ns + TICK_NS - 1) / TICK_NS;
    ticks += 1;                                      /* the first tick may be partly gone */
    while (ticks > 0) {                              /* in slices, so a signal is noticed within one */
        if (proc_signal_ready())
            return ERR(EINTR);
        uint64_t n = ticks < SLEEP_SLICE_TICKS ? ticks : SLEEP_SLICE_TICKS;
        sleep_ticks(n);
        ticks -= n;
    }
    return 0;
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
    uts_field(b, 0, "Linux");
    uts_field(b, 1, "pebblebed");
    uts_field(b, 2, "6.12.0-pebblebed");
    uts_field(b, 3, "#1 SMP Pebblebed UNIX");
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

uint64_t sys_brk(uint64_t addr)
{
    struct proc *p = me()->proc;
    if (p == NULL)
        return ERR(EPERM);
    uint64_t cur = p->brk;
    if (addr == 0 || addr < p->brk_start || addr > p->brk_start + USER_BRK_MAX)
        return cur;                                  /* Linux: the unchanged break */
    uint64_t old_end = page_up(cur), new_end = page_up(addr);
    if (new_end > old_end) {
        if (!map_zero_pages(p->space, old_end, (new_end - old_end) / PAGE_SIZE, SPACE_PROT_W))
            return cur;
    } else if (new_end < old_end) {
        unmap_pages(p->space, new_end, (old_end - new_end) / PAGE_SIZE);
    }
    p->brk = addr;
    return addr;
}

uint64_t sys_mmap(uint64_t addr, uint64_t len, uint64_t prot, uint64_t flags, uint64_t fd, uint64_t off)
{
    struct proc *p = me()->proc;
    if (p == NULL)
        return ERR(EPERM);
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
    if (pages > USER_MMAP_MAX || p->mmap_pages + pages > USER_MMAP_MAX)
        return ERR(ENOMEM);
    uint64_t va = p->mmap_next - pages * PAGE_SIZE;
    if (prot != 0) {
        uint64_t sp = (prot & PROT_WRITE) ? SPACE_PROT_W : (prot & PROT_EXEC) ? SPACE_PROT_X : SPACE_PROT_R;
        if (!map_zero_pages(p->space, va, pages, sp))
            return ERR(ENOMEM);
    }                                                /* PROT_NONE: the addresses alone, no frames */
    p->mmap_next = va;
    p->mmap_pages += pages;
    return va;
}

uint64_t sys_munmap(uint64_t addr, uint64_t len)
{
    struct proc *p = me()->proc;
    if (p == NULL)
        return ERR(EPERM);
    if ((addr & (PAGE_SIZE - 1)) != 0 || len == 0 || addr >= USER_TOP || len > USER_TOP - addr)
        return ERR(EINVAL);
    unmap_pages(p->space, addr, page_up(len) / PAGE_SIZE);
    return 0;
}

uint64_t sys_madvise(uint64_t addr, uint64_t len, uint64_t advice)
{
    if ((addr & (PAGE_SIZE - 1)) != 0 || addr >= USER_TOP || len > USER_TOP - addr)
        return ERR(EINVAL);
    if (advice != MADV_NORMAL && advice != MADV_DONTNEED && advice != MADV_FREE)
        return ERR(EINVAL);
    struct proc *p = me()->proc;
    if (p == NULL)
        return ERR(EPERM);
    for (uint64_t va = addr; va < addr + page_up(len); va += PAGE_SIZE) {
        uint64_t prot;
        if (space_lookup(p->space, va, &prot) == FRAME_NONE)
            return ERR(ENOMEM);                      /* Linux: a page of the range is not mapped */
    }
    return 0;                                        /* advice taken, nothing done (syscall/ABI.md) */
}

/* --- The rest ------------------------------------------------------- */

uint64_t sys_ioctl(uint64_t fd, uint64_t req)
{
    (void)req;
    if (fd >= FD_CONSOLE_COUNT)
        return ERR(EBADF);
    return ERR(ENOTTY);                              /* the console is not a tty yet (item 13) */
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
