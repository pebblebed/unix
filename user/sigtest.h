/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Signal delivery tests shared by the boot exercise (init.c) and the
 * differential test (t_abi.c): each returns 1 when the kernel it runs
 * on behaves as Linux does. Handlers are installed with SA_SIGINFO
 * and SA_RESTORER, the restorer being crt0.S's sig_restorer
 * (rt_sigreturn), as a libc would. */
#pragma once
#include "sys.h"

#define SYS_sigaltstack 131
#define SA_SIGINFO   0x00000004ul
#define SA_RESTORER  0x04000000ul
#define SA_ONSTACK   0x08000000ul
#define SA_RESETHAND 0x80000000ul
#define SIGSEGV 11
#define SIGCHLD 17
#define SS_DISABLE 2

struct stack_t_ { void *sp; int flags; ulong size; };
void sig_restorer(void);

static inline long sigaltstack(const struct stack_t_ *ss, struct stack_t_ *old)
{
    return sys3(SYS_sigaltstack, (long)ss, (long)old, 0);
}

static inline long sigaction_(int sig, void (*fn)(int, void *, void *), ulong flags, ulong mask)
{
    struct ksigaction sa = { (void (*)(int))(void *)fn, flags | SA_SIGINFO | SA_RESTORER, sig_restorer, mask };
    return rt_sigaction(sig, &sa, 0);
}

static inline void sig_default(int sig)
{
    struct ksigaction dfl = { SIG_DFL, 0, 0, 0 };
    rt_sigaction(sig, &dfl, 0);
}

static volatile int st_got;
static volatile ulong st_mask_in, st_sp_in, st_addr;
static volatile int st_alt_flags;

static void st_handler(int sig, void *info, void *uc)
{
    (void)info; (void)uc;
    int local = 0;
    ulong m = 0;
    struct stack_t_ old = { 0, 0, 0 };
    st_got = sig;
    rt_sigprocmask(SIG_BLOCK, 0, &m);
    st_mask_in = m;
    st_sp_in = (ulong)&local;
    sigaltstack(0, &old);
    st_alt_flags = old.flags;
}

/* A handler runs when a signal is sent to the caller itself, with the
 * signal and the handler's mask blocked meanwhile; afterwards the
 * mask and the caller's registers are as they were. */
static int st_basic(void)
{
    volatile long kept = 0x1122334455667788;
    ulong after = 1;
    st_got = 0;
    sigaction_(SIGUSR1, st_handler, 0, 1ul << (SIGTERM - 1));
    kill(getpid(), SIGUSR1);
    rt_sigprocmask(SIG_BLOCK, 0, &after);
    sig_default(SIGUSR1);
    return st_got == SIGUSR1 && st_mask_in == ((1ul << (SIGUSR1 - 1)) | (1ul << (SIGTERM - 1))) &&
           after == 0 && kept == 0x1122334455667788;
}

/* SA_RESETHAND: the default disposition is back after one delivery. */
static int st_resethand(void)
{
    struct ksigaction old = { SIG_IGN, 0, 0, 0 };
    st_got = 0;
    sigaction_(SIGUSR1, st_handler, SA_RESETHAND, 0);
    kill(getpid(), SIGUSR1);
    rt_sigaction(SIGUSR1, 0, &old);
    return st_got == SIGUSR1 && old.handler == SIG_DFL;
}

/* SA_ONSTACK: the handler runs on the alternate stack and sees it in
 * use; outside the handler it is not. */
static char st_alt[8192] __attribute__((aligned(16)));
static int st_altstack(void)
{
    struct stack_t_ ss = { st_alt, 0, sizeof st_alt }, old = { 0, 0, 0 }, off = { 0, SS_DISABLE, 0 };
    long r = sigaltstack(&ss, 0);
    st_got = 0;
    sigaction_(SIGUSR1, st_handler, SA_ONSTACK, 0);
    kill(getpid(), SIGUSR1);
    int on = st_sp_in >= (ulong)st_alt && st_sp_in < (ulong)st_alt + sizeof st_alt;
    sigaltstack(0, &old);
    r |= sigaltstack(&off, 0);
    sig_default(SIGUSR1);
    return r == 0 && st_got == SIGUSR1 && on && st_alt_flags == 1 && old.flags == 0 && old.sp == (void *)st_alt;
}

/* A fault's handler sees the faulting address and, by moving the
 * saved rip past the instruction, lets the program continue. */
static void st_segv(int sig, void *info, void *uc)
{
    st_got = sig;
    st_addr = *(ulong *)((char *)info + 16);            /* si_addr */
    *(ulong *)((char *)uc + 168) += 3;                  /* uc_mcontext.gregs[REG_RIP]: past the 3-byte store */
}

static int st_fault(void)
{
    ulong bad = 0x10000000;
    st_got = 0;
    st_addr = 0;
    sigaction_(SIGSEGV, st_segv, 0, 0);
    __asm__ volatile ("movb $1, (%%rax)" : : "a"(bad) : "memory");
    sig_default(SIGSEGV);
    return st_got == SIGSEGV && st_addr == bad;
}

/* A store to p faults; what the handler saw: the signal, si_code
 * (SEGV_MAPERR 1, SEGV_ACCERR 2) and whether si_addr was p. */
static volatile int st_code;
static void st_segv_code(int sig, void *info, void *uc)
{
    st_got = sig;
    st_addr = *(ulong *)((char *)info + 16);            /* si_addr */
    st_code = *(int *)((char *)info + 8);               /* si_code */
    *(ulong *)((char *)uc + 168) += 3;
}

static inline long st_store_faults(char *p)
{
    st_got = 0;
    st_addr = 0;
    st_code = 0;
    sigaction_(SIGSEGV, st_segv_code, SA_SIGINFO, 0);
    __asm__ volatile ("movb $1, (%%rax)" : : "a"(p) : "memory");
    sig_default(SIGSEGV);
    if (st_got == 0)
        return 0;                                       /* no fault */
    return st_got == SIGSEGV && st_addr == (ulong)p ? st_code : -1;
}

/* wait4 is interrupted by a signal that has a handler. */
static int st_eintr(void)
{
    long self = getpid(), r;
    int status = 0;
    st_got = 0;
    sigaction_(SIGUSR1, st_handler, 0, 0);
    long sleeper = fork();
    if (sleeper == 0) {
        struct timespec w = { 0, 300000000 };
        nanosleep(&w, 0);
        exit_group(0);
    }
    long killer = fork();
    if (killer == 0) {
        struct timespec w = { 0, 60000000 };
        nanosleep(&w, 0);
        kill(self, SIGUSR1);
        exit_group(0);
    }
    r = wait4(sleeper, &status, 0);
    int ok = r == -4 && st_got == SIGUSR1;
    for (;;) {
        r = wait4(-1, &status, 0);
        if (r == -10)
            break;
    }
    sig_default(SIGUSR1);
    return ok;
}

/* A child's exit sends SIGCHLD to a parent that handles it. */
static int st_sigchld(void)
{
    int status = 0;
    long r;
    st_got = 0;
    sigaction_(SIGCHLD, st_handler, 0, 0);
    long c = fork();
    if (c == 0)
        exit_group(0);
    do
        r = wait4(c, &status, 0);
    while (r == -4);
    sig_default(SIGCHLD);
    return r == c && st_got == SIGCHLD;
}
