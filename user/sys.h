/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The system calls as a static Linux x86-64 program makes them:
 * number in rax, arguments in rdi, rsi, rdx, r10, r8, result in rax,
 * rcx and r11 clobbered. These programs are the kernel's boot
 * exercise for processes (PLAN.md, item 11); they use nothing of
 * the kernel but this convention. */
#pragma once

typedef unsigned long ulong;

static inline long sys6(long n, long a, long b, long c, long d, long e)
{
    long r;
    register long r10 __asm__("r10") = d;
    register long r8 __asm__("r8") = e;
    __asm__ volatile ("syscall" : "=a"(r) : "a"(n), "D"(a), "S"(b), "d"(c), "r"(r10), "r"(r8)
                      : "rcx", "r11", "memory");
    return r;
}
static inline long sys3(long n, long a, long b, long c) { return sys6(n, a, b, c, 0, 0); }

#define SYS_write 1
#define SYS_getpid 39
#define SYS_clone 56
#define SYS_fork 57
#define SYS_vfork 58
#define SYS_execve 59
#define SYS_exit 60
#define SYS_wait4 61
#define SYS_kill 62
#define SYS_gettid 186
#define SYS_exit_group 231

#define CLONE_VM 0x100
#define CLONE_FS 0x200
#define CLONE_FILES 0x400
#define CLONE_SIGHAND 0x800
#define CLONE_THREAD 0x10000
#define SIGKILL 9

static inline long write(int fd, const void *p, ulong n) { return sys3(SYS_write, fd, (long)p, (long)n); }
static inline long getpid(void) { return sys3(SYS_getpid, 0, 0, 0); }
static inline long gettid(void) { return sys3(SYS_gettid, 0, 0, 0); }
static inline long fork(void) { return sys3(SYS_fork, 0, 0, 0); }
static inline long vfork_raw(void) { return sys3(SYS_vfork, 0, 0, 0); }
static inline long execve(const char *path, char *const argv[], char *const envp[])
{
    return sys3(SYS_execve, (long)path, (long)argv, (long)envp);
}
static inline __attribute__((noreturn)) void exit_thread(int code)
{
    sys3(SYS_exit, code, 0, 0);
    for (;;) ;
}
static inline __attribute__((noreturn)) void exit_group(int code)
{
    sys3(SYS_exit_group, code, 0, 0);
    for (;;) ;
}
static inline long wait4(long pid, int *status, int options) { return sys6(SYS_wait4, pid, (long)status, options, 0, 0); }
static inline long kill(long pid, int sig) { return sys3(SYS_kill, pid, sig, 0); }

/* A thread by clone: fn runs on the new stack and the thread exits
 * when it returns; the caller gets the thread id. Written in
 * assembly because the child continues on another stack. */
long clone_thread(void (*fn)(void), void *stack_top);

/* Tiny output helpers: a line is gathered and written whole, so the
 * kernel's one write keeps it from interleaving with other CPUs'
 * lines (the console lock is held for one write). */
static inline ulong strlen_(const char *s) { ulong n = 0; while (s[n]) n++; return n; }
static char line_[240];
static ulong line_n_;
static inline void puts_(const char *s)
{
    while (*s != 0 && line_n_ < sizeof line_)
        line_[line_n_++] = *s++;
    if (line_n_ > 0 && line_[line_n_ - 1] == '\n') {
        write(1, line_, line_n_);
        line_n_ = 0;
    }
}
static inline void putnum(long v)
{
    char b[24]; int i = 23; b[i] = 0;
    ulong u = v < 0 ? (ulong)-v : (ulong)v;
    do { b[--i] = (char)('0' + u % 10); u /= 10; } while (u);
    if (v < 0) b[--i] = '-';
    puts_(&b[i]);
}
