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
static inline long sys7(long n, long a, long b, long c, long d, long e, long f)
{
    long r;
    register long r10 __asm__("r10") = d;
    register long r8 __asm__("r8") = e;
    register long r9 __asm__("r9") = f;
    __asm__ volatile ("syscall" : "=a"(r) : "a"(n), "D"(a), "S"(b), "d"(c), "r"(r10), "r"(r8), "r"(r9)
                      : "rcx", "r11", "memory");
    return r;
}

#define SYS_read 0
#define SYS_write 1
#define SYS_close 3
#define SYS_pipe 22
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
#define SYS_mmap 9
#define SYS_mprotect 10
#define SYS_munmap 11
#define SYS_brk 12
#define SYS_rt_sigaction 13
#define SYS_rt_sigprocmask 14
#define SYS_ioctl 16
#define SYS_writev 20
#define SYS_sched_yield 24
#define SYS_madvise 28
#define SYS_nanosleep 35
#define SYS_uname 63
#define SYS_getuid 102
#define SYS_getgid 104
#define SYS_geteuid 107
#define SYS_getegid 108
#define SYS_getppid 110
#define SYS_arch_prctl 158
#define SYS_set_tid_address 218
#define SYS_clock_gettime 228
#define SYS_set_robust_list 273
#define SYS_prlimit64 302
#define SYS_getrandom 318

#define CLONE_VM 0x100
#define CLONE_FS 0x200
#define CLONE_FILES 0x400
#define CLONE_SIGHAND 0x800
#define CLONE_THREAD 0x10000
#define SIGKILL 9

static inline long read(int fd, void *p, ulong n) { return sys3(SYS_read, fd, (long)p, (long)n); }
static inline long write(int fd, const void *p, ulong n) { return sys3(SYS_write, fd, (long)p, (long)n); }
static inline long close(int fd) { return sys3(SYS_close, fd, 0, 0); }
static inline long pipe(int fds[2]) { return sys3(SYS_pipe, (long)fds, 0, 0); }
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

/* Item 12's calls, as a static musl program makes them. */
struct iovec { const void *base; ulong len; };
struct timespec { long sec, nsec; };
struct ksigaction { void (*handler)(int); ulong flags; void (*restorer)(void); ulong mask; };
struct utsname { char f[6][65]; };
#define SIG_DFL ((void (*)(int))0)
#define SIG_IGN ((void (*)(int))1)
#define SIG_BLOCK 0
#define SIG_SETMASK 2
#define SIGUSR1 10
#define SIGPIPE 13
#define SIGTERM 15
#define PROT_NONE 0
#define PROT_READ 1
#define PROT_WRITE 2
#define PROT_EXEC 4
#define MAP_PRIVATE 2
#define MAP_ANONYMOUS 0x20
#define MADV_DONTNEED 4
#define CLOCK_MONOTONIC 1
#define ARCH_SET_FS 0x1002
#define ARCH_GET_FS 0x1003
#define RLIMIT_STACK 3
#define TIOCGWINSZ 0x5413
static inline long writev(int fd, const struct iovec *iov, int n) { return sys3(SYS_writev, fd, (long)iov, n); }
static inline long uname(struct utsname *u) { return sys3(SYS_uname, (long)u, 0, 0); }
static inline long clock_gettime(int clk, struct timespec *ts) { return sys3(SYS_clock_gettime, clk, (long)ts, 0); }
static inline long nanosleep(const struct timespec *req, struct timespec *rem) { return sys3(SYS_nanosleep, (long)req, (long)rem, 0); }
static inline long getrandom(void *p, ulong n, unsigned flags) { return sys3(SYS_getrandom, (long)p, (long)n, flags); }
static inline long brk(void *p) { return sys3(SYS_brk, (long)p, 0, 0); }
static inline long mmap(void *a, ulong len, int prot, int flags, int fd, long off)
{
    return sys7(SYS_mmap, (long)a, (long)len, prot, flags, fd, off);
}
static inline long munmap(void *a, ulong len) { return sys3(SYS_munmap, (long)a, (long)len, 0); }
static inline long mprotect(void *a, ulong len, int prot) { return sys3(SYS_mprotect, (long)a, (long)len, prot); }
static inline long madvise(void *a, ulong len, int adv) { return sys3(SYS_madvise, (long)a, (long)len, adv); }
static inline long rt_sigaction(int sig, const struct ksigaction *a, struct ksigaction *o)
{
    return sys6(SYS_rt_sigaction, sig, (long)a, (long)o, 8, 0);
}
static inline long rt_sigprocmask(int how, const ulong *set, ulong *oset)
{
    return sys6(SYS_rt_sigprocmask, how, (long)set, (long)oset, 8, 0);
}
static inline long prlimit64(long pid, int res, const ulong *nw, ulong *old)
{
    return sys6(SYS_prlimit64, pid, res, (long)nw, (long)old, 0);
}
static inline long arch_prctl(int code, ulong addr) { return sys3(SYS_arch_prctl, code, (long)addr, 0); }
static inline long set_tid_address(int *p) { return sys3(SYS_set_tid_address, (long)p, 0, 0); }
static inline long ioctl(int fd, ulong req, void *arg) { return sys3(SYS_ioctl, fd, (long)req, (long)arg); }
static inline long sched_yield(void) { return sys3(SYS_sched_yield, 0, 0, 0); }
static inline long getppid(void) { return sys3(SYS_getppid, 0, 0, 0); }
static inline long getuid(void) { return sys3(SYS_getuid, 0, 0, 0); }
static inline long geteuid(void) { return sys3(SYS_geteuid, 0, 0, 0); }
static inline long getgid(void) { return sys3(SYS_getgid, 0, 0, 0); }
static inline long getegid(void) { return sys3(SYS_getegid, 0, 0, 0); }
static inline int streq_(const char *a, const char *b) { while (*a && *a == *b) a++, b++; return *a == *b; }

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
