/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The second differential test (test/diff/run.sh, syscall/ABI.md): a
 * hosted C program linked statically against musl 1.2.5
 * (tools/musl-build.sh), so the calls are the ones a real libc makes
 * and not ones written to fit this kernel: the startup before main,
 * stdio, the allocator's heap and mappings, the signal calls behind
 * sigaction, the clock, and exit handlers. It runs as init on the
 * reference Linux kernel and on this one and prints one "t: " line
 * per fact both must agree on. It ends by sleeping, so neither kernel
 * has an init exit to react to. */
#include <errno.h>
#include <setjmp.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/syscall.h>
#include <sys/time.h>
#include <sys/utsname.h>
#include <sys/wait.h>
#include <ucontext.h>
#include <time.h>
#include <unistd.h>

static volatile sig_atomic_t got;

static void on_signal(int sig)
{
    got = sig;
}

/* What a handler finds in the floating-point registers: the initial
 * state, whatever the interrupted code had there, which comes back at
 * the return. */
static unsigned fp_mxcsr, fp_fcw;
static double fp_xmm7;

static void on_fp(int sig)
{
    unsigned short cw;
    (void)sig;
    __asm__ volatile("stmxcsr %0" : "=m"(fp_mxcsr));
    __asm__ volatile("fnstcw %0" : "=m"(cw));
    __asm__ volatile("movsd %%xmm7, %0" : "=m"(fp_xmm7));
    fp_fcw = cw;
    unsigned mine = 0x5f80;                 /* the handler's own change does not outlive it */
    __asm__ volatile("ldmxcsr %0" : : "m"(mine));
}

static void fp_in_handler(void)
{
    struct sigaction sa;
    memset(&sa, 0, sizeof sa);
    sa.sa_handler = on_fp;
    sigemptyset(&sa.sa_mask);
    sigaction(SIGUSR1, &sa, NULL);
    unsigned down = 0x3f80, after;          /* round down, SSE and x87 */
    unsigned short cwdown = 0x077f, cwafter;
    double seven = 7.5;
    __asm__ volatile("ldmxcsr %0" : : "m"(down));
    __asm__ volatile("fldcw %0" : : "m"(cwdown));
    __asm__ volatile("movsd %0, %%xmm7" : : "m"(seven) : "xmm7");
    kill(getpid(), SIGUSR1);
    __asm__ volatile("stmxcsr %0" : "=m"(after));
    __asm__ volatile("fnstcw %0" : "=m"(cwafter));
    unsigned calm = 0x1f80;
    unsigned short cwcalm = 0x037f;
    __asm__ volatile("ldmxcsr %0" : : "m"(calm));
    __asm__ volatile("fldcw %0" : : "m"(cwcalm));
    unsigned h_mxcsr = fp_mxcsr, h_fcw = fp_fcw, a_fcw = cwafter;
    int h_xmm = (int)(fp_xmm7 * 2);
    printf("t: handler's fp state: mxcsr %x fcw %x xmm7 %d\n", h_mxcsr, h_fcw, h_xmm);
    printf("t: after the handler: mxcsr %x fcw %x\n", after, a_fcw);
}

/* The registers read back across a signal and across a fork. The
 * kernel saves nothing when a thread enters it: the registers stay
 * in the CPU, and what a signal frame and a child get is what the
 * kernel saves when it reads the thread's area. So xmm7 is set, the
 * system call made and xmm7 read back by three instructions in a
 * row, with no library code between that could hide a stale image. */
static long fp_call(double in, long nr, long a, long b, double *out)
{
    long r;
    register long r10 __asm__("r10") = 0;
    register long r8 __asm__("r8") = 0;
    __asm__ volatile("movsd %[in], %%xmm7\n\tsyscall\n\tmovsd %%xmm7, %[out]"
                     : "=a"(r), [out] "=m"(*out)
                     : "a"(nr), "D"(a), "S"(b), "d"(0L), "r"(r10), "r"(r8), [in] "m"(in)
                     : "rcx", "r11", "xmm7", "memory");
    return r;
}

static double fr_xmm7;
static unsigned fr_mxcsr, fr_cwd;

static void on_fp_frame(int sig, siginfo_t *si, void *ctx)
{
    ucontext_t *uc = ctx;
    struct _fpstate *fp = (struct _fpstate *)uc->uc_mcontext.fpregs;
    (void)sig;
    (void)si;
    memcpy(&fr_xmm7, &fp->_xmm[7], sizeof fr_xmm7);   /* the interrupted code's, in the frame */
    fr_mxcsr = fp->mxcsr;
    fr_cwd = fp->cwd;
    double one = 1.0;                                 /* and the handler's own do not outlive it */
    unsigned mine = 0x5f80;
    __asm__ volatile("movsd %0, %%xmm7" : : "m"(one) : "xmm7");
    __asm__ volatile("ldmxcsr %0" : : "m"(mine));
}

static void fp_across(void)
{
    struct sigaction sa;
    memset(&sa, 0, sizeof sa);
    sa.sa_sigaction = on_fp_frame;
    sa.sa_flags = SA_SIGINFO;
    sigemptyset(&sa.sa_mask);
    sigaction(SIGUSR2, &sa, NULL);
    long pid = getpid();
    unsigned down = 0x3f80, calm = 0x1f80, after;
    unsigned short cwdown = 0x077f, cwcalm = 0x037f, cwafter;
    double back = 0;

    __asm__ volatile("ldmxcsr %0" : : "m"(down));
    __asm__ volatile("fldcw %0" : : "m"(cwdown));
    fp_call(7.5, SYS_kill, pid, SIGUSR2, &back);
    __asm__ volatile("stmxcsr %0" : "=m"(after));
    __asm__ volatile("fnstcw %0" : "=m"(cwafter));
    __asm__ volatile("ldmxcsr %0" : : "m"(calm));
    __asm__ volatile("fldcw %0" : : "m"(cwcalm));
    int f_xmm = (int)(fr_xmm7 * 2), b_xmm = (int)(back * 2);
    unsigned f_mxcsr = fr_mxcsr, f_cwd = fr_cwd, b_cw = cwafter;
    printf("t: fp in the signal frame: xmm7 %d mxcsr %x cwd %x\n", f_xmm, f_mxcsr, f_cwd);
    printf("t: fp back from the handler: xmm7 %d mxcsr %x fcw %x\n", b_xmm, after, b_cw);

    back = 0;
    __asm__ volatile("ldmxcsr %0" : : "m"(down));
    __asm__ volatile("fldcw %0" : : "m"(cwdown));
    long child = fp_call(6.25, SYS_clone, SIGCHLD, 0, &back);
    __asm__ volatile("stmxcsr %0" : "=m"(after));
    __asm__ volatile("fnstcw %0" : "=m"(cwafter));
    if (child == 0)                                   /* the child has its parent's registers */
        _exit((back == 6.25) | (after == down) << 1 | (cwafter == cwdown) << 2);
    __asm__ volatile("ldmxcsr %0" : : "m"(calm));
    __asm__ volatile("fldcw %0" : : "m"(cwcalm));
    int st = 0;
    waitpid((pid_t)child, &st, 0);
    int c_ok = WIFEXITED(st) ? WEXITSTATUS(st) : -1;
    b_xmm = (int)(back * 4);
    b_cw = cwafter;
    printf("t: fp across a fork: child %d parent xmm7 %d mxcsr %x fcw %x\n", c_ok, b_xmm, after, b_cw);
}

static int by_value(const void *a, const void *b)
{
    int x = *(const int *)a, y = *(const int *)b;
    return (x > y) - (x < y);
}

static jmp_buf env;

int main(void)
{
    printf("t: hello from musl\n");
    printf("t: getpid %d getppid %d\n", (int)getpid(), (int)getppid());

    /* the formatter, integer and floating point */
    printf("t: printf %d %u %x %s %c\n", -42, 42u, 0xbeefu, "str", 'c');
    double third = 1.0 / 3.0;
    printf("t: double %.6f %g %e\n", third, 1e10 * third, 2.5e-3);
    printf("t: long double %.10Lf\n", 2.0L / 3.0L);
    char buf[64];
    int n = snprintf(buf, sizeof buf, "%05d|%-6s|%+.2f", 7, "ab", 3.14159);
    printf("t: snprintf %d %s\n", n, buf);
    printf("t: strtod %.3f strtol %ld\n", strtod("2.718281828", NULL), strtol("-123456", NULL, 10));

    /* the allocator: small objects, a large one (its own mapping),
     * growth, and everything given back */
    char *small[64];
    int ok = 1;
    for (int i = 0; i < 64; i++) {
        small[i] = malloc(16 + 40 * (size_t)i);
        if (small[i] == NULL)
            ok = 0;
        else
            memset(small[i], i, 16 + 40 * (size_t)i);
    }
    for (int i = 0; i < 64; i++)
        if (small[i] != NULL && (small[i][0] != i || small[i][15 + 40 * i] != i))
            ok = 0;
    printf("t: malloc small %d\n", ok);
    size_t big_len = 4u << 20;
    unsigned char *big = malloc(big_len);
    ok = big != NULL;
    if (ok) {
        for (size_t i = 0; i < big_len; i += 4096)
            big[i] = (unsigned char)(i >> 12);
        for (size_t i = 0; i < big_len; i += 4096)
            if (big[i] != (unsigned char)(i >> 12))
                ok = 0;
    }
    printf("t: malloc big %d\n", ok);
    big = realloc(big, 2 * big_len);
    printf("t: realloc big %d kept %d\n", big != NULL, big != NULL && big[4096 * 5] == 5);
    free(big);
    for (int i = 0; i < 64; i++)
        free(small[i]);
    int *zeroed = calloc(1000, sizeof *zeroed);
    long sum = 0;
    for (int i = 0; zeroed != NULL && i < 1000; i++)
        sum += zeroed[i];
    printf("t: calloc %d sum %ld\n", zeroed != NULL, sum);
    free(zeroed);

    /* a mapping of our own */
    void *m = mmap(NULL, 3 * 4096, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    printf("t: mmap %d\n", m != MAP_FAILED);
    if (m != MAP_FAILED) {
        memset(m, 0x5a, 3 * 4096);
        printf("t: munmap %d\n", munmap(m, 3 * 4096));
    }

    /* library code with no calls: sorting, strings, a non-local jump */
    int v[] = { 9, -3, 7, 0, 12, 5, -8, 2 };
    qsort(v, sizeof v / sizeof v[0], sizeof v[0], by_value);
    printf("t: qsort %d %d %d %d %d %d %d %d\n", v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7]);
    printf("t: strstr %s strlen %zu\n", strstr("differential", "rent"), strlen("pebblebed"));
    int back = setjmp(env);
    if (back == 0)
        longjmp(env, 3);
    printf("t: longjmp %d\n", back);

    /* errors as libc reports them */
    errno = 0;
    long r = write(-1, "x", 1);
    printf("t: write to -1: %ld errno %d (%s)\n", r, errno, strerror(errno));
    errno = 0;
    r = kill(4242, 0);
    printf("t: kill 4242: %ld errno %d (%s)\n", r, errno, strerror(errno));

    /* signals through libc's sigaction and its restorer */
    struct sigaction sa;
    memset(&sa, 0, sizeof sa);
    sa.sa_handler = on_signal;
    sigemptyset(&sa.sa_mask);
    printf("t: sigaction %d\n", sigaction(SIGUSR1, &sa, NULL));
    printf("t: kill self %d\n", kill(getpid(), SIGUSR1));
    printf("t: handler saw %d\n", (int)got);
    fp_in_handler();
    fp_across();
    sigaction(SIGUSR1, &sa, NULL);
    sigset_t set, old;
    sigemptyset(&set);
    sigaddset(&set, SIGUSR2);
    sa.sa_handler = on_signal;
    sigaction(SIGUSR2, &sa, NULL);
    sigprocmask(SIG_BLOCK, &set, &old);
    got = 0;
    kill(getpid(), SIGUSR2);
    printf("t: blocked, saw %d\n", (int)got);
    sigprocmask(SIG_SETMASK, &old, NULL);
    printf("t: unblocked, saw %d\n", (int)got);
    printf("t: signal() old is default %d\n", signal(SIGUSR1, SIG_IGN) == on_signal);

    /* the clock and a sleep */
    struct timespec a, b;
    clock_gettime(CLOCK_MONOTONIC, &a);
    usleep(30000);
    clock_gettime(CLOCK_MONOTONIC, &b);
    long ms = (b.tv_sec - a.tv_sec) * 1000 + (b.tv_nsec - a.tv_nsec) / 1000000;
    printf("t: slept at least 30 ms %d, under 500 ms %d\n", ms >= 30, ms < 500);

    /* the wall clock (PLAN.md, s2a): its value differs from boot to
     * boot, so the lines are properties of it. Its year is this one
     * or later, and four readings, by clock_gettime, gettimeofday,
     * time and clock_gettime again, do not go backwards. */
    struct timespec w0, w1;
    struct timeval tv;
    clock_gettime(CLOCK_REALTIME, &w0);
    gettimeofday(&tv, NULL);
    time_t now = time(NULL);
    clock_gettime(CLOCK_REALTIME, &w1);
    struct tm tm;
    gmtime_r(&now, &tm);
    int fwd = w0.tv_sec <= tv.tv_sec && tv.tv_sec <= now && now <= w1.tv_sec &&
              (w1.tv_sec > w0.tv_sec || w1.tv_nsec >= w0.tv_nsec);
    printf("t: realtime year at least 2026 %d, readings not backwards %d\n", tm.tm_year + 1900 >= 2026, fwd);

    struct utsname u;
    int ur = uname(&u);   /* the sysname is Linux on the reference, Punix here */
    printf("t: uname %d sysname known %d machine %s\n", ur,
           !strcmp(u.sysname, "Linux") || !strcmp(u.sysname, "Punix"), u.machine);
    printf("t: page size %ld\n", sysconf(_SC_PAGESIZE));
    printf("t: isatty(7) %d errno %d\n", isatty(7), errno);

    fflush(stdout);
    fprintf(stderr, "t: stderr unbuffered\n");
    for (;;)
        sleep(1);
}
