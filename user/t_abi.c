/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The first differential test (test/diff/run.sh, syscall/ABI.md): run
 * as init on the reference Linux kernel and on this one, it prints
 * one "t: " line per fact that both must agree on, and nothing that
 * legitimately differs (addresses, times, random bytes, the
 * release string). It ends by sleeping, so the kernel it runs on
 * has no init exit to react to. */
#include "sys.h"
#include "sigtest.h"

static void line(const char *what, long v)
{
    puts_("t: ");
    puts_(what);
    puts_(" ");
    putnum(v);
    puts_("\n");
}

static void lines(const char *what, const char *s)
{
    puts_("t: ");
    puts_(what);
    puts_(" ");
    puts_(s);
    puts_("\n");
}

int main(int argc, char **argv, char **envp)
{
    (void)argv; (void)envp;
    line("argc", argc);
    line("getpid", getpid());
    line("getppid", getppid());
    line("gettid == getpid", gettid() == getpid());
    line("getuid", getuid());
    line("geteuid", geteuid());
    line("getgid", getgid());
    line("getegid", getegid());

    struct utsname u;
    line("uname", uname(&u));
    line("sysname known", streq_(u.f[0], "Linux") || streq_(u.f[0], "Punix"));
    lines("machine", u.f[4]);

    char *b0 = (char *)brk(0);
    char *b1 = (char *)brk(b0 + 2 * 4096);
    line("brk grows by two pages", b1 == b0 + 2 * 4096);
    b0[0] = 1; b1[-1] = 2;
    line("heap is zeroed between", b0[4096] == 0);
    line("brk shrinks back", (char *)brk(b0) == b0);
    line("brk below start is refused", (char *)brk(b0 - 4096) == b0);

    char *m = (char *)mmap(0, 3 * 4096, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    line("mmap succeeds", (long)m > 0);
    m[0] = 'a'; m[3 * 4096 - 1] = 'z';
    line("mmap is zeroed", m[4096] == 0);
    line("madvise of mapped pages", madvise(m, 3 * 4096, MADV_DONTNEED));
    line("munmap", munmap(m, 3 * 4096));
    line("madvise of unmapped pages", madvise(m, 3 * 4096, MADV_DONTNEED));
    line("mmap of a bad fd", mmap(0, 4096, PROT_READ, MAP_PRIVATE, 7, 0));
    line("mmap of length 0", mmap(0, 0, PROT_READ, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0));
    line("munmap unaligned", munmap((void *)1, 4096));

    char *rv = (char *)mmap(0, 4 * 4096, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    line("a reservation", (long)rv > 0);
    line("a store to a reserved page", st_store_faults(rv));
    line("mprotect of a reservation", mprotect(rv + 4096, 3 * 4096, PROT_READ | PROT_WRITE));
    rv[4096] = 'g';
    line("the page is writable and zeroed", rv[4096] == 'g' && rv[3 * 4096] == 0);
    line("the guard stays reserved", st_store_faults(rv));
    line("mprotect to read-only", mprotect(rv + 4096, 4096, PROT_READ));
    line("a store to a read-only page", st_store_faults(rv + 4096));
    line("the page kept its byte", rv[4096] == 'g');
    line("mprotect back to writable", mprotect(rv + 4096, 4096, PROT_READ | PROT_WRITE));
    line("a store after widening", st_store_faults(rv + 4096));
    line("mprotect to PROT_NONE", mprotect(rv + 2 * 4096, 4096, PROT_NONE));
    rv[4096] = 'k';                                  /* the neighbour is untouched */
    line("a store to a kept page", st_store_faults(rv + 2 * 4096));
    line("the neighbour still writable", rv[4096] == 'k');
    line("mprotect back from PROT_NONE", mprotect(rv + 2 * 4096, 4096, PROT_READ | PROT_WRITE));
    line("the kept page kept its contents", rv[2 * 4096] == 0 && rv[2 * 4096 + 7] == 0);
    rv[2 * 4096 + 7] = 'z';
    line("mprotect to PROT_NONE again", mprotect(rv + 2 * 4096, 4096, PROT_NONE));
    line("mprotect back to read-only", mprotect(rv + 2 * 4096, 4096, PROT_READ));
    line("the byte survived the round trip", rv[2 * 4096 + 7] == 'z');
    line("mprotect of a hole", mprotect((void *)0x10000000, 4096, PROT_READ));  /* never mapped on either */
    line("mprotect unaligned", mprotect(rv + 1, 4096, PROT_READ));
    line("mprotect of length 0", mprotect(rv, 0, PROT_READ));
    line("munmap of the guard and pages", munmap(rv, 4 * 4096));
    line("a store after the munmap", st_store_faults(rv + 4096));

    struct iovec iov[2] = { { "t: writev ", 10 }, { "gathers\n", 8 } };
    line("writev count", writev(1, iov, 2));
    static char big[600];
    for (int i = 0; i < 599; i++) big[i] = 'y';
    big[599] = '\n';
    line("long write", write(1, big, 600) == 600);

    ulong set = 1ul << (SIGUSR1 - 1), oset = 0;
    line("sigprocmask block", rt_sigprocmask(SIG_BLOCK, &set, 0));
    rt_sigprocmask(SIG_SETMASK, 0, &oset);
    line("mask read back", (long)oset);
    ulong none = 0;
    rt_sigprocmask(SIG_SETMASK, &none, 0);
    line("sigprocmask bad size", sys6(SYS_rt_sigprocmask, SIG_BLOCK, (long)&set, 0, 4, 0));
    struct ksigaction ign = { SIG_IGN, 0, 0, 0 }, old = { 0, 0, 0, 0 };
    line("sigaction ignore", rt_sigaction(SIGTERM, &ign, 0));
    rt_sigaction(SIGTERM, 0, &old);
    line("sigaction read back", old.handler == SIG_IGN);
    line("sigaction on SIGKILL", rt_sigaction(9, &ign, 0));
    line("kill of an ignored signal", kill(getpid(), SIGTERM));
    line("kill with signal 0", kill(getpid(), 0));
    line("kill of a bad signal", kill(getpid(), 99));

    ulong lim[2];
    line("prlimit stack", prlimit64(0, RLIMIT_STACK, 0, lim));
    line("prlimit bad resource", prlimit64(0, 99, 0, lim));

    static ulong tls = 42;
    line("arch_prctl set fs", arch_prctl(ARCH_SET_FS, (ulong)&tls));
    ulong seen = 0;
    __asm__ volatile ("movq %%fs:0, %0" : "=r"(seen));
    line("fs reads the word", (long)seen);
    ulong fs = 0;
    arch_prctl(ARCH_GET_FS, (ulong)&fs);
    line("get fs agrees", fs == (ulong)&tls);
    line("arch_prctl bad code", arch_prctl(0x9999, 0));

    static int tid_word;
    line("set_tid_address", set_tid_address(&tid_word) == gettid());
    line("set_robust_list", sys3(SYS_set_robust_list, 0, 24, 0));
    struct timespec ts0, ts1, req = { 0, 30000000 };
    line("clock_gettime", clock_gettime(CLOCK_MONOTONIC, &ts0));
    line("nanosleep", nanosleep(&req, 0));
    clock_gettime(CLOCK_MONOTONIC, &ts1);
    long el = (ts1.sec - ts0.sec) * 1000000000l + (ts1.nsec - ts0.nsec);
    line("time advanced by at least the sleep", el >= 30000000);
    line("clock_gettime bad clock", clock_gettime(99, &ts0));
    line("nanosleep bad nsec", nanosleep(&(struct timespec){ 0, 2000000000 }, 0));
    unsigned char rnd[32];
    line("getrandom", getrandom(rnd, 32, 0));
    line("sched_yield", sched_yield());
    line("unknown call", sys3(999, 0, 0, 0));
    line("write to a kernel address", write(1, (void *)0xffff800000000000ul, 4));
    line("write to an unmapped address", write(1, (void *)0x10000000ul, 4));
    line("wait4 with no children", wait4(-1, 0, 0));

    long pid = fork();
    if (pid == 0)
        exit_group(7);
    int status = 0;
    long r = wait4(pid, &status, 0);
    line("child reaped", r == pid);
    line("child status", status);
    pid = fork();
    if (pid == 0) {
        struct timespec w = { 1, 0 };
        nanosleep(&w, 0);
        exit_group(0);
    }
    kill(pid, 9);
    wait4(pid, &status, 0);
    line("killed child status", status);

    line("a handler runs and returns", st_basic());
    line("SA_RESETHAND", st_resethand());
    line("the alternate stack", st_altstack());
    line("a fault's handler", st_fault());
    line("wait4 interrupted by a handler's signal", st_eintr());
    line("SIGCHLD to a handler", st_sigchld());
    struct stack_t_ small = { st_alt, 0, 100 };
    line("sigaltstack too small", sigaltstack(&small, 0));
    line("sigaltstack bad flags", sigaltstack(&(struct stack_t_){ st_alt, 64, sizeof st_alt }, 0));

    puts_("t: done\n");
    for (;;) {
        struct timespec w = { 10, 0 };
        nanosleep(&w, 0);
    }
}
