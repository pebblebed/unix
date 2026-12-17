/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The first process of the boot exercise (PLAN.md, item 11): fork and
 * exec, wait and the status, a thread by clone, vfork and exec, kill
 * and the signal status, exit_group with a thread still running, the
 * floating-point state across switches (item 12), and the end. Every
 * line it prints is checked by the harness. */
#include "sys.h"
#include "sigtest.h"

/* A sum in double precision, long enough to be preempted several
 * times; the same value every time only if the x87, SSE and MXCSR
 * state of this process survives every switch and crossing. */
#define FPU_TERMS 1000000
static long fpu_sum(void)
{
    double acc = 0.0;
    for (long i = 1; i <= FPU_TERMS; i++)
        acc += 1.0 / (double)i;
    return (long)(acc * 1000000.0);
}

/* The same state across the syscall path: an SSE register holds a
 * pattern of this process's own across each of many getpid calls,
 * with more processes doing so than there are CPUs, so a preemption
 * anywhere in the kernel's entry or return runs another pattern's
 * owner in between. The count of calls after which the register no
 * longer held the pattern. */
#define FPU_CALLS 400000
#define FPU_PROCS 8
static long fpu_calls_bad(unsigned long pattern)
{
    long bad = 0;
    for (long i = 0; i < FPU_CALLS; i++) {
        unsigned long got;
        long nr = 39;                       /* getpid */
        __asm__ volatile ("movq %[p], %%xmm7\n\t"
                          "syscall\n\t"
                          "movq %%xmm7, %[g]"
                          : [g] "=&r"(got), "+a"(nr)
                          : [p] "r"(pattern)
                          : "rcx", "r11", "xmm7", "memory", "cc");
        if (got != pattern)
            bad++;
    }
    return bad;
}

static volatile int thread_done;
static char thread_stack[4096] __attribute__((aligned(16)));

static void thread_main(void)
{
    puts_("init: thread ");
    putnum(gettid());
    puts_(" says hi\n");
    thread_done = 1;
}

static void spin_forever(void)
{
    for (;;)
        __asm__ volatile ("pause");
}

static void report(const char *what, long pid, int status)
{
    puts_("init: ");
    puts_(what);
    puts_(" child ");
    putnum(pid);
    if ((status & 0x7f) == 0) {
        puts_(" exited with status ");
        putnum((status >> 8) & 0xff);
    } else {
        puts_(" killed by signal ");
        putnum(status & 0x7f);
    }
    puts_("\n");
}

/* Item 12's calls: each check prints its name only when it fails,
 * and the count of passes ends the block; the harness checks the
 * count. */
static int checks, passes;
static void check(const char *what, int ok)
{
    checks++;
    if (ok) {
        passes++;
    } else {
        puts_("init: check failed: ");
        puts_(what);
        puts_("\n");
    }
}

static void on_usr1(int sig) { (void)sig; }
static ulong tls_word = 0x1234567887654321ul;

static void item12(void)
{
    long r, pid;
    int status;

    struct utsname u;
    r = uname(&u);
    check("uname", r == 0 && streq_(u.f[0], "Punix") && streq_(u.f[4], "x86_64"));

    struct timespec t0, t1, req = { 0, 25000000 };
    r = clock_gettime(CLOCK_MONOTONIC, &t0);
    r |= nanosleep(&req, 0);
    r |= clock_gettime(CLOCK_MONOTONIC, &t1);
    long el = (t1.sec - t0.sec) * 1000000000l + (t1.nsec - t0.nsec);
    check("nanosleep and clock_gettime", r == 0 && el >= 20000000 && el < 2000000000);

    unsigned char rnd[2][64];
    r = getrandom(rnd[0], 64, 0);
    r |= getrandom(rnd[1], 64, 0) ^ 64;
    int same = 1;
    for (int i = 0; i < 64; i++) same &= rnd[0][i] == rnd[1][i];
    check("getrandom", r == 64 && !same);

    char *b0 = (char *)brk(0);
    char *b1 = (char *)brk(b0 + 3 * 4096);
    int heap_ok = b1 == b0 + 3 * 4096;
    if (heap_ok) { b0[0] = 'h'; b0[3 * 4096 - 1] = 'p'; heap_ok = b0[0] == 'h' && b0[3 * 4096 - 1] == 'p'; }
    heap_ok = heap_ok && (char *)brk(b0) == b0 && (char *)brk(0) == b0;
    check("brk", heap_ok);

    char *m = (char *)mmap(0, 2 * 4096, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    int map_ok = (long)m > 0;
    if (map_ok) { m[0] = 'm'; m[2 * 4096 - 1] = 'p'; map_ok = m[0] == 'm' && m[2 * 4096 - 1] == 'p' && m[100] == 0; }
    map_ok = map_ok && madvise(m, 2 * 4096, MADV_DONTNEED) == 0 && munmap(m, 2 * 4096) == 0;
    check("mmap and munmap", map_ok);
    check("mmap of a file is EBADF", mmap(0, 4096, PROT_READ, MAP_PRIVATE, 3, 0) == -9);
    check("mmap of W+X is EPERM", mmap(0, 4096, PROT_READ | PROT_WRITE | PROT_EXEC, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0) == -1);

    static char big[700];
    for (int i = 0; i < 699; i++) big[i] = 'x';
    big[699] = '\n';
    check("a write longer than one chunk", write(1, big, 700) == 700);
    struct iovec iov[2] = { { "init: writev ", 13 }, { "works\n", 6 } };
    check("writev", writev(1, iov, 2) == 19);

    ulong set = 1ul << (SIGUSR1 - 1), oset = 0;
    r = rt_sigprocmask(SIG_BLOCK, &set, 0);
    r |= rt_sigprocmask(SIG_SETMASK, 0, &oset);
    check("rt_sigprocmask", r == 0 && oset == set);
    ulong none = 0;
    rt_sigprocmask(SIG_SETMASK, &none, 0);

    struct ksigaction sa = { on_usr1, 0, 0, 0 }, old = { 0, 0, 0, 0 };
    r = rt_sigaction(SIGUSR1, &sa, 0);
    r |= rt_sigaction(SIGUSR1, 0, &old);
    check("rt_sigaction stores a handler", r == 0 && old.handler == on_usr1);
    struct ksigaction ign = { SIG_IGN, 0, 0, 0 };
    r = rt_sigaction(SIGTERM, &ign, 0);
    r |= kill(getpid(), SIGTERM);
    check("an ignored signal does nothing", r == 0);

    /* The check tests only the mask: each side waits for the other
     * over a pipe, in place of two sleeps that could race (PEB-1134;
     * a late timer could let the child's 30 ms lapse before the
     * parent's 10 ms ended, and the check then failed with the
     * kernel innocent; whether the one failure seen under KVM was
     * that race is not known, the old check printed no status). The
     * child blocks SIGUSR1 and tells
     * the parent ('b'); the parent sends the signal and answers
     * ('g'); the child, still alive and still blocked after the
     * send, says so ('s'), and lifts the mask. A signal may take
     * effect only at the lift, so the check is: the handshake whole
     * and the child killed by SIGUSR1. Delivered early, the child
     * dies before 's' and the handshake fails; never delivered, the
     * child exits 3 and the status fails. The detail line below says
     * which, with the child's wait status. */
    int p2c[2], c2p[2];
    pipe(p2c);                               /* parent writes, child reads: the go-ahead */
    pipe(c2p);                               /* child writes, parent reads: 'b', then 's' */
    struct ksigaction pipe_ign = { SIG_IGN, 0, 0, 0 };
    rt_sigaction(SIGPIPE, &pipe_ign, 0);     /* a write into a dead child's pipe must not kill init */
    pid = fork();
    if (pid == 0) {
        char b = 'b', s = 's', g;
        ulong blk = 1ul << (SIGUSR1 - 1);
        rt_sigprocmask(SIG_BLOCK, &blk, 0);
        struct ksigaction dfl = { SIG_DFL, 0, 0, 0 };
        rt_sigaction(SIGUSR1, &dfl, 0);
        close(p2c[1]);
        close(c2p[0]);
        write(c2p[1], &b, 1);                /* blocked: the signal may be sent now */
        if (read(p2c[0], &g, 1) != 1)
            exit_group(4);                   /* the go-ahead never came */
        write(c2p[1], &s, 1);                /* alive after the send, still blocked */
        rt_sigprocmask(SIG_SETMASK, &none, 0);       /* unblocked: a pending signal takes effect now */
        exit_group(3);                               /* never reached if the signal was sent */
    }
    close(p2c[0]);
    close(c2p[1]);
    char got_b = 0, got_s = 0;
    int blocked = read(c2p[0], &got_b, 1) == 1 && got_b == 'b';
    int sent = kill(pid, SIGUSR1) == 0;
    int go = write(p2c[1], "g", 1) == 1;
    int said = read(c2p[0], &got_s, 1) == 1 && got_s == 's';
    int hand = blocked && sent && go && said;
    wait4(pid, &status, 0);
    close(p2c[1]);
    close(c2p[0]);
    struct ksigaction pipe_dfl = { SIG_DFL, 0, 0, 0 };
    rt_sigaction(SIGPIPE, &pipe_dfl, 0);     /* the default is back once the handshake is done */
    if (!hand || status != SIGUSR1) {
        puts_("init: blocked-signal detail: handshake ");
        putnum(hand);
        puts_(", child ");
        if ((status & 0x7f) == 0) {
            puts_("exited with status ");
            putnum((status >> 8) & 0xff);
        } else {
            puts_("killed by signal ");
            putnum(status & 0x7f);
        }
        puts_("\n");
    }
    check("a blocked signal waits for the mask", hand && status == SIGUSR1);

    ulong lim[2] = { 0, 0 };
    r = prlimit64(0, RLIMIT_STACK, 0, lim);
    check("prlimit64", r == 0 && lim[0] == 8 * 1024 * 1024 && lim[1] == lim[0]);

    r = arch_prctl(ARCH_SET_FS, (ulong)&tls_word);
    ulong seen = 0, fs = 0;
    __asm__ volatile ("movq %%fs:0, %0" : "=r"(seen));
    r |= arch_prctl(ARCH_GET_FS, (ulong)&fs);
    check("arch_prctl sets the TLS base", r == 0 && seen == tls_word && fs == (ulong)&tls_word);

    static int tid_word;
    check("set_tid_address", set_tid_address(&tid_word) == gettid());
    check("the ids", getuid() == 0 && geteuid() == 0 && getgid() == 0 && getegid() == 0 && getppid() == 0);
    pid = fork();
    if (pid == 0)
        exit_group(getppid() == 1 ? 0 : 1);
    wait4(pid, &status, 0);
    check("getppid in a child", status == 0);
    char ws[8];
    check("the console is a terminal", ioctl(1, TIOCGWINSZ, ws) == 0);
    check("sched_yield", sched_yield() == 0);
    check("an unknown call is ENOSYS", sys3(999, 0, 0, 0) == -38);

    /* signal delivery (sigtest.h) */
    check("a handler runs and returns", st_basic());
    check("SA_RESETHAND", st_resethand());
    check("the alternate stack", st_altstack());
    check("a fault's handler", st_fault());
    check("wait4 interrupted by a handler's signal", st_eintr());
    check("SIGCHLD to a handler", st_sigchld());

    puts_("init: item 12 checks: ");
    putnum(passes);
    puts_(" of ");
    putnum(checks);
    puts_(" ok\n");
}

int main(int argc, char **argv, char **envp)
{
    (void)argv; (void)envp;
    int status;
    long pid, r;

    puts_("init: pid ");
    putnum(getpid());
    puts_(", argc ");
    putnum(argc);
    puts_("\n");

    /* fork, then exec in the child. */
    pid = fork();
    if (pid == 0) {
        char *av[] = { "hello", "world", 0 };
        char *ev[] = { "HOME=/", 0 };
        execve("/bin/hello", av, ev);
        puts_("init: exec failed\n");
        exit_group(99);
    }
    r = wait4(pid, &status, 0);
    if (r != pid)
        puts_("init: wait4 returned the wrong pid\n");
    report("forked", pid, status);

    /* a thread in this group */
    thread_done = 0;
    r = clone_thread(thread_main, thread_stack + sizeof thread_stack);
    if (r <= 0)
        puts_("init: clone failed\n");
    while (!thread_done)
        __asm__ volatile ("pause");
    puts_("init: thread done\n");

    /* vfork, then exec in the child; the parent runs again after it. */
    pid = vfork_raw();
    if (pid == 0) {
        char *av[] = { "hello", 0 };
        char *ev[] = { 0 };
        execve("/bin/hello", av, ev);
        exit_group(98);
    }
    r = wait4(-1, &status, 0);
    report("vforked", pid, status);

    /* Kill a running child here. The differential harness runs
     * user/t_sigkill.c as init to check the blocked cases. */
    pid = fork();
    if (pid == 0)
        spin_forever();
    if (pid > 0 && kill(pid, SIGKILL) == 0 && wait4(pid, &status, 0) == pid)
        report("spinning", pid, status);
    else
        puts_("init: could not kill and collect spinning child\n");

    /* a child with a spinning thread that calls exit_group: the whole
     * group ends. */
    pid = fork();
    if (pid == 0) {
        clone_thread(spin_forever, thread_stack + sizeof thread_stack);
        exit_group(5);
    }
    r = wait4(pid, &status, 0);
    report("exit_group", pid, status);

    /* the floating-point state: this process and three children sum
     * the same series at once, on four CPUs with the kernel's own
     * threads preempting them, and compare with the value computed
     * alone. */
    long expect = fpu_sum();
    for (int k = 0; k < 3; k++) {
        pid = fork();
        if (pid == 0)
            exit_group(fpu_sum() == expect ? 0 : 1);
    }
    int fpu_bad = fpu_sum() != expect;
    for (int k = 0; k < 3; k++) {
        wait4(-1, &status, 0);
        if (status != 0)
            fpu_bad = 1;
    }
    puts_(fpu_bad ? "init: fpu state lost across switches\n"
                  : "init: fpu state kept across switches in 4 processes\n");

    for (int k = 1; k < FPU_PROCS; k++) {
        pid = fork();
        if (pid == 0)
            exit_group(fpu_calls_bad(0x1111111111111111ul * (unsigned long)(k + 1)) == 0 ? 0 : 1);
    }
    fpu_bad = fpu_calls_bad(0x1111111111111111ul) != 0;
    for (int k = 1; k < FPU_PROCS; k++) {
        wait4(-1, &status, 0);
        if (status != 0)
            fpu_bad = 1;
    }
    puts_(fpu_bad ? "init: fpu state lost across syscalls\n"
                  : "init: fpu state kept across syscalls in 8 processes\n");

    item12();

    /* a bad exec: a kernel pointer as the path */
    r = execve((const char *)0xffff800000000000ul, (char *const[]){ 0 }, (char *const[]){ 0 });
    puts_("init: exec of a kernel pointer returned ");
    putnum(r);
    puts_("\n");
    r = wait4(-1, &status, 0);
    puts_("init: no more children: wait4 returned ");
    putnum(r);
    puts_("\n");

    puts_("init: done\n");
    return 0;
}
