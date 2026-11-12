/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The eighth differential test (test/diff/run.sh, syscall/ABI.md): a
 * fault at each kind of user-copy site. Hosted C against musl 1.2.5,
 * run as init on the reference kernel and on this one; it needs no
 * typed input. Each call is made raw (syscall(2)) with a pointer the
 * kernel cannot use: BAD, a user address nothing is mapped at; KERN,
 * an address in the kernel half; or a range that begins in a mapped
 * page and runs into a page with no access (`edge` is that page's
 * first byte). The kinds are syscall/ucopy.lean's bodies: a structure
 * in and out through the scratch area, a word in (an iovec) and out
 * (a status), a string (a path, an argument), a chunk in and out
 * through the file layer, getrandom's chunk, poll's array, and the
 * words and sets of select, pselect6 and ppoll (pselect6's signal
 * set is a pointer read from user memory and then followed); then
 * the futex word and the signal frame, which are outside those
 * bodies.
 * A string that ends exactly at the edge is copied whole, because no
 * byte past its NUL is asked for. One "t: " line per fact both agree
 * on; a line is the call's result, or minus its errno. It ends by
 * sleeping, so neither kernel has an init exit to react to. */
#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#include <signal.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/select.h>
#include <sys/syscall.h>
#include <sys/uio.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

#define BAD  ((long)0x7000dead0000)                 /* nothing is mapped here */
#define KERN ((long)0xffff800000001000)             /* the kernel half */

static long sc(long r)
{
    return r < 0 ? -(long)errno : r;
}

static void line(const char *what, long v)
{
    printf("t: %s %ld\n", what, v);
}

/* execve in a child: the errno it failed with, as the child's exit
 * status; 100 if it returned without one. */
static long try_exec(long path, long argv, long envp)
{
    pid_t c = fork();
    if (c == 0) {
        syscall(SYS_execve, path, argv, envp);
        _exit(errno ? errno : 100);
    }
    int st = 0;
    waitpid(c, &st, 0);
    return WIFEXITED(st) ? WEXITSTATUS(st) : -WTERMSIG(st);
}

static void on_usr1(int sig)
{
    (void)sig;
}

int main(void)
{
    char *two = mmap(0, 8192, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (two == MAP_FAILED || mprotect(two + 4096, 4096, PROT_NONE) != 0) {
        printf("t: no pages\n");
        return 1;
    }
    char *edge = two + 4096;
    memset(two, 'a', 4096);
    long r;

    /* a structure in, through the scratch area */
    r = sc(syscall(SYS_rt_sigprocmask, SIG_BLOCK, BAD, 0, 8));
    line("sigprocmask set unmapped", r);
    r = sc(syscall(SYS_rt_sigprocmask, SIG_BLOCK, KERN, 0, 8));
    line("sigprocmask set kernel", r);
    r = sc(syscall(SYS_rt_sigprocmask, SIG_BLOCK, (long)(edge - 4), 0, 8));
    line("sigprocmask set across the edge", r);
    r = sc(syscall(SYS_nanosleep, BAD, 0));
    line("nanosleep unmapped", r);
    r = sc(syscall(SYS_rt_sigaction, SIGUSR1, BAD, 0, 8));
    line("sigaction act unmapped", r);

    /* a structure out */
    r = sc(syscall(SYS_clock_gettime, CLOCK_MONOTONIC, BAD));
    line("clock_gettime unmapped", r);
    r = sc(syscall(SYS_clock_gettime, CLOCK_MONOTONIC, KERN));
    line("clock_gettime kernel", r);
    r = sc(syscall(SYS_clock_gettime, CLOCK_MONOTONIC, (long)(edge - 8)));
    line("clock_gettime across the edge", r);
    r = sc(syscall(SYS_uname, BAD));
    line("uname unmapped", r);
    r = sc(syscall(SYS_rt_sigprocmask, SIG_BLOCK, 0, BAD, 8));
    line("sigprocmask old unmapped", r);
    r = sc(syscall(SYS_fstat, 1, BAD));
    line("fstat unmapped", r);
    r = sc(syscall(SYS_getcwd, BAD, 64));
    line("getcwd unmapped", r);
    r = sc(syscall(SYS_pipe, BAD));
    line("pipe unmapped", r);

    int p[2];
    if (pipe(p) < 0)
        return 1;

    /* a word in: an iovec */
    r = sc(syscall(SYS_writev, p[1], BAD, 1));
    line("writev vector unmapped", r);
    r = sc(syscall(SYS_writev, p[1], KERN, 1));
    line("writev vector kernel", r);
    r = sc(syscall(SYS_writev, p[1], (long)two, 5000));
    line("writev count over the bound", r);
    r = sc(syscall(SYS_writev, p[1], (long)(edge - 8), 1));
    line("writev vector across the edge", r);
    r = sc(syscall(SYS_readv, p[0], BAD, 1));
    line("readv vector unmapped", r);
    struct iovec iv = { (void *)BAD, 16 };
    r = sc(syscall(SYS_writev, p[1], (long)&iv, 1));
    line("writev base unmapped", r);

    /* a word out: a child's status */
    pid_t c = fork();
    if (c == 0)
        _exit(3);
    r = sc(syscall(SYS_wait4, c, BAD, 0, 0));
    line("wait4 status unmapped", r);

    /* a string: a path, an argument */
    r = sc(syscall(SYS_open, BAD, O_RDONLY));
    line("open path unmapped", r);
    r = sc(syscall(SYS_open, KERN, O_RDONLY));
    line("open path kernel", r);
    r = sc(syscall(SYS_open, (long)(edge - 3), O_RDONLY));
    line("open path with no NUL before the edge", r);
    edge[-1] = 0;
    r = sc(syscall(SYS_open, (long)(edge - 4), O_RDONLY));
    line("open path ending at the edge", r);
    edge[-1] = 'a';
    r = sc(syscall(SYS_stat, BAD, (long)two));
    line("stat path unmapped", r);
    r = sc(syscall(SYS_stat, (long)"/", BAD));
    line("stat buffer unmapped", r);
    r = sc(syscall(SYS_chdir, BAD));
    line("chdir unmapped", r);
    r = sc(syscall(SYS_access, BAD, 0));
    line("access unmapped", r);
    /* each in a child, which reports execve's errno as its status:
     * were the image entered it would exit with its own */
    r = try_exec(BAD, 0, 0);
    line("execve path unmapped", r);
    r = try_exec((long)"/bin/hello", BAD, 0);
    line("execve argv unmapped", r);
    char *kv[] = { (char *)KERN, 0 };
    r = try_exec((long)"/bin/hello", (long)kv, 0);
    line("execve argument kernel", r);
    /* an argument with no NUL before the edge. The page is filled
     * again first: a copy out that faults may leave the prefix it
     * wrote (clock_gettime across the edge leaves tv_sec in the last
     * eight bytes on both kernels, NULs among them), and the string
     * would then end before the edge. The environment is empty, not
     * NULL: a NULL vector is empty on the reference kernel and EFAULT
     * here (PLAN.md, S1b's row), which would answer for the argument */
    memset(two, 'a', 4096);
    char *av[] = { edge - 3, 0 };
    char *none[] = { 0 };
    r = try_exec((long)"/bin/hello", (long)av, (long)none);
    line("execve argument across the edge", r);
    char *ev[] = { (char *)BAD, 0 };
    char *ok[] = { "hello", 0 };
    r = try_exec((long)"/bin/hello", (long)ok, (long)ev);
    line("execve environment unmapped", r);

    /* a chunk in and a chunk out, through the file layer */
    r = sc(syscall(SYS_write, p[1], BAD, 16));
    line("write unmapped", r);
    r = sc(syscall(SYS_write, p[1], KERN, 16));
    line("write kernel", r);
    int f = open("/bin/busybox", O_RDONLY);
    r = sc(syscall(SYS_read, f, BAD, 16));
    line("read unmapped", r);
    r = sc(syscall(SYS_read, f, KERN, 16));
    line("read kernel", r);
    r = sc(syscall(SYS_read, f, (long)(edge - 512), 1024));
    line("read across the edge", r);
    int d = open("/bin", O_RDONLY | O_DIRECTORY);
    r = sc(syscall(SYS_getdents64, d, BAD, 512));
    line("getdents64 unmapped", r);

    /* getrandom's chunk */
    r = sc(syscall(SYS_getrandom, BAD, 16, 0));
    line("getrandom unmapped", r);
    r = sc(syscall(SYS_getrandom, KERN, 16, 0));
    line("getrandom kernel", r);

    /* poll's array */
    r = sc(syscall(SYS_poll, BAD, 1, 0));
    line("poll unmapped", r);
    r = sc(syscall(SYS_poll, (long)(edge - 8), 2, 0));
    line("poll across the edge", r);

    /* select's sets and timeout, pselect6's pair and the set it
     * names, ppoll's timeout, set and array: a word or a set each */
    struct timeval tv0 = { 0, 0 };
    struct timespec ts0 = { 0, 0 };
    r = sc(syscall(SYS_select, 8, BAD, 0, 0, (long)&tv0));
    line("select set unmapped", r);
    r = sc(syscall(SYS_select, 8, KERN, 0, 0, (long)&tv0));
    line("select set kernel", r);
    r = sc(syscall(SYS_select, 0, 0, 0, 0, BAD));
    line("select timeout unmapped", r);
    r = sc(syscall(SYS_select, 0, 0, 0, 0, (long)(edge - 8)));
    line("select timeout across the edge", r);
    r = sc(syscall(SYS_pselect6, 0, 0, 0, 0, (long)&ts0, BAD));
    line("pselect6 pair unmapped", r);
    long pk[2] = { BAD, 8 };
    r = sc(syscall(SYS_pselect6, 0, 0, 0, 0, (long)&ts0, (long)pk));
    line("pselect6 set unmapped", r);
    pk[0] = KERN;
    r = sc(syscall(SYS_pselect6, 0, 0, 0, 0, (long)&ts0, (long)pk));
    line("pselect6 set kernel", r);
    pk[0] = (long)(edge - 4);
    r = sc(syscall(SYS_pselect6, 0, 0, 0, 0, (long)&ts0, (long)pk));
    line("pselect6 set across the edge", r);
    struct pollfd pf = { .fd = p[0], .events = POLLIN };
    r = sc(syscall(SYS_ppoll, (long)&pf, 1, BAD, 0, 8));
    line("ppoll timeout unmapped", r);
    r = sc(syscall(SYS_ppoll, (long)&pf, 1, (long)&ts0, BAD, 8));
    line("ppoll set unmapped", r);
    r = sc(syscall(SYS_ppoll, BAD, 1, (long)&ts0, 0, 8));
    line("ppoll array unmapped", r);

    /* the futex word and its timeout */
    r = sc(syscall(SYS_futex, BAD, 0 /* FUTEX_WAIT */, 0, 0));
    line("futex word unmapped", r);
    r = sc(syscall(SYS_futex, KERN, 0, 0, 0));
    line("futex word kernel", r);
    int word = 0;
    r = sc(syscall(SYS_futex, (long)&word, 0, 0, BAD));
    line("futex timeout unmapped", r);

    /* the signal frame: a handler on an alternate stack with no
     * access cannot be entered, and the group dies of SIGSEGV */
    c = fork();
    if (c == 0) {
        stack_t ss = { .ss_sp = edge, .ss_size = 4096, .ss_flags = 0 };
        struct sigaction sa;
        memset(&sa, 0, sizeof sa);
        sa.sa_handler = on_usr1;
        sa.sa_flags = SA_ONSTACK;
        if (sigaltstack(&ss, 0) != 0 || sigaction(SIGUSR1, &sa, 0) != 0)
            _exit(1);
        raise(SIGUSR1);
        _exit(2);
    }
    int st = 0;
    waitpid(c, &st, 0);
    int sig = WIFSIGNALED(st) ? WTERMSIG(st) : 0;
    int code = WIFEXITED(st) ? WEXITSTATUS(st) : -1;
    printf("t: frame on a stack with no access %d %d\n", sig, code);

    printf("t: done\n");
    fflush(stdout);
    for (;;)
        sleep(1);
}
