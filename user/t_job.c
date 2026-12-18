/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The sixth differential test (test/diff/run.sh, syscall/ABI.md):
 * job control. Hosted C against musl 1.2.5, run as init on the
 * reference kernel and on this one; the harness types
 * user/t_job.stdin into both serial ports once "t: ready" has been
 * printed. Sessions and process groups (setsid, setpgid, getpgid,
 * getsid and their errors), the controlling terminal taken by an
 * explicit TIOCSCTTY (/dev/console is not a controlling terminal by
 * being opened, as on Linux; a session leader takes it), stop and
 * continue reported by wait4 (WUNTRACED, WCONTINUED), kill to a
 * process group, the interrupt character typed to the foreground
 * group, a read interrupted by a handled signal with and without
 * SA_RESTART, and SIGCHLD for a stop, a continue and an exit with
 * and without SA_NOCLDSTOP, the sender a handler sees in siginfo,
 * and orphaned process groups: a child of init alone in its group is
 * in an orphaned one (init does not count as a parent), so its
 * background read fails with EIO where another group's would be
 * stopped by SIGTTIN, and a group an exit orphans with a stopped
 * member gets SIGHUP and SIGCONT. Each line computes its facts
 * before printing them (C does not fix the order a call's arguments
 * are evaluated in). One "t: " line per fact both agree
 * on. It ends by sleeping, so neither kernel has an init exit to
 * react to. */
#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/resource.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <termios.h>
#include <time.h>
#include <unistd.h>

static volatile sig_atomic_t got;
static void handler(int sig) { got = sig; }

static void say(const char *s) { write(1, s, strlen(s)); }

/* A child in its own group, stopped and continued by signals, and
 * what wait4 says of it at each step. */
static void stop_and_continue(void)
{
    pid_t c = fork();
    if (c == 0) {
        setpgid(0, 0);
        for (;;)
            pause();
    }
    setpgid(c, c);                                   /* both sides race it, as a shell does */
    int st;
    int a = (int)waitpid(c, &st, WNOHANG | WUNTRACED);
    printf("t: wnohang %d\n", a);
    kill(c, SIGSTOP);
    pid_t w = waitpid(c, &st, WUNTRACED);
    int b1 = w == c, b2 = WIFSTOPPED(st), b3 = WSTOPSIG(st) == SIGSTOP, b4 = WIFEXITED(st);
    printf("t: stopped %d %d %d %d\n", b1, b2, b3, b4);
    a = (int)waitpid(c, &st, WNOHANG | WUNTRACED);   /* the stop is reported once */
    printf("t: again %d\n", a);
    kill(-c, SIGCONT);                               /* to the process group */
    w = waitpid(c, &st, WCONTINUED);
    b1 = w == c, b2 = WIFCONTINUED(st);
    printf("t: continued %d %d\n", b1, b2);
    kill(c, SIGTERM);
    w = waitpid(c, &st, 0);
    b1 = w == c, b2 = WIFSIGNALED(st), b3 = WTERMSIG(st) == SIGTERM;
    printf("t: killed %d %d %d\n", b1, b2, b3);
    errno = 0;
    a = (int)waitpid(c, &st, 0);
    int e = errno == ECHILD;
    printf("t: no child %d %d\n", a, e);
}

/* A child in the foreground group reading the terminal gets the
 * typed interrupt character as SIGINT; the parent, in the background
 * group with SIGTTOU ignored, takes the terminal back. The child
 * reads only once the parent has handed its group the terminal,
 * which it learns by a pipe's end of file: a read from a group that
 * is not yet the foreground one is the orphaned read below (EIO, the
 * child a child of init's), and the child would exit by itself. The
 * reference kernel does not show it on descriptor 0, /dev/console,
 * which it exempts from job control; this kernel does (syscall/
 * ABI.md, "Not yet"), so the order is the test's to fix, not the
 * scheduler's. */
static void interrupt_child(int tty)
{
    int handed[2];
    if (pipe(handed) < 0)
        return;
    pid_t c = fork();
    if (c == 0) {
        setpgid(0, 0);
        close(handed[1]);
        char b[64];
        if (read(handed[0], b, 1) != 0)              /* 0: the parent closed its end, after tcsetpgrp */
            _exit(8);
        read(0, b, sizeof b);                        /* never completes: ^C first */
        _exit(9);
    }
    close(handed[0]);
    setpgid(c, c);
    struct termios tio;                              /* no echo: Linux echoes the typed bytes from a work
                                                        queue, which can land inside the line below */
    tcgetattr(tty, &tio);
    tio.c_lflag &= ~(tcflag_t)ECHO;
    tcsetattr(tty, TCSANOW, &tio);
    tcsetpgrp(tty, c);
    close(handed[1]);                                /* the child may read now */
    say("t: ready\n");                               /* the harness types ^C, then lines */
    int st;
    pid_t w = waitpid(c, &st, 0);
    int b1 = w == c, b2 = WIFSIGNALED(st), b3 = WTERMSIG(st) == SIGINT;
    printf("t: intr %d %d %d\n", b1, b2, b3);
    tcsetpgrp(tty, getpgrp());
    int b4 = tcgetpgrp(tty) == getpgrp();
    printf("t: foreground back %d\n", b4);
}

/* A read of an empty pipe interrupted by a handled signal: EINTR
 * without SA_RESTART (the bytes written after stay for the next
 * read), the bytes with it (the read restarts after the handler). */
static void interrupted_read(void)
{
    int p[2];
    if (pipe(p) < 0)
        return;
    struct sigaction sa = { .sa_handler = handler };
    sigaction(SIGUSR1, &sa, NULL);
    pid_t c = fork();
    if (c == 0) {
        usleep(200000);
        kill(getppid(), SIGUSR1);
        usleep(200000);
        if (write(p[1], "late\n", 5) < 0)
            _exit(1);
        _exit(0);
    }
    char b[64];
    errno = 0;
    long n = read(p[0], b, sizeof b);
    int e = errno == EINTR;
    printf("t: eintr %ld %d %d\n", n, e, got == SIGUSR1);
    waitpid(c, NULL, 0);
    n = read(p[0], b, sizeof b);
    printf("t: after eintr %ld %.*s", n, (int)(n > 0 ? n : 0), b);
    got = 0;
    sa.sa_flags = SA_RESTART;
    sigaction(SIGUSR1, &sa, NULL);
    c = fork();
    if (c == 0) {
        usleep(200000);
        kill(getppid(), SIGUSR1);
        usleep(200000);
        if (write(p[1], "restarted\n", 10) < 0)
            _exit(1);
        _exit(0);
    }
    n = read(p[0], b, sizeof b);
    int g = got == SIGUSR1;
    printf("t: restarted %ld %d %.*s", n, g, (int)(n > 0 ? n : 0), b);
    waitpid(c, NULL, 0);
    close(p[0]);
    close(p[1]);
}

/* SIGCHLD with and without SA_NOCLDSTOP: without, a child's stop
 * sends one; with, neither its stop nor its continue does, and its
 * termination still does. SIGCHLD stays blocked while the child
 * changes and is unblocked only to count (taken_chld): a signal
 * already sent is delivered as rt_sigprocmask returns, on both
 * kernels, so the count does not depend on when a handler happens
 * to run. Each count follows an event that comes after the
 * notification on Linux too: the wait4 report for a stop and an exit
 * (the parent is signalled before it is woken), and for a continue
 * the child's own SIGCONT handler writing to a pipe (Linux notifies
 * the parent of a continue from the child, before its handlers). */
static volatile sig_atomic_t chlds;
static void count_chld(int sig) { (void)sig; chlds++; }
static int cont_pipe[2];
static void cont_note(int sig) { (void)sig; if (write(cont_pipe[1], "c", 1) < 0) _exit(2); }

static int taken_chld(void)
{
    sigset_t chld;
    sigemptyset(&chld);
    sigaddset(&chld, SIGCHLD);
    chlds = 0;
    sigprocmask(SIG_UNBLOCK, &chld, NULL);           /* a pending SIGCHLD runs its handler here */
    sigprocmask(SIG_BLOCK, &chld, NULL);
    return chlds;
}

static pid_t paused_child(void)
{
    pid_t c = fork();
    if (c == 0)
        for (;;)
            pause();
    return c;
}

static unsigned long high(int id)
{
    return 0xdead000000000000UL | (uint32_t)id;
}

/* Report errors by number and successful lookups by identity. */
static void probe(const char *name, long result, long expected)
{
    int error = result < 0 ? errno : 0;
    printf("t: raw %s match %d errno %d\n", name, result == expected, error);
}

static void raw_ids(int tty)
{
    const long neg = 0xffffffffL;
    pid_t c = paused_child();
    if (c < 0)
        return;
    probe("setpgid pid -1", syscall(SYS_setpgid, neg, 0), 0);
    probe("setpgid pgid -1", syscall(SYS_setpgid, c, neg), 0);
    probe("setpgid", syscall(SYS_setpgid, high(c), high(c)), 0);
    probe("getpgid", syscall(SYS_getpgid, high(c)), c);
    probe("getpgid -1", syscall(SYS_getpgid, neg), 0);
    pid_t sid = getsid(0);
    probe("getsid", syscall(SYS_getsid, high(c)), sid);
    probe("getsid -1", syscall(SYS_getsid, neg), 0);
    int32_t group = -1;
    probe("TIOCSPGRP", syscall(SYS_ioctl, high(tty), TIOCSPGRP, &group), 0);

    /* Keep a live target for broadcast and group probes. */
    probe("kill child", syscall(SYS_kill, high(c), high(0)), 0);
    probe("kill -1", syscall(SYS_kill, neg, 0), 0);
    probe("kill high -1", syscall(SYS_kill, high(-1), high(0)), 0);
    probe("kill group", syscall(SYS_kill, (uint32_t)-c, 0), 0);
    probe("wait4 high group", syscall(SYS_wait4, high(-c), NULL, high(WNOHANG), NULL), 0);
    probe("kill INT32_MIN", syscall(SYS_kill, 0x80000000L, 0), 0);
    probe("kill sig -1", syscall(SYS_kill, c, neg), 0);
    probe("tkill", syscall(SYS_tkill, high(c), high(0)), 0);
    probe("tkill sig -1", syscall(SYS_tkill, c, neg), 0);
    probe("tkill -1", syscall(SYS_tkill, neg, 0), 0);
    probe("tgkill", syscall(SYS_tgkill, high(c), high(c), high(0)), 0);
    probe("tgkill sig -1", syscall(SYS_tgkill, c, c, neg), 0);
    probe("tgkill -1", syscall(SYS_tgkill, neg, c, 0), 0);
    probe("tgkill tid -1", syscall(SYS_tgkill, c, neg, 0), 0);
    long r = syscall(SYS_kill, high(-c), high(SIGKILL));
    probe("kill high group", r, 0);
    if (r < 0)
        kill(c, SIGKILL);
    int st = 0;
    r = syscall(SYS_wait4, (uint32_t)-c, &st, 0, NULL);
    probe("wait4 group", r, c);
    printf("t: raw group signal %d\n", WIFSIGNALED(st) && WTERMSIG(st) == SIGKILL);
    if (r < 0)
        waitpid(c, NULL, 0);

    unsigned long mask = 0;
    probe("sigaction", syscall(SYS_rt_sigaction, high(SIGUSR1), NULL, NULL, 8), 0);
    probe("sigaction -1", syscall(SYS_rt_sigaction, neg, NULL, NULL, 8), 0);
    probe("sigmask", syscall(SYS_rt_sigprocmask, high(SIG_BLOCK), &mask, NULL, 8), 0);
    probe("sigmask -1", syscall(SYS_rt_sigprocmask, neg, &mask, NULL, 8), 0);
    struct rlimit lim;
    probe("prlimit64", syscall(SYS_prlimit64, high(getpid()), high(RLIMIT_NOFILE), NULL, &lim), 0);
    probe("prlimit64 self", syscall(SYS_prlimit64, high(0), RLIMIT_NOFILE, NULL, &lim), 0);
    probe("prlimit64 resource -1", syscall(SYS_prlimit64, 0, neg, NULL, &lim), 0);
    probe("prlimit64 -1", syscall(SYS_prlimit64, neg, RLIMIT_NOFILE, NULL, &lim), 0);
    probe("affinity", syscall(SYS_sched_getaffinity, high(gettid()), 8, &mask), 8);
    probe("affinity -1", syscall(SYS_sched_getaffinity, neg, 8, &mask), 8);
    struct timespec ts, zero = { 0 };
    probe("clock_gettime", syscall(SYS_clock_gettime, high(CLOCK_MONOTONIC), &ts), 0);
    probe("clock_gettime -1", syscall(SYS_clock_gettime, neg, &ts), 0);
    probe("clock_nanosleep", syscall(SYS_clock_nanosleep, high(CLOCK_MONOTONIC), 0, &zero, NULL), 0);
    probe("clock_nanosleep -1", syscall(SYS_clock_nanosleep, neg, 0, &zero, NULL), 0);
}

static void nocldstop(void)
{
    sigset_t chld, old;
    sigemptyset(&chld);
    sigaddset(&chld, SIGCHLD);
    sigprocmask(SIG_BLOCK, &chld, &old);
    if (pipe(cont_pipe) < 0)
        return;
    struct sigaction sa = { .sa_handler = count_chld, .sa_flags = SA_RESTART };
    struct sigaction sc = { .sa_handler = cont_note, .sa_flags = SA_RESTART };
    sigaction(SIGCHLD, &sa, NULL);
    sigaction(SIGCONT, &sc, NULL);                   /* the children's, inherited by fork */
    int st;
    pid_t c = paused_child();
    kill(c, SIGSTOP);
    waitpid(c, &st, WUNTRACED);
    int n = taken_chld();
    printf("t: cldstop sent %d\n", n);
    kill(c, SIGKILL);
    waitpid(c, &st, 0);
    taken_chld();                                    /* the kill's */
    sa.sa_flags = SA_RESTART | SA_NOCLDSTOP;
    sigaction(SIGCHLD, &sa, NULL);
    c = paused_child();
    kill(c, SIGSTOP);
    pid_t w = waitpid(c, &st, WUNTRACED);
    int b1 = w == c && WIFSTOPPED(st);
    n = taken_chld();
    printf("t: nocldstop stop %d %d\n", b1, n);
    kill(c, SIGCONT);
    w = waitpid(c, &st, WCONTINUED);
    char x;
    long r = read(cont_pipe[0], &x, 1);              /* the child has run since its continue */
    b1 = w == c && WIFCONTINUED(st) && r == 1;
    n = taken_chld();
    printf("t: nocldstop continue %d %d\n", b1, n);
    kill(c, SIGTERM);
    w = waitpid(c, &st, 0);
    b1 = w == c && WIFSIGNALED(st);
    n = taken_chld();
    printf("t: nocldstop exit %d %d\n", b1, n);
    signal(SIGCHLD, SIG_DFL);
    signal(SIGCONT, SIG_DFL);
    sigprocmask(SIG_SETMASK, &old, NULL);
    close(cont_pipe[0]);
    close(cont_pipe[1]);
}

/* The sender a handler with SA_SIGINFO sees: si_code SI_USER for
 * kill, SI_TKILL for tkill and tgkill, si_pid the sender's process
 * (printed as whose it is, so the kernels agree), si_uid 0. And
 * SIGPIPE, which the writer sends itself. */
static volatile sig_atomic_t si_code_, si_pid_, si_uid_;
static void info_handler(int sig, siginfo_t *si, void *uc)
{
    (void)sig, (void)uc;
    si_code_ = si->si_code;
    si_pid_ = si->si_pid;
    si_uid_ = (sig_atomic_t)si->si_uid;
}

static const char *whose(pid_t pid, pid_t child)
{
    return pid == getpid() ? "self" : pid == getppid() ? "parent" : pid == child ? "child" : "other";
}

static void say_info(const char *what, pid_t child)
{
    int code = si_code_, uid = si_uid_;
    const char *w = whose(si_pid_, child);
    printf("t: siginfo %s %d %s %d\n", what, code, w, uid);
    si_code_ = 99, si_pid_ = -1, si_uid_ = -1;
}

static void siginfo_sender(void)
{
    struct sigaction sa = { .sa_sigaction = info_handler, .sa_flags = SA_SIGINFO | SA_RESTART };
    sigaction(SIGUSR2, &sa, NULL);
    sigaction(SIGPIPE, &sa, NULL);
    kill(getpid(), SIGUSR2);
    say_info("kill", 0);
    syscall(SYS_tkill, gettid(), SIGUSR2);
    say_info("tkill", 0);
    syscall(SYS_tgkill, getpid(), gettid(), SIGUSR2);
    say_info("tgkill", 0);
    sigset_t usr2, old;                              /* blocked across the fork, taken by sigsuspend */
    sigemptyset(&usr2);
    sigaddset(&usr2, SIGUSR2);
    sigprocmask(SIG_BLOCK, &usr2, &old);
    pid_t c = fork();
    if (c == 0) {
        kill(getppid(), SIGUSR2);                    /* to the parent, then waits for one back */
        while (si_code_ == 99)
            sigsuspend(&old);
        say_info("from parent", 0);
        fflush(stdout);
        _exit(0);
    }
    while (si_code_ == 99)
        sigsuspend(&old);
    say_info("from child", c);
    kill(c, SIGUSR2);
    waitpid(c, NULL, 0);
    sigprocmask(SIG_SETMASK, &old, NULL);
    int p[2];
    if (pipe(p) == 0) {
        close(p[0]);
        errno = 0;
        long n = write(p[1], "x", 1);
        int e = errno == EPIPE;
        printf("t: sigpipe %ld %d\n", n, e);
        say_info("sigpipe", 0);
        close(p[1]);
    }
    signal(SIGUSR2, SIG_DFL);
    signal(SIGPIPE, SIG_DFL);
}

/* Orphaned process groups (POSIX; Linux's kernel/exit.c): a group
 * none of whose members has a parent in another group of the same
 * session, init not counting as a parent. A child of init in a group
 * of its own is in one. A stop signal other than SIGSTOP sent to it
 * by default does nothing, and its background read of the terminal
 * fails with EIO, and its tcsetpgrp with ENOTTY, rather than
 * stopping it.
 * And a group that a process's exit leaves orphaned with a stopped
 * member gets SIGHUP, then SIGCONT. */
static char seen[8];
static volatile sig_atomic_t nseen;
static void note_sig(int sig) { if (nseen < 7) seen[nseen++] = sig == SIGHUP ? 'h' : 'c'; }

static void orphaned_groups(int tty)
{
    pid_t c = fork();
    if (c == 0) {                                    /* its own group, its parent init: orphaned */
        setpgid(0, 0);
        signal(SIGTTOU, SIG_DFL);
        kill(getpid(), SIGTSTP);
        kill(getpid(), SIGTTIN);
        kill(getpid(), SIGTTOU);
        char b[8];
        errno = 0;
        long n = read(tty, b, sizeof b);
        int e = errno == EIO;
        printf("t: orphan read %ld %d\n", n, e);
        errno = 0;
        int r = tcsetpgrp(tty, getpgrp());
        e = errno == ENOTTY;                         /* Linux's TIOCSPGRP turns EIO into ENOTTY */
        printf("t: orphan tcsetpgrp %d %d\n", r, e);
        fflush(stdout);
        _exit(0);
    }
    setpgid(c, c);
    int st;
    pid_t w = waitpid(c, &st, WUNTRACED);
    int b1 = w == c, b2 = WIFEXITED(st) && WEXITSTATUS(st) == 0;
    printf("t: orphan not stopped %d %d\n", b1, b2);
    if (WIFSTOPPED(st)) {
        kill(c, SIGKILL);
        waitpid(c, &st, 0);
    }

    c = fork();
    if (c == 0) {                                    /* the middle process: its child's group's link */
        setpgid(0, 0);
        pid_t d = fork();
        if (d == 0) {
            setpgid(0, 0);
            struct sigaction sa = { .sa_handler = note_sig };
            sigaction(SIGHUP, &sa, NULL);
            sigaction(SIGCONT, &sa, NULL);
            kill(getpid(), SIGSTOP);                 /* a stopped member, not yet orphaned */
            while (nseen < 2)
                pause();
            printf("t: orphaned stopped group got %.*s\n", (int)nseen, seen);
            fflush(stdout);
            _exit(0);
        }
        setpgid(d, d);
        waitpid(d, &st, WUNTRACED);
        _exit(WIFSTOPPED(st) ? 0 : 1);               /* the exit orphans d's group */
    }
    setpgid(c, c);
    w = waitpid(c, &st, 0);
    b1 = w == c, b2 = WIFEXITED(st) && WEXITSTATUS(st) == 0;
    w = waitpid(-1, &st, 0);                         /* the grandchild, now init's */
    int b3 = w > 0 && WIFEXITED(st) && WEXITSTATUS(st) == 0;
    printf("t: orphaned group reaped %d %d %d\n", b1, b2, b3);
}

/* A sleep across a stop and a continue with no handler run sleeps on
 * for what remained, not for the whole time again: a two-second
 * sleep stopped at half a second and continued a second later ends
 * between two and three seconds after it began, where a restart from
 * zero would take three and a half. nanosleep, clock_nanosleep and
 * poll's timeout alike. And a handler run ends nanosleep with EINTR
 * at once. Coarse buckets, never exact times. */
static double now_s(void)
{
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + (double)ts.tv_nsec / 1e9;
}

static const char *bucket(double s)
{
    return s < 1 ? "under 1" : s < 2 ? "1 to 2" : s < 3 ? "2 to 3" : "3 or more";
}

static void sleep_child(int how)
{
    struct timespec two = { 2, 0 };
    struct pollfd none;
    double t0 = now_s();
    long r = how == 0 ? nanosleep(&two, NULL)
           : how == 1 ? clock_nanosleep(CLOCK_MONOTONIC, 0, &two, NULL)
           : poll(&none, 0, 2000);
    int e = errno;
    double d = now_s() - t0;
    const char *name = how == 0 ? "nanosleep" : how == 1 ? "clock_nanosleep" : "poll";
    printf("t: %s across a stop %ld %d %s\n", name, r, r < 0 ? e : 0, bucket(d));
    fflush(stdout);
    _exit(0);
}

static void sleep_across_stop(void)
{
    for (int how = 0; how < 3; how++) {
        pid_t c = fork();
        if (c == 0)
            sleep_child(how);
        usleep(500000);
        kill(c, SIGSTOP);
        usleep(1000000);
        kill(c, SIGCONT);
        waitpid(c, NULL, 0);
    }
    struct sigaction sa = { .sa_handler = handler };
    sigaction(SIGUSR1, &sa, NULL);
    pid_t c = fork();
    if (c == 0) {
        struct timespec two = { 2, 0 };
        errno = 0;
        double t0 = now_s();
        int r = nanosleep(&two, NULL);               /* rem is not written yet: syscall/ABI.md */
        int e = errno == EINTR;
        printf("t: nanosleep handled %d %d %s\n", r, e, bucket(now_s() - t0));
        fflush(stdout);
        _exit(0);
    }
    usleep(500000);
    kill(c, SIGUSR1);
    waitpid(c, NULL, 0);
}

int main(void)
{
    int pg = getpgrp(), sd = getsid(0), pd = getpid();
    printf("t: init groups %d %d %d\n", pg, sd, pd);
    errno = 0;
    int t = open("/dev/tty", O_RDWR);
    int e = errno == ENXIO;
    printf("t: no controlling tty %d %d\n", t, e);
    int r = setsid();
    pg = getpgrp();
    sd = getsid(0);
    printf("t: setsid %d %d %d\n", r, pg, sd);
    errno = 0;
    r = setsid();
    e = errno == EPERM;
    printf("t: setsid again %d %d\n", r, e);
    int tty = open("/dev/console", O_RDWR);
    printf("t: console %d\n", tty >= 0);
    errno = 0;
    r = open("/dev/tty", O_RDWR);                    /* open alone does not make it controlling */
    e = errno == ENXIO;
    printf("t: tty before ctty %d %d\n", r, e);
    r = ioctl(tty, TIOCSCTTY, 0);                    /* the session leader takes it */
    printf("t: sctty %d\n", r);
    t = open("/dev/tty", O_RDWR);
    printf("t: controlling tty %d\n", t >= 0);
    int fg = tcgetpgrp(t) == getpgrp(), ts = tcgetsid(t) == getsid(0);
    printf("t: tcgetpgrp %d %d\n", fg, ts);
    errno = 0;
    r = tcsetpgrp(t, 12345);
    e = errno == ESRCH;
    printf("t: tcsetpgrp bad %d %d\n", r, e);
    errno = 0;
    r = setpgid(12345, 0);
    e = errno == ESRCH;
    printf("t: setpgid bad %d %d\n", r, e);
    errno = 0;
    r = setpgid(0, 0);
    e = errno == EPERM;
    printf("t: setpgid leader %d %d\n", r, e);
    errno = 0;
    r = setpgid(0, -1);
    e = errno == EINVAL;
    printf("t: setpgid negative %d %d\n", r, e);
    errno = 0;
    r = (int)getpgid(12345);
    e = errno == ESRCH;
    printf("t: getpgid bad %d %d\n", r, e);
    errno = 0;
    r = kill(-12345, 0);
    e = errno == ESRCH;
    printf("t: kill no group %d %d\n", r, e);
    printf("t: kill own group %d\n", kill(0, 0));

    pid_t c = fork();                                /* a child: its groups follow, then its own */
    if (c == 0) {
        pid_t pp = getppid();
        int a1 = getpgrp() == pp, a2 = getsid(0) == pp;
        printf("t: child inherits %d %d\n", a1, a2);
        int rr = setpgid(0, 0);
        a1 = getpgrp() == getpid();
        printf("t: child own group %d %d\n", rr, a1);
        errno = 0;
        rr = setpgid(0, 12345);
        int ee = errno == EPERM;
        printf("t: child join missing %d %d\n", rr, ee);
        rr = setpgid(0, pp);
        a1 = getpgrp() == pp;
        printf("t: child rejoin %d %d\n", rr, a1);
        fflush(stdout);
        _exit(0);
    }
    int st;
    waitpid(c, &st, 0);
    printf("t: child done %d\n", WIFEXITED(st) && WEXITSTATUS(st) == 0);

    signal(SIGTTOU, SIG_IGN);                        /* tcsetpgrp from the background, as a shell does */
    raw_ids(t);
    stop_and_continue();
    interrupt_child(t);
    interrupted_read();
    nocldstop();
    siginfo_sender();
    orphaned_groups(t);
    sleep_across_stop();
    printf("t: done\n");
    fflush(stdout);
    pause();
}
