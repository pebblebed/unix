/* Copyright 2026 Pebblebed Management Company, LLC. */
/* A differential test (test/diff/run.sh, syscall/ABI.md) of wait4
 * with a rusage, and of getrusage (PLAN.md, w1, on n1f's finding:
 * Go's os/exec waits with a rusage). Hosted C against musl 1.2.5,
 * run as init on the reference kernel and on this one; it needs no
 * typed input. Every wait is the raw call (wait4, 61), so no
 * fallback of the library's hides a refusal. What is compared: each
 * call's answer, the status word, whether the structure was written
 * (it is filled with all-ones bytes first) and, where it was, that
 * its fields are sane on each kernel (no time negative, a second's
 * microseconds below a million, no time past a minute, no count
 * negative), and that it is as each kernel documents: all zero on
 * this one (uname), which counts nothing (syscall/ABI.md), sane on
 * the reference kernel. No time's value is compared. One "t: " line
 * per fact; each line computes its facts before printing them. It
 * ends by sleeping, so neither kernel has an init exit to react to. */
#include <errno.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/resource.h>
#include <sys/syscall.h>
#include <sys/utsname.h>
#include <sys/wait.h>
#include <unistd.h>

static int here;
static int err;     /* errno as the last call left it */

static const char *en(int e)
{
    static char other[4][24];
    static int k;
    switch (e) {
    case 0: return "0";
    case EINVAL: return "EINVAL";
    case EFAULT: return "EFAULT";
    case ESRCH: return "ESRCH";
    case ECHILD: return "ECHILD";
    case ENOSYS: return "ENOSYS";
    case EINTR: return "EINTR";
    }
    k = (k + 1) % 4;
    snprintf(other[k], sizeof other[k], "errno %d", e);
    return other[k];
}

static long wait4_(long pid, int *st, long options, void *ru)
{
    long r = syscall(SYS_wait4, pid, st, options, ru);
    err = errno;
    return r;
}

static long getrusage_(long who, void *ru)
{
    long r = syscall(SYS_getrusage, who, ru);
    err = errno;
    return r;
}

/* A wait's answer as text: "the child" for the pid waited for, the
 * count otherwise, or the error's name. */
static const char *ans(long r, long pid)
{
    static char buf[4][24];
    static int k;
    if (r < 0)
        return en(err);
    if (r == pid && pid > 0)
        return "the child";
    k = (k + 1) % 4;
    snprintf(buf[k], sizeof buf[k], "%ld", r);
    return buf[k];
}

static void poison(struct rusage *ru)
{
    memset(ru, 0xff, sizeof *ru);
}

/* The rusage's words, its two times first: the kernel's structure,
 * 144 bytes, 18 words (musl's has reserved words after them, which
 * no kernel writes). */
static const long *words(const struct rusage *ru)
{
    return (const long *)ru;
}
#define NWORDS 18

static int untouched(const struct rusage *ru)
{
    for (int i = 0; i < NWORDS; i++)
        if (words(ru)[i] != -1L)
            return 0;
    return 1;
}

static int zeroed(const struct rusage *ru)
{
    for (int i = 0; i < NWORDS; i++)
        if (words(ru)[i] != 0)
            return 0;
    return 1;
}

static int time_sane(struct timeval t)
{
    return t.tv_sec >= 0 && t.tv_sec < 60 && t.tv_usec >= 0 && t.tv_usec < 1000000;
}

/* Every word written, the times sane, no count negative. */
static int sane(const struct rusage *ru)
{
    if (!time_sane(ru->ru_utime) || !time_sane(ru->ru_stime))
        return 0;
    for (int i = 4; i < NWORDS; i++)
        if (words(ru)[i] < 0)
            return 0;
    return 1;
}

/* As each kernel documents: all zero here, sane on Linux. */
static int documented(const struct rusage *ru)
{
    return here ? zeroed(ru) : sane(ru);
}

/* The structure after a call: "untouched", "zeroed" or "written". */
static const char *shape(const struct rusage *ru)
{
    if (untouched(ru))
        return "untouched";
    if (zeroed(ru))
        return "zeroed";
    return "written";
}

/* After a successful wait: written (or zeroed, which is written),
 * sane, as documented. */
static void report(const char *what, long r, long pid, int st, const struct rusage *ru)
{
    int w = !untouched(ru), s = sane(ru), d = documented(ru);
    printf("t: %s: %s status 0x%x rusage written %d sane %d as documented %d\n",
           what, ans(r, pid), (unsigned)st, w, s, d);
}

static pid_t child_exit(int code)
{
    pid_t c = fork();
    if (c == 0)
        _exit(code);
    return c;
}

static pid_t child_pause(void)
{
    pid_t c = fork();
    if (c == 0)
        for (;;)
            pause();
    return c;
}

static pid_t child_stop(void)
{
    pid_t c = fork();
    if (c == 0) {
        raise(SIGSTOP);
        _exit(0);
    }
    return c;
}

/* Whether pid is gone (reaped): a WNOHANG wait for it is ECHILD. */
static int reaped(pid_t pid)
{
    int e = err;
    long r = wait4_(pid, NULL, WNOHANG, NULL);
    int gone = r < 0 && err == ECHILD;
    err = e;
    return gone;
}

int main(void)
{
    struct utsname u;
    uname(&u);
    here = strcmp(u.sysname, "Punix") == 0;     /* running on this kernel */
    struct rusage ru;
    int st;
    long r;

    /* No child yet. */
    poison(&ru);
    st = 0x5a5a;
    r = wait4_(-1, &st, 0, &ru);
    printf("t: wait4 rusage, no child: %s status 0x%x rusage %s\n", ans(r, 0), (unsigned)st, shape(&ru));

    /* A child that exited. */
    pid_t c = child_exit(7);
    poison(&ru);
    st = 0;
    r = wait4_(c, &st, 0, &ru);
    report("wait4 rusage, exited 7", r, c, st, &ru);

    /* Any child, the same. */
    c = child_exit(0);
    poison(&ru);
    st = 0x5a5a;
    r = wait4_(-1, &st, 0, &ru);
    report("wait4 rusage, any child, exited 0", r, c, st, &ru);

    /* The x86-64 register may contain only a zero-extended int,
     * or arbitrary bits above it. Exercise both wait4 copy paths. */
    c = child_exit(0);
    st = 0x5a5a;
    r = wait4_(0xffffffffL, &st, 0, NULL);
    printf("t: wait4 low -1: %s status 0x%x\n", ans(r, c), (unsigned)st);
    c = child_exit(9);
    poison(&ru);
    st = 0;
    r = wait4_(0xdead000000000000UL | (uint32_t)c, &st, 0xdead000000000000UL, &ru);
    report("wait4 high bits", r, c, st, &ru);
    r = wait4_(0x80000000L, NULL, WNOHANG, NULL);
    printf("t: wait4 INT32_MIN: %s\n", ans(r, 0));
    r = wait4_(0x80000000L, NULL, 0xffffffffL, NULL);
    printf("t: wait4 INT32_MIN bad options: %s\n", ans(r, 0));

    /* No status pointer, a rusage. */
    c = child_exit(1);
    poison(&ru);
    r = wait4_(c, NULL, 0, &ru);
    report("wait4 rusage, no status pointer", r, c, 0, &ru);

    /* Killed by a signal. */
    c = child_pause();
    kill(c, SIGKILL);
    poison(&ru);
    st = 0;
    r = wait4_(c, &st, 0, &ru);
    report("wait4 rusage, killed by SIGKILL", r, c, st, &ru);

    c = child_pause();
    kill(c, SIGTERM);
    poison(&ru);
    st = 0;
    r = wait4_(c, &st, 0, &ru);
    report("wait4 rusage, killed by SIGTERM", r, c, st, &ru);

    /* WNOHANG with no child ready: the answer, the status word and
     * the structure as the call leaves them. */
    c = child_pause();
    poison(&ru);
    st = 0x5a5a;
    r = wait4_(c, &st, WNOHANG, &ru);
    printf("t: wait4 rusage, WNOHANG, none ready: %s status 0x%x rusage %s\n",
           ans(r, c), (unsigned)st, shape(&ru));
    poison(&ru);
    st = 0x5a5a;
    r = wait4_(-1, &st, WNOHANG, &ru);
    printf("t: wait4 rusage, WNOHANG any, none ready: %s status 0x%x rusage %s\n",
           ans(r, c), (unsigned)st, shape(&ru));
    st = 0x5a5a;
    r = wait4_(c, &st, WNOHANG, NULL);
    printf("t: wait4 no rusage, WNOHANG, none ready: %s status 0x%x\n", ans(r, c), (unsigned)st);
    kill(c, SIGKILL);
    poison(&ru);
    st = 0;
    r = wait4_(c, &st, 0, &ru);
    report("wait4 rusage, that child killed", r, c, st, &ru);

    /* WNOHANG once the child has exited (a blocking wait would have
     * reaped it; the exit is waited out by WNOHANG polls). */
    c = child_exit(5);
    r = 0;
    for (int i = 0; i < 2000 && r == 0; i++) {
        poison(&ru);
        st = 0;
        r = wait4_(c, &st, WNOHANG, &ru);
        if (r == 0)
            usleep(1000);
    }
    report("wait4 rusage, WNOHANG, exited 5", r, c, st, &ru);

    /* A bad rusage pointer: the answer, whether the status was
     * written and whether the child was reaped. First an address in
     * the user half that is not mapped, then one in the kernel's. */
    c = child_exit(3);
    st = 0x5a5a;
    r = wait4_(c, &st, 0, (void *)8);
    int gone = reaped(c);
    printf("t: wait4 rusage unmapped: %s status 0x%x reaped %d\n", ans(r, c), (unsigned)st, gone);
    if (!gone)
        wait4_(c, NULL, 0, NULL);

    c = child_exit(4);
    st = 0x5a5a;
    r = wait4_(c, &st, 0, (void *)0xffff800000000000ul);
    gone = reaped(c);
    printf("t: wait4 rusage kernel address: %s status 0x%x reaped %d\n", ans(r, c), (unsigned)st, gone);
    if (!gone)
        wait4_(c, NULL, 0, NULL);

    /* A bad rusage pointer and WNOHANG with none ready: nothing to
     * copy, so no fault. */
    c = child_pause();
    r = wait4_(c, &st, WNOHANG, (void *)8);
    printf("t: wait4 rusage unmapped, WNOHANG, none ready: %s\n", ans(r, c));
    kill(c, SIGKILL);
    wait4_(c, NULL, 0, NULL);

    /* A bad status pointer in the user half with a good rusage: the
     * status fault is the answer and the rusage is not written. */
    c = child_exit(2);
    poison(&ru);
    r = wait4_(c, (int *)8, 0, &ru);
    gone = reaped(c);
    printf("t: wait4 status unmapped, rusage given: %s rusage %s reaped %d\n", ans(r, c), shape(&ru), gone);
    if (!gone)
        wait4_(c, NULL, 0, NULL);

    /* Options combined: WUNTRACED for a stopped child, then the same
     * child killed and reaped. */
    c = child_stop();
    poison(&ru);
    st = 0;
    r = wait4_(c, &st, WUNTRACED, &ru);
    report("wait4 rusage, WUNTRACED, stopped", r, c, st, &ru);
    poison(&ru);
    st = 0x5a5a;
    r = wait4_(c, &st, WUNTRACED | WNOHANG, &ru);
    printf("t: wait4 rusage, WUNTRACED|WNOHANG, reported already: %s status 0x%x rusage %s\n",
           ans(r, c), (unsigned)st, shape(&ru));
    kill(c, SIGKILL);
    poison(&ru);
    st = 0;
    r = wait4_(c, &st, WUNTRACED, &ru);
    report("wait4 rusage, WUNTRACED, then killed", r, c, st, &ru);

    /* An unknown option bit with a rusage. */
    poison(&ru);
    r = wait4_(-1, &st, 0x100, &ru);
    printf("t: wait4 rusage, unknown option: %s rusage %s\n", ans(r, 0), shape(&ru));

    /* getrusage: each who, a who it does not know, a bad pointer. */
    static const struct { int who; const char *name; } whos[] = {
        { RUSAGE_SELF, "RUSAGE_SELF" }, { RUSAGE_CHILDREN, "RUSAGE_CHILDREN" },
        { 1 /* RUSAGE_THREAD */, "RUSAGE_THREAD" },
    };
    for (unsigned i = 0; i < sizeof whos / sizeof whos[0]; i++) {
        poison(&ru);
        r = getrusage_((long)whos[i].who, &ru);
        int w = !untouched(&ru), s = sane(&ru), d = documented(&ru);
        printf("t: getrusage %s: %s written %d sane %d as documented %d\n",
               whos[i].name, ans(r, 0), w, s, d);
    }
    poison(&ru);
    r = getrusage_(5L, &ru);
    printf("t: getrusage who 5: %s rusage %s\n", ans(r, 0), shape(&ru));
    r = getrusage_((long)RUSAGE_SELF, (void *)8);
    printf("t: getrusage unmapped: %s\n", ans(r, 0));
    r = getrusage_((long)RUSAGE_SELF, (void *)0xffff800000000000ul);
    printf("t: getrusage kernel address: %s\n", ans(r, 0));
    r = getrusage_(5L, (void *)8);
    printf("t: getrusage who 5, unmapped: %s\n", ans(r, 0));

    printf("t: done\n");
    fflush(stdout);
    pause();
}
