/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The seventh differential test (test/diff/run.sh, syscall/ABI.md):
 * poll and its wait queue. Hosted C against musl 1.2.5, run as init
 * on the reference kernel and on this one; it needs no typed input.
 * poll over pipes: nothing ready with a zero timeout, a byte waited
 * for with an infinite timeout (a child writes after a pause, so the
 * poll blocks on the wait queue and an event wakes it), a timeout
 * that expires, a write end's hang-up (POLLHUP) and a read end's
 * error (POLLERR) when the other end closes, POLLOUT on room, and
 * POLLNVAL for a descriptor that is not open. Then select, pselect
 * and ppoll over the same pipe, and a wait under a signal set. Each line computes its
 * facts before printing them. One "t: " line per fact both agree
 * on. It ends by sleeping, so neither kernel has an init exit to
 * react to. */
#include <errno.h>
#include <poll.h>
#include <signal.h>
#include <sys/select.h>
#include <sys/syscall.h>
#include <stdio.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>

static volatile sig_atomic_t usr1s;
static void on_usr1(int sig) { (void)sig; usr1s++; }

/* A child that signals its parent after a pause. */
static pid_t signal_later(void)
{
    pid_t c = fork();
    if (c == 0) {
        usleep(200000);
        kill(getppid(), SIGUSR1);
        _exit(0);
    }
    return c;
}

/* select, pselect and ppoll over a pipe: the same facts as poll's,
 * and a wait under a signal set that lets in a signal the thread
 * otherwise blocks: the wait ends with EINTR after the handler, and
 * the thread's own set is back. */
static void select_tests(void)
{
    int p[2];
    if (pipe(p) < 0)
        return;
    fd_set r, w;
    struct timeval tv = { 0, 0 };
    FD_ZERO(&r);
    FD_SET(p[0], &r);
    int n = select(p[0] + 1, &r, NULL, NULL, &tv);    /* empty: nothing, the set cleared */
    int in = FD_ISSET(p[0], &r) != 0;
    printf("t: select empty %d %d\n", n, in);

    FD_ZERO(&w);
    FD_SET(p[1], &w);
    tv = (struct timeval){ 0, 0 };
    n = select(p[1] + 1, NULL, &w, NULL, &tv);        /* room: writable */
    in = FD_ISSET(p[1], &w) != 0;
    printf("t: select writable %d %d\n", n, in);

    if (write(p[1], "x", 1) != 1)
        return;
    FD_ZERO(&r);
    FD_SET(p[0], &r);
    FD_ZERO(&w);
    FD_SET(p[1], &w);
    tv = (struct timeval){ 0, 0 };
    n = select(p[1] + 1, &r, &w, NULL, &tv);          /* a byte and room: both */
    in = FD_ISSET(p[0], &r) != 0;
    int out = FD_ISSET(p[1], &w) != 0;
    printf("t: select both %d %d %d\n", n, in, out);
    char b;
    if (read(p[0], &b, 1) != 1)
        return;

    pid_t c = fork();                                 /* the wait: a child writes after a pause */
    if (c == 0) {
        usleep(200000);
        if (write(p[1], "y", 1) != 1)
            _exit(1);
        _exit(0);
    }
    FD_ZERO(&r);
    FD_SET(p[0], &r);
    n = select(p[0] + 1, &r, NULL, NULL, NULL);       /* for ever: until the write */
    in = n == 1 && FD_ISSET(p[0], &r);
    if (read(p[0], &b, 1) != 1)
        in = 0;
    printf("t: select waited %d\n", in);
    waitpid(c, NULL, 0);

    FD_ZERO(&r);
    FD_SET(p[0], &r);
    tv = (struct timeval){ 0, 100000 };
    n = select(p[0] + 1, &r, NULL, NULL, &tv);        /* a timeout that expires */
    in = FD_ISSET(p[0], &r) != 0;
    printf("t: select timeout %d %d\n", n, in);

    FD_ZERO(&r);
    FD_SET(9, &r);
    tv = (struct timeval){ 0, 0 };
    n = select(10, &r, NULL, NULL, &tv);              /* a descriptor that is not open */
    int e = n < 0 ? errno : 0;
    printf("t: select not open %d %d\n", n, e == EBADF);
    n = select(-1, NULL, NULL, NULL, &tv);
    e = n < 0 ? errno : 0;
    printf("t: select negative %d %d\n", n, e == EINVAL);
    tv = (struct timeval){ 0, 50000 };
    n = select(0, NULL, NULL, NULL, &tv);             /* no sets: a sleep */
    printf("t: select sleep %d\n", n);

    struct timespec ts = { 0, 0 };
    FD_ZERO(&r);
    FD_SET(p[0], &r);
    n = pselect(p[0] + 1, &r, NULL, NULL, &ts, NULL);
    in = FD_ISSET(p[0], &r) != 0;
    printf("t: pselect empty %d %d\n", n, in);

    struct sigaction sa;
    memset(&sa, 0, sizeof sa);
    sa.sa_handler = on_usr1;
    sigaction(SIGUSR1, &sa, NULL);
    sigset_t block, none, now;
    sigemptyset(&block);
    sigaddset(&block, SIGUSR1);
    sigemptyset(&none);
    sigprocmask(SIG_BLOCK, &block, NULL);             /* blocked, but for the waits below */
    usr1s = 0;
    c = signal_later();
    FD_ZERO(&r);
    FD_SET(p[0], &r);
    n = pselect(p[0] + 1, &r, NULL, NULL, NULL, &none);
    e = n < 0 ? errno : 0;
    int ran = usr1s;
    sigprocmask(SIG_BLOCK, NULL, &now);
    int back = sigismember(&now, SIGUSR1);
    printf("t: pselect signal %d %d %d %d\n", n, e == EINTR, ran, back);
    waitpid(c, NULL, 0);

    struct pollfd pf = { .fd = p[0], .events = POLLIN };
    ts = (struct timespec){ 0, 0 };
    n = ppoll(&pf, 1, &ts, NULL);
    printf("t: ppoll empty %d %d\n", n, pf.revents);
    ts = (struct timespec){ 0, 100000000 };
    n = ppoll(&pf, 1, &ts, NULL);
    printf("t: ppoll timeout %d %d\n", n, pf.revents);
    if (write(p[1], "z", 1) != 1)
        return;
    n = ppoll(&pf, 1, NULL, NULL);
    in = (pf.revents & POLLIN) != 0;
    printf("t: ppoll readable %d %d\n", n, in);
    if (read(p[0], &b, 1) != 1)
        return;
    usr1s = 0;
    c = signal_later();
    n = ppoll(&pf, 1, NULL, &none);
    e = n < 0 ? errno : 0;
    ran = usr1s;
    sigprocmask(SIG_BLOCK, NULL, &now);
    back = sigismember(&now, SIGUSR1);
    printf("t: ppoll signal %d %d %d %d\n", n, e == EINTR, ran, back);
    waitpid(c, NULL, 0);

    /* raw calls: every argument a long, as syscall() reads them (an
     * int in the sixth place, which is passed on the stack, leaves
     * the upper half of its word whatever was there) */
    long rr = syscall(SYS_ppoll, &pf, 1L, 0L, &none, 4L);  /* a set of the wrong size */
    e = rr < 0 ? errno : 0;
    printf("t: ppoll set size %ld %d\n", rr, e == EINVAL);
    long pack[2] = { (long)&none, 4 };
    ts = (struct timespec){ 0, 0 };
    rr = syscall(SYS_pselect6, 0L, 0L, 0L, 0L, &ts, pack);
    e = rr < 0 ? errno : 0;
    printf("t: pselect set size %ld %d\n", rr, e == EINVAL);
    ts = (struct timespec){ 0, 2000000000 };
    rr = syscall(SYS_pselect6, 0L, 0L, 0L, 0L, &ts, 0L);  /* a timespec no clock has */
    e = rr < 0 ? errno : 0;
    printf("t: pselect bad time %ld %d\n", rr, e == EINVAL);
    sigprocmask(SIG_UNBLOCK, &block, NULL);
    close(p[0]);
    close(p[1]);
}

int main(void)
{
    int p[2];
    if (pipe(p) < 0) {
        printf("t: pipe failed\n");
        return 1;
    }
    struct pollfd pf = { .fd = p[0], .events = POLLIN };

    int r = poll(&pf, 1, 0);                          /* empty: nothing ready */
    printf("t: empty %d %d\n", r, pf.revents);

    if (write(p[1], "x", 1) != 1)
        return 1;
    pf.revents = 0;
    r = poll(&pf, 1, 0);                              /* a byte: readable */
    printf("t: readable %d %d\n", r, (pf.revents & POLLIN) != 0);
    char b;
    if (read(p[0], &b, 1) != 1)
        return 1;

    pid_t c = fork();                                 /* the wait queue: a child writes after a pause */
    if (c == 0) {
        usleep(200000);
        if (write(p[1], "y", 1) != 1)
            _exit(1);
        _exit(0);
    }
    pf.revents = 0;
    r = poll(&pf, 1, -1);                             /* blocks until the child's write wakes it */
    int woke = r == 1 && (pf.revents & POLLIN);
    if (read(p[0], &b, 1) != 1)
        woke = 0;
    printf("t: waited %d\n", woke);
    int st;
    waitpid(c, &st, 0);

    pf.revents = 0;
    r = poll(&pf, 1, 100);                            /* empty, a timeout that expires */
    printf("t: timeout %d %d\n", r, pf.revents);

    struct pollfd wp = { .fd = p[1], .events = POLLOUT };
    r = poll(&wp, 1, 0);                              /* the write end has room */
    printf("t: writable %d %d\n", r, (wp.revents & POLLOUT) != 0);

    close(p[1]);                                      /* the write end closes */
    pf.events = POLLIN;
    pf.revents = 0;
    r = poll(&pf, 1, 0);
    printf("t: hangup %d %d\n", r, (pf.revents & POLLHUP) != 0);

    int q[2];
    if (pipe(q) < 0)
        return 1;
    close(q[0]);                                      /* the read end closes: the write end errors */
    struct pollfd ep = { .fd = q[1], .events = POLLOUT };
    r = poll(&ep, 1, 0);
    printf("t: err %d %d\n", r, (ep.revents & POLLERR) != 0);
    close(q[1]);

    struct pollfd bad = { .fd = 9, .events = POLLIN };
    r = poll(&bad, 1, 0);                             /* not open */
    printf("t: nval %d %d\n", r, (bad.revents & POLLNVAL) != 0);

    struct pollfd none = { .fd = -1, .events = POLLIN };
    r = poll(&none, 1, 0);                            /* a negative fd is skipped */
    printf("t: negative %d %d\n", r, none.revents);

    select_tests();
    printf("t: done\n");
    fflush(stdout);
    for (;;)
        sleep(1);
}
