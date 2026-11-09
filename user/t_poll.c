/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The seventh differential test (test/diff/run.sh, syscall/ABI.md):
 * poll and its wait queue. Hosted C against musl 1.2.5, run as init
 * on the reference kernel and on this one; it needs no typed input.
 * poll over pipes: nothing ready with a zero timeout, a byte waited
 * for with an infinite timeout (a child writes after a pause, so the
 * poll blocks on the wait queue and an event wakes it), a timeout
 * that expires, a write end's hang-up (POLLHUP) and a read end's
 * error (POLLERR) when the other end closes, POLLOUT on room, and
 * POLLNVAL for a descriptor that is not open. Each line computes its
 * facts before printing them. One "t: " line per fact both agree
 * on. It ends by sleeping, so neither kernel has an init exit to
 * react to. */
#include <errno.h>
#include <poll.h>
#include <stdio.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>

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

    printf("t: done\n");
    fflush(stdout);
    for (;;)
        sleep(1);
}
