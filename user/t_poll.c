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
 * and ppoll over the same pipe, and a wait under a signal set; and
 * the four calls on descriptors at 128, 500 and 1023, with select's
 * nfds at the table's size and above it; and poll and ppoll over 65,
 * 1024 and 1025 pollfds (RLIMIT_NOFILE is 1024 on both kernels: up
 * to it every pollfd is examined, above it EINVAL), and over 600 of
 * them whose last ones lie in a page that is not mapped (EFAULT).
 * Each line computes its
 * facts before printing them. One "t: " line per fact both agree
 * on. It ends by sleeping, so neither kernel has an init exit to
 * react to. */
#include <errno.h>
#include <poll.h>
#include <signal.h>
#include <sys/mman.h>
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

/* select and poll on the descriptors the table holds beyond the first
 * 128 (FD_SETSIZE is 1024, and so is the table: files/fd.h): a pipe's
 * ends at 1023, 500 and 128, empty, readable and writable, by select,
 * pselect, poll and ppoll; then nfds at the table's size and above it
 * with the bits handed. 1023 goes first and stays open to the end,
 * because the reference kernel cuts nfds to the size its table has
 * grown to (64 at first, 1024 once 1023 has been open), and a bit
 * from there up it neither reads nor writes. */
static void bit_set(unsigned long *s, int fd) { s[fd / 64] |= 1ul << (fd % 64); }
static int bit_get(const unsigned long *s, int fd) { return (s[fd / 64] >> (fd % 64)) & 1; }

static void high_at(int p[2], int h)
{
    fd_set r, w;
    struct timeval tv = { 0, 0 };
    struct timespec ts = { 0, 0 };
    char b;
    if (dup2(p[0], h) != h) {
        printf("t: high %d dup2 failed\n", h);
        return;
    }
    FD_ZERO(&r);
    FD_SET(h, &r);
    int n = select(h + 1, &r, NULL, NULL, &tv);
    int in = FD_ISSET(h, &r) != 0;
    FD_ZERO(&r);
    FD_SET(h, &r);
    int n2 = pselect(h + 1, &r, NULL, NULL, &ts, NULL);
    int in2 = FD_ISSET(h, &r) != 0;
    struct pollfd pf = { .fd = h, .events = POLLIN };
    int n3 = poll(&pf, 1, 0);
    int n4 = ppoll(&pf, 1, &ts, NULL);
    printf("t: high %d empty select %d %d pselect %d %d poll %d ppoll %d %d\n", h, n, in, n2, in2, n3, n4,
           pf.revents);

    if (write(p[1], "h", 1) != 1)
        return;
    FD_ZERO(&r);
    FD_SET(h, &r);
    tv = (struct timeval){ 0, 0 };
    n = select(h + 1, &r, NULL, NULL, &tv);
    in = FD_ISSET(h, &r) != 0;
    FD_ZERO(&r);
    FD_SET(h, &r);
    n2 = pselect(h + 1, &r, NULL, NULL, &ts, NULL);
    in2 = FD_ISSET(h, &r) != 0;
    pf.revents = 0;
    n3 = poll(&pf, 1, 0);
    int in3 = (pf.revents & POLLIN) != 0;
    pf.revents = 0;
    n4 = ppoll(&pf, 1, &ts, NULL);
    int in4 = (pf.revents & POLLIN) != 0;
    printf("t: high %d readable select %d %d pselect %d %d poll %d %d ppoll %d %d\n", h, n, in, n2, in2, n3, in3,
           n4, in4);
    if (read(h, &b, 1) != 1)
        return;

    if (dup2(p[1], h) != h)                           /* the write end in its place */
        return;
    FD_ZERO(&w);
    FD_SET(h, &w);
    tv = (struct timeval){ 0, 0 };
    n = select(h + 1, NULL, &w, NULL, &tv);
    in = FD_ISSET(h, &w) != 0;
    FD_ZERO(&w);
    FD_SET(h, &w);
    n2 = pselect(h + 1, NULL, &w, NULL, &ts, NULL);
    in2 = FD_ISSET(h, &w) != 0;
    pf = (struct pollfd){ .fd = h, .events = POLLOUT };
    n3 = poll(&pf, 1, 0);
    in3 = (pf.revents & POLLOUT) != 0;
    pf.revents = 0;
    n4 = ppoll(&pf, 1, &ts, NULL);
    in4 = (pf.revents & POLLOUT) != 0;
    printf("t: high %d writable select %d %d pselect %d %d poll %d %d ppoll %d %d\n", h, n, in, n2, in2, n3, in3,
           n4, in4);
}

/* poll and ppoll over many pollfds: every one the pipe's read end
 * with a byte waiting but for a few skipped (-1) and one that is not
 * open, the last pollfd the open one checked, so a kernel that looks
 * at fewer answers otherwise. 1025 is one above RLIMIT_NOFILE. */
static struct pollfd many[1025];

static void many_fill(int fd, int k)
{
    for (int i = 0; i < k; i++)
        many[i] = (struct pollfd){ .fd = (i % 7 == 3) ? -1 : fd, .events = POLLIN };
    many[k / 2].fd = 1021;                            /* not open: POLLNVAL, counted */
}

static void many_at(int fd, int k)
{
    struct timespec ts = { 0, 0 };
    many_fill(fd, k);
    errno = 0;
    int n = poll(many, (nfds_t)k, 0);
    int e = errno == EINVAL;
    int last = k <= 1024 ? many[k - 1].revents : -1;
    int nval = k <= 1024 ? (many[k / 2].revents & POLLNVAL) != 0 : -1;
    int skip = many[3].revents;
    many_fill(fd, k);
    errno = 0;
    int n2 = ppoll(many, (nfds_t)k, &ts, NULL);
    int e2 = errno == EINVAL;
    int last2 = k <= 1024 ? many[k - 1].revents : -1;
    printf("t: many %d poll %d %d %d %d %d ppoll %d %d %d\n", k, n, e, last, nval, skip, n2, e2, last2);
}

/* 600 pollfds from 2048 bytes before the end of a mapped page: the
 * 257th on lie in the next page, which is unmapped. EFAULT. */
static void many_fault(int fd)
{
    char *m = mmap(NULL, 8192, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (m == MAP_FAILED) {
        printf("t: many fault mmap failed\n");
        return;
    }
    munmap(m + 4096, 4096);
    struct pollfd *pf = (struct pollfd *)(m + 4096 - 2048);
    for (int i = 0; i < 256; i++)
        pf[i] = (struct pollfd){ .fd = fd, .events = POLLIN };
    struct timespec ts = { 0, 0 };
    errno = 0;
    int n = poll(pf, 600, 0);
    int e = errno == EFAULT;
    errno = 0;
    int n2 = ppoll(pf, 600, &ts, NULL);
    int e2 = errno == EFAULT;
    printf("t: many fault poll %d %d ppoll %d %d\n", n, e, n2, e2);
    munmap(m, 4096);
}

static void many_tests(void)
{
    int p[2];
    if (pipe(p) < 0 || write(p[1], "m", 1) != 1)
        return;
    many_at(p[0], 65);
    many_at(p[0], 1024);
    many_at(p[0], 1025);
    many_fault(p[0]);
    close(p[0]);
    close(p[1]);
}

static void high_tests(void)
{
    int p[2];
    if (pipe(p) < 0)
        return;
    high_at(p, 1023);
    high_at(p, 500);
    high_at(p, 128);
    close(500);
    close(128);
    if (dup2(p[0], 1023) != 1023 || dup2(p[1], 1022) != 1022 || write(p[1], "n", 1) != 1)
        return;

    fd_set r, w, x;                                   /* three sets at the table's size */
    struct timeval tv = { 0, 0 };
    FD_ZERO(&r);
    FD_ZERO(&w);
    FD_ZERO(&x);
    FD_SET(1023, &r);
    FD_SET(1022, &w);
    FD_SET(1023, &x);
    int n = select(1024, &r, &w, &x, &tv);
    printf("t: high three sets %d %d %d %d\n", n, FD_ISSET(1023, &r) != 0, FD_ISSET(1022, &w) != 0,
           FD_ISSET(1023, &x) != 0);

    /* nfds above the table's size, the sets as long as nfds says: cut
     * to the table, the bits from there up neither examined (1500 is
     * no descriptor) nor written */
    unsigned long big[32];
    memset(big, 0, sizeof big);
    bit_set(big, 1023);
    bit_set(big, 1500);
    tv = (struct timeval){ 0, 0 };
    long rr = syscall(SYS_select, 2048L, big, 0L, 0L, &tv);
    printf("t: high nfds 2048 select %ld %d %d\n", rr, bit_get(big, 1023), bit_get(big, 1500));
    struct timespec ts = { 0, 0 };
    rr = syscall(SYS_pselect6, 2048L, big, 0L, 0L, &ts, 0L);
    printf("t: high nfds 2048 pselect6 %ld %d %d\n", rr, bit_get(big, 1023), bit_get(big, 1500));

    /* nfds above the table's size over sets of the table's size that
     * end where the mapping does: nothing past them is read */
    char *m = mmap(NULL, 8192, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (m == MAP_FAILED || munmap(m + 4096, 4096) != 0)
        return;
    unsigned long *edge = (unsigned long *)(m + 4096 - 128);
    bit_set(edge, 1023);
    tv = (struct timeval){ 0, 0 };
    rr = syscall(SYS_select, 1025L, edge, 0L, 0L, &tv);
    printf("t: high nfds 1025 at the edge %ld %d\n", rr, bit_get(edge, 1023));
    tv = (struct timeval){ 0, 0 };
    rr = syscall(SYS_select, 0x7fffffffL, edge, 0L, 0L, &tv);
    printf("t: high nfds INT_MAX %ld %d\n", rr, bit_get(edge, 1023));

    FD_ZERO(&r);                                      /* not open, below the table's size */
    FD_SET(500, &r);
    FD_SET(1023, &r);
    tv = (struct timeval){ 0, 0 };
    n = select(1024, &r, NULL, NULL, &tv);
    int e = n < 0 ? errno : 0;
    printf("t: high not open %d %d\n", n, e == EBADF);

    char b;
    if (read(1023, &b, 1) != 1)
        return;
    pid_t c = fork();                                 /* the wait, at 1023 */
    if (c == 0) {
        usleep(200000);
        if (write(1022, "y", 1) != 1)
            _exit(1);
        _exit(0);
    }
    FD_ZERO(&r);
    FD_SET(1023, &r);
    n = select(1024, &r, NULL, NULL, NULL);
    int in = n == 1 && FD_ISSET(1023, &r);
    if (read(1023, &b, 1) != 1)
        in = 0;
    printf("t: high waited %d\n", in);
    waitpid(c, NULL, 0);
    close(1023);
    close(1022);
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
    high_tests();
    many_tests();
    printf("t: done\n");
    fflush(stdout);
    for (;;)
        sleep(1);
}
