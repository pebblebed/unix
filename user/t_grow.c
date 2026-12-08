/* Copyright 2026 Pebblebed Management Company, LLC. */
/* A descriptor table that grows on demand (PLAN.md, c26), for the
 * differential harness (test/diff). A process's table starts small
 * and grows when a descriptor beyond it is needed, to the limit
 * RLIMIT_NOFILE reports; what a program can see of that is nothing
 * but select's cut of its sets (below), so these lines say that
 * nothing else changes: a descriptor made at 63, 64, 65, 200 and 1023
 * by dup2 and by F_DUPFD in a process that has never had one so
 * high, each a child forked while the parent's table is still as
 * small as it was made; what was open, its flags and its positions,
 * across a growth; a fork after a growth; a growth while another
 * thread of the process is blocked in a read and another in a poll
 * on a low descriptor; threads growing and using one table at once;
 * and select on a set bit whose descriptor is not open, below and
 * above the table's size.
 *
 * Every fact of a line is computed before its printf, and a line is
 * printed by one process at a time: a parent waits for its child
 * before it prints again. */
#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#include <pthread.h>
#include <stdio.h>
#include <string.h>
#include <sys/resource.h>
#include <sys/select.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <unistd.h>

/* Run f(arg) in a child and wait for it: its exit status. The child
 * is a copy made now, so its table is the size the parent's is. */
static int in_child(void (*f)(int), int arg)
{
    fflush(stdout);
    pid_t pid = fork();
    if (pid == 0) {
        f(arg);
        fflush(stdout);
        _exit(0);
    }
    int st = -1;
    waitpid(pid, &st, 0);
    return WIFEXITED(st) ? WEXITSTATUS(st) : 100 + WTERMSIG(st);
}

/* A descriptor at n by dup2 and by F_DUPFD, in a process whose
 * highest descriptor so far is a handful. */
static void reach(int n)
{
    int p[2];
    long r0 = pipe(p);
    long w = write(p[1], "ab", 2);
    errno = 0;
    long r1 = dup2(p[0], n);
    long e1 = errno;
    char c = 0;
    long rd = read(n, &c, 1);
    long gf = fcntl(n, F_GETFD);
    long c1 = close(n);
    errno = 0;
    long c2 = close(n);
    long e2 = errno;
    printf("t: reach %d: pipe %ld write %ld, dup2 %ld errno %ld, read %ld '%c', F_GETFD %ld, close %ld, again %ld EBADF %d\n",
           n, r0, w, r1, e1, rd, c, gf, c1, c2, e2 == EBADF);
    errno = 0;
    long d1 = fcntl(p[0], F_DUPFD, (long)n);
    long e3 = errno;
    errno = 0;
    long d2 = fcntl(p[0], F_DUPFD_CLOEXEC, (long)n);
    long e4 = errno;
    long g1 = fcntl(n, F_GETFD);
    long g2 = d2 >= 0 ? fcntl((int)d2, F_GETFD) : -2;
    rd = read(n, &c, 1);
    int low = open("/bin/t_grow", O_RDONLY);      /* the lowest free is still low */
    printf("t: reach %d: F_DUPFD %ld errno %ld, F_DUPFD_CLOEXEC %ld EMFILE %d, flags %ld %ld, read %ld '%c', next open %d\n",
           n, d1, e3, d2, e4 == EMFILE, g1, g2, rd, c, low);
}

/* What is open stays as it was across a growth: the file, its
 * close-on-exec flag, its position; and across a fork after it. */
static void grown_child(int fd)
{
    char c = 0;
    long g200 = fcntl(200, F_GETFD), gfd = fcntl(fd, F_GETFD);
    long pos = lseek(fd, 0, SEEK_CUR);
    long mv = lseek(fd, 11, SEEK_SET);            /* the position is the open file's: the parent sees it */
    long rd = read(200, &c, 1);
    errno = 0;
    long hi = dup2(fd, 1000);
    long e = errno;
    long g63 = fcntl(63, F_GETFD);
    errno = 0;
    long g64 = fcntl(64, F_GETFD);
    int e64 = errno;
    printf("t: forked after growth: 200 flags %ld, file flags %ld position %ld moved %ld, read 200 %ld '%c',"
           " dup2 to 1000 %ld errno %ld, 63 flags %ld, 64 %ld EBADF %d\n",
           g200, gfd, pos, mv, rd, c, hi, e, g63, g64, e64 == EBADF);
}

static void across(int unused)
{
    (void)unused;
    int p[2];
    long r0 = pipe(p);
    int fd = open("/bin/t_grow", O_RDONLY | O_CLOEXEC);
    long pos0 = lseek(fd, 7, SEEK_SET);
    long d63 = dup2(p[1], 63);                    /* the last slot of a table of 64 */
    long w = write(63, "xyz", 3);
    errno = 0;
    long r1 = dup2(p[0], 200);                    /* the growth */
    long e1 = errno;
    char c = 0;
    long rd = read(200, &c, 1);
    long gfd = fcntl(fd, F_GETFD), pos = lseek(fd, 0, SEEK_CUR);
    long g63 = fcntl(63, F_GETFD), g200 = fcntl(200, F_GETFD);
    long w2 = write(63, "q", 1);
    printf("t: across a growth: pipe %ld, 63 %ld write %ld, dup2 to 200 %ld errno %ld, read %ld '%c',"
           " file close-on-exec %d position %ld then %ld, 63 flags %ld, 200 flags %ld, write %ld\n",
           r0, d63, w, r1, e1, rd, c, gfd == FD_CLOEXEC, pos0, pos, g63, g200, w2);
    int st = in_child(grown_child, fd);
    long pos2 = lseek(fd, 0, SEEK_CUR);
    char buf[4] = { 0, 0, 0, 0 };
    rd = read(p[0], buf, 3);                      /* the child read 'y': "zq" is left */
    errno = 0;
    long g1000 = fcntl(1000, F_GETFD);
    int e1000 = errno;
    printf("t: after the fork: child %d, position %ld, read %ld \"%s\", 1000 here %ld EBADF %d\n", st, pos2, rd, buf,
           g1000, e1000 == EBADF);
}

/* A growth while one thread of the process is blocked in a read and
 * another in a poll, each on a low descriptor of the table that
 * grows: both then complete on what they were waiting for. */
static int rp[2], pp[2];
static volatile int blocked;
static long read_got, poll_got, poll_rev;
static char read_byte;

static void *reader(void *arg)
{
    (void)arg;
    __atomic_add_fetch(&blocked, 1, __ATOMIC_SEQ_CST);
    read_got = read(rp[0], &read_byte, 1);
    return NULL;
}

static void *poller(void *arg)
{
    (void)arg;
    struct pollfd pf = { .fd = pp[0], .events = POLLIN, .revents = 0 };
    __atomic_add_fetch(&blocked, 1, __ATOMIC_SEQ_CST);
    poll_got = poll(&pf, 1, -1);
    poll_rev = pf.revents;
    return NULL;
}

static void blocked_threads(int unused)
{
    (void)unused;
    pthread_t a, b;
    long r0 = pipe(rp), r1 = pipe(pp);
    pthread_create(&a, NULL, reader, NULL);
    pthread_create(&b, NULL, poller, NULL);
    while (__atomic_load_n(&blocked, __ATOMIC_SEQ_CST) < 2)
        usleep(1000);
    usleep(100000);                               /* both are in their waits */
    errno = 0;
    long g = dup2(rp[1], 300);                    /* the growth, under them */
    long e = errno;
    long w1 = write(300, "r", 1);                 /* through the new descriptor */
    long w2 = write(pp[1], "p", 1);
    pthread_join(a, NULL);
    pthread_join(b, NULL);
    printf("t: blocked across a growth: pipes %ld %ld, dup2 to 300 %ld errno %ld, writes %ld %ld,"
           " the read %ld '%c', the poll %ld POLLIN %d\n",
           r0, r1, g, e, w1, w2, read_got, read_byte, poll_got, (poll_rev & POLLIN) != 0);
}

/* Threads of one process growing and using its table at once: each
 * thread dups a pipe's end to a high descriptor of its own, many
 * times, while it opens, reads and closes low ones; the count of
 * calls that did not answer as they must is the line. */
#define RACERS 4
#define ROUNDS 200
static int race_pipe[2];
static pthread_barrier_t race_go;
static long race_bad[RACERS];

static void *racer(void *arg)
{
    long me = (long)arg, bad = 0;
    int high = 100 + (int)me * 200;               /* 100, 300, 500, 700 */
    pthread_barrier_wait(&race_go);
    for (int i = 0; i < ROUNDS; i++) {
        if (dup2(race_pipe[1], high + i % 7) != high + i % 7)
            bad++;
        int fd = open("/bin/t_grow", O_RDONLY);
        char c = 0;
        if (fd < 0 || lseek(fd, 1, SEEK_SET) != 1 || read(fd, &c, 1) != 1 || c != 'E')
            bad++;
        if (fcntl(high + i % 7, F_GETFD) != 0)
            bad++;
        if (fd >= 0 && close(fd) != 0)
            bad++;
        if (close(high + i % 7) != 0)
            bad++;
    }
    race_bad[me] = bad;
    return NULL;
}

static void racing(int unused)
{
    (void)unused;
    pthread_t th[RACERS];
    long r0 = pipe(race_pipe), bad = 0;
    pthread_barrier_init(&race_go, NULL, RACERS);
    for (long i = 0; i < RACERS; i++)
        pthread_create(&th[i], NULL, racer, (void *)i);
    for (int i = 0; i < RACERS; i++) {
        pthread_join(th[i], NULL);
        bad += race_bad[i];
    }
    long w = write(race_pipe[1], "k", 1);
    char c = 0;
    long rd = read(race_pipe[0], &c, 1);
    printf("t: growing and using one table at once: pipe %ld, wrong answers %ld, then write %ld read %ld '%c'\n", r0,
           bad, w, rd, c);
}

/* select on a set bit whose descriptor is not open. The reference
 * kernel cuts n to the size its table has grown to and ignores the
 * bits from there up, leaving them set: so in a process that has had
 * no descriptor above a handful, a bit below 64 is EBADF and a bit
 * from 64 up is ignored; once a descriptor at 1023 has been open the
 * table is as large as it gets and every bit below 1024 is EBADF.
 * (Between the two the reference kernel's table has sizes this one's
 * has not: syscall/ABI.md, select.) */
static void select_line(const char *when, int bit, int n)
{
    fd_set r;
    FD_ZERO(&r);
    FD_SET(bit, &r);
    struct timeval tv = { 0, 0 };
    errno = 0;
    int got = select(n, &r, NULL, NULL, &tv);
    int e = errno;
    int left = FD_ISSET(bit, &r) != 0;
    printf("t: select %s: bit %d of %d not open: %d EBADF %d left set %d\n", when, bit, n, got, e == EBADF, left);
}

static void select_sizes(int unused)
{
    (void)unused;
    select_line("small", 10, 128);
    select_line("small", 63, 128);
    select_line("small", 64, 128);
    select_line("small", 100, 128);
    select_line("small", 1000, 1024);
    long hi = dup2(0, 1023);
    long cl = close(1023);
    printf("t: select: 1023 opened %ld and closed %ld\n", hi, cl);
    select_line("grown", 10, 128);
    select_line("grown", 64, 128);
    select_line("grown", 100, 128);
    select_line("grown", 1000, 1024);
}

int main(void)
{
    setvbuf(stdout, NULL, _IOLBF, 0);
    struct rlimit rl = { 0, 0 };
    int gr = getrlimit(RLIMIT_NOFILE, &rl);
    printf("t: RLIMIT_NOFILE %d soft %ld\n", gr, (long)rl.rlim_cur);
    static const int at[] = { 63, 64, 65, 200, 1023 };
    for (unsigned i = 0; i < sizeof at / sizeof at[0]; i++) {
        int st = in_child(reach, at[i]);
        printf("t: reach %d: child %d\n", at[i], st);
    }
    int st = in_child(across, 0);
    printf("t: across: child %d\n", st);
    st = in_child(blocked_threads, 0);
    printf("t: blocked: child %d\n", st);
    st = in_child(racing, 0);
    printf("t: racing: child %d\n", st);
    st = in_child(select_sizes, 0);
    printf("t: select: child %d\n", st);
    /* The parent's table was never grown: its children's were. */
    errno = 0;
    long g = fcntl(64, F_GETFD);
    int e = errno;
    select_line("parent", 100, 128);
    printf("t: parent: 64 %ld EBADF %d\n", g, e == EBADF);
    printf("t: done\n");
    fflush(stdout);
    for (;;)
        pause();
}
