/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The first touch of private anonymous memory makes no cross-call
 * (PLAN.md, m5b): a count on this kernel, not a differential test.
 * Hosted C against musl 1.2.5, run as init (init=/bin/t_touch) by
 * test/boot/run.sh on four CPUs.
 *
 * The counts are the kernel's own, /dev/null's MEM_GETTOUCH
 * (files/mem.h): the untouched pages a first write gave a frame, those
 * a first read gave the zero frame, and the runs of the cross-call's
 * flush handler for a user half, every CPU's together. The reference
 * kernel has no such request.
 *
 * A CPU keeps the last user space it loaded, so the process's space
 * is loaded on every CPU once each has run one of its threads:
 * batches of SPIN threads spin until that is so. That it is, is measured and
 * not assumed: C pages read and then written are C copy-on-write
 * breaks, each a shootdown of the space's set, and when the flush
 * handler has run exactly 4 * C times for a batch the set was all
 * four CPUs for every one of them (the control; batches are made
 * until one shows it, ROUNDS at most). The spinners stop, the set
 * stays, and then:
 *   N first writes to untouched pages: N frames, no flush run;
 *   N first reads of untouched pages: N zero-frame mappings, none;
 *   an mprotect of N untouched pages to read-only and back: none;
 *   a munmap of N untouched pages: none for the pages; for the page
 *     tables the unmap emptied and gave back, one cross-call at most
 *     (PLAN.md, m3b: N pages are within SPACE_RUN_MAX tables), a
 *     run on each CPU;
 *   N first touches by the kernel (read(2) into untouched pages, a
 *     page a call): N frames, none.
 * Last, four threads write their own byte of every page of one fresh
 * range at once, racing for each page's first touch: every byte of
 * every thread is there after, and the frames given are the pages
 * (and the few of the four threads' own stacks).
 * A line a step, "t: touch ..."; "t: done" last. */
#include <fcntl.h>
#include <pthread.h>
#include <stdio.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/mman.h>
#include <time.h>
#include <unistd.h>

#define PG 4096ul
#define N 1024ul
#define C 64ul
#define ROUNDS 100
#define SPIN 4
#define CPUS 4
#define MEM_GETTOUCH 0x89f9                          /* files/mem.h */
#define MEM_TOUCH_WORDS 3

struct count { unsigned long w[MEM_TOUCH_WORDS]; };
static int fd = -1;

static struct count now(void)
{
    struct count c;
    memset(&c, 0, sizeof c);
    ioctl(fd, MEM_GETTOUCH, c.w);
    return c;
}

static struct count was;
/* What a step took: first writes, first reads, flush runs. */
static void step(const char *what, int ok)
{
    struct count c = now();
    printf("t: touch %s: writes %lu reads %lu flushes %lu ok %d\n", what, c.w[0] - was.w[0], c.w[1] - was.w[1],
           c.w[2] - was.w[2], ok);
    was = now();
}

static char *anon(unsigned long pages)
{
    void *r = mmap(0, pages * PG, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    return r == MAP_FAILED ? NULL : r;
}

static volatile int stop;
static void *spin(void *arg)
{
    (void)arg;
    while (!stop)
        ;
    return NULL;
}

static char *race;
static volatile int go, finished;
static void *racer(void *arg)
{
    unsigned long me = (unsigned long)arg;
    while (!go)
        ;
    for (unsigned long i = 0; i < N; i++)
        race[i * PG + me] = (char)('a' + me);
    __atomic_fetch_add(&finished, 1, __ATOMIC_SEQ_CST);
    while (!stop)                                    /* its exit unmaps its stack: after the count */
        ;
    return NULL;
}

int main(void)
{
    setvbuf(stdout, NULL, _IONBF, 0);
    fd = open("/dev/null", O_RDWR);
    struct count probe;
    if (fd < 0 || ioctl(fd, MEM_GETTOUCH, probe.w) != 0) {
        printf("t: touch no MEM_GETTOUCH on this kernel\n");
        return 1;
    }
    pthread_t th[SPIN];

    char *wr = anon(N), *rd = anon(N), *pr = anon(N), *un = anon(N), *kr = anon(N);
    race = anon(N);
    int zfd = open("/dev/zero", O_RDONLY);
    if (!wr || !rd || !pr || !un || !kr || !race || zfd < 0)
        return 1;
    unsigned long sum = 0;
    struct count c;

    /* The control, until a batch's every shootdown reached four CPUs. */
    int everywhere = 0, rounds = 0;
    struct timespec ts = { 0, 50000000L };
    while (!everywhere && rounds < ROUNDS) {
        char *ctl = anon(C);
        if (!ctl)
            return 1;
        for (int i = 0; i < SPIN; i++)               /* new threads each batch: where they start
                                                        is the scheduler's choice, and differs */
            if (pthread_create(&th[i], NULL, spin, NULL) != 0)
                return 1;
        nanosleep(&ts, 0);
        for (unsigned long i = 0; i < C; i++)
            sum += (unsigned char)ctl[i * PG];
        was = now();
        for (unsigned long i = 0; i < C; i++)
            ctl[i * PG] = 1;
        c = now();
        everywhere = c.w[2] - was.w[2] == CPUS * C;
        rounds++;
        stop = 1;
        for (int i = 0; i < SPIN; i++)
            pthread_join(th[i], NULL);
        stop = 0;
        munmap(ctl, C * PG);
    }
    printf("t: touch control: %lu pages read, then written, %lu flushes; batch %d; on every cpu %d\n", C,
           c.w[2] - was.w[2], rounds, everywhere);
    nanosleep(&ts, 0);
    was = now();

    for (unsigned long i = 0; i < N; i++)
        wr[i * PG] = 2;
    c = now();
    int quiet = c.w[2] == was.w[2] && c.w[0] - was.w[0] == N;
    step("N first writes", quiet);

    for (unsigned long i = 0; i < N; i++)
        sum += (unsigned char)rd[i * PG];
    c = now();
    quiet = quiet && c.w[2] == was.w[2] && c.w[1] - was.w[1] == N && sum == 0;
    step("N first reads", c.w[2] == was.w[2]);

    int r = mprotect(pr, N * PG, PROT_READ) | mprotect(pr, N * PG, PROT_READ | PROT_WRITE);
    c = now();
    quiet = quiet && c.w[2] == was.w[2] && r == 0;
    step("N untouched pages read-only and back", c.w[2] == was.w[2] && r == 0);

    r = munmap(un, N * PG);
    c = now();
    quiet = quiet && c.w[2] - was.w[2] <= CPUS && r == 0;   /* its emptied tables: one cross-call at most */
    step("N untouched pages unmapped", c.w[2] - was.w[2] <= CPUS && r == 0);

    long got = 0;
    for (unsigned long i = 0; i < N; i++)
        got += read(zfd, kr + i * PG + 7, 16);
    c = now();
    quiet = quiet && c.w[2] == was.w[2] && c.w[0] - was.w[0] == N && got == 16 * (long)N;
    step("N first touches by the kernel's write", c.w[2] == was.w[2]);

    for (unsigned long i = 0; i < CPUS; i++)
        if (pthread_create(&th[i], NULL, racer, (void *)i) != 0)
            return 1;
    go = 1;
    while (__atomic_load_n(&finished, __ATOMIC_SEQ_CST) != CPUS)
        ;
    int all = 1;
    for (unsigned long i = 0; i < N; i++)
        for (unsigned long t = 0; t < CPUS; t++)
            if (race[i * PG + t] != (char)('a' + t) || race[i * PG + CPUS] != 0)
                all = 0;
    c = now();
    unsigned long took = c.w[0] - was.w[0];         /* the pages, and the racers' own stacks' few */
    int raced = all && took >= N && took <= N + 16 * CPUS && c.w[2] == was.w[2];
    step("four threads racing for N pages' first writes", raced);
    stop = 1;
    for (unsigned long i = 0; i < CPUS; i++)
        pthread_join(th[i], NULL);

    /* The control once more: the set is still every CPU. */
    char *ctl = anon(C);
    if (!ctl)
        return 1;
    for (unsigned long i = 0; i < C; i++)
        sum += (unsigned char)ctl[i * PG];
    was = now();
    for (unsigned long i = 0; i < C; i++)
        ctl[i * PG] = 1;
    c = now();
    int still = c.w[2] - was.w[2] == CPUS * C && sum == 0;
    printf("t: touch control again: %lu flushes for %lu pages; still on every cpu %d\n", c.w[2] - was.w[2], C, still);
    everywhere = everywhere && still;

    printf("t: touch the space was on every cpu %d, and no first touch made a cross-call %d, the race whole %d\n",
           everywhere, quiet, raced);
    printf("t: done\n");
    for (;;)
        pause();
}
