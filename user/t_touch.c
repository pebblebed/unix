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
 * is loaded on each CPU that has run one of its threads: SPIN threads
 * spin for a while first, which since placement at creation (PLAN.md,
 * sp2) is every CPU. How many it was is measured, printed and not
 * judged: where threads run is user/t_spread_c.c's to judge, and no
 * count below needs more than one CPU, since the count has the runs
 * of the CPU that asks for a flush among it. What is judged is that
 * the count counts (the control): C pages read and then written are
 * C copy-on-write breaks, each a shootdown of the space's set, so the
 * flush handler ran between C times (the set one CPU) and CPUS * C
 * (all of them). A count that stayed at zero whatever was done would
 * pass every step after. The spinners stop, the set stays, and then:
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
 * (and the few of the four threads' own stacks). That it was a race
 * is helped (the racers spin until one of them has seen all the
 * others move within a few hundred turns of its own spin, which is
 * all four on CPUs then,
 * or for WAIT_TICKS where there are fewer CPUs than racers; nothing
 * else of the process spins beside them) and is measured too: a racer that finds the last racer to pass was
 * another counts a turn. Threads sharing one CPU change turns when a
 * slice ends or one blocks, a few times a tick; threads on two CPUs
 * at once change at nearly every page. A making was a race when its
 * turns are TURNS at least and more than PER_TICK for each tick it
 * took. Up to RACES makings, each on a fresh range and every one
 * judged whole, until one was a race; none a race is a failure, of
 * the test to test and not of the kernel's first touch, and the last
 * line says which.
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
#define SPIN 4
#define CPUS 4
#define RACES 5                                      /* makings of the race, at most */
#define TURNS (N / 4)                                /* turns that make one a race, of 4 * N at most */
#define LOOK 256ul                                   /* a waiting racer's beats between looks */
#define WAIT_TICKS 20                                /* for the racers to let themselves go */
#define PER_TICK 16ul                                /* and more than this for each 10 ms it took */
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

static long now_ms(void)
{
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec * 1000 + ts.tv_nsec / 1000000;
}

static const struct timespec tick = { 0, 10000000L };
static char *race;
static volatile int go, finished, here;
static volatile unsigned long last, turns[CPUS], beat[CPUS];
static void *racer(void *arg)
{
    unsigned long me = (unsigned long)arg, mine = 0;
    unsigned long seen[CPUS] = { 0 };
    __atomic_fetch_add(&here, 1, __ATOMIC_SEQ_CST);
    /* Until let go, it counts its own beat, and every LOOK beats
     * looks at the others': when each of them has moved between two
     * looks, twice running (the first can be across a time this one
     * was off its CPU, the second is LOOK beats long), all four are
     * on CPUs now, and it lets all go. */
    int running = 0;
    for (unsigned long k = 1; !go; k++) {
        beat[me] = k;
        if (k % LOOK != 0)
            continue;
        int moved = 1;
        for (unsigned long t = 0; t < CPUS; t++) {
            unsigned long b = beat[t];
            if (t != me && b == seen[t])
                moved = 0;
            seen[t] = b;
        }
        running = moved ? running + 1 : 0;
        if (running == 2)
            go = 1;
    }
    for (unsigned long i = 0; i < N; i++) {
        race[i * PG + me] = (char)('a' + me);
        if (last != me + 1) {                        /* another racer passed since this one did */
            last = me + 1;
            mine++;
        }
    }
    turns[me] = mine;
    __atomic_fetch_add(&finished, 1, __ATOMIC_SEQ_CST);
    while (!stop)                                    /* its exit unmaps its stack: after the count; */
        nanosleep(&tick, 0);                         /* asleep, so its CPU is a racer's still at it */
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
    int zfd = open("/dev/zero", O_RDONLY);
    if (!wr || !rd || !pr || !un || !kr || zfd < 0)
        return 1;
    unsigned long sum = 0;
    struct count c;

    /* The control: the count counts, and how many CPUs the set has. */
    struct timespec ts = { 0, 50000000L };
    char *ctl = anon(C);
    if (!ctl)
        return 1;
    for (int i = 0; i < SPIN; i++)
        if (pthread_create(&th[i], NULL, spin, NULL) != 0)
            return 1;
    nanosleep(&ts, 0);
    for (unsigned long i = 0; i < C; i++)
        sum += (unsigned char)ctl[i * PG];
    was = now();
    for (unsigned long i = 0; i < C; i++)
        ctl[i * PG] = 1;
    c = now();
    unsigned long ran = c.w[2] - was.w[2];
    int counts = ran >= C && ran <= CPUS * C;
    stop = 1;
    for (int i = 0; i < SPIN; i++)
        pthread_join(th[i], NULL);
    stop = 0;
    munmap(ctl, C * PG);
    printf("t: touch control: %lu pages read, then written, %lu flushes, %lu a page; the count counts %d\n", C, ran,
           ran / C, counts);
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

    int raced = 1, apart = 0, makings = 0;
    while (raced && !apart && makings < RACES) {
        race = anon(N);
        if (!race)
            return 1;
        was = now();
        go = finished = here = 0;
        last = 0;
        memset((void *)beat, 0, sizeof beat);
        for (unsigned long i = 0; i < CPUS; i++)
            if (pthread_create(&th[i], NULL, racer, (void *)i) != 0)
                return 1;
        while (__atomic_load_n(&here, __ATOMIC_SEQ_CST) != CPUS)   /* each has run, where it was put; */
            nanosleep(&tick, 0);                                   /* asleep, so no racer waits for this */
        for (int k = 0; !go && k < WAIT_TICKS; k++)                /* they go when all four are on CPUs, */
            nanosleep(&tick, 0);
        long t0 = now_ms();
        go = 1;                                                    /* or, fewer CPUs than racers, now */
        while (__atomic_load_n(&finished, __ATOMIC_SEQ_CST) != CPUS)
            nanosleep(&tick, 0);
        unsigned long ticks = (unsigned long)(now_ms() - t0) / 10 + 1, sumturns = 0;
        int all = 1;
        for (unsigned long i = 0; i < N; i++)
            for (unsigned long t = 0; t < CPUS; t++)
                if (race[i * PG + t] != (char)('a' + t) || race[i * PG + CPUS] != 0)
                    all = 0;
        for (unsigned long t = 0; t < CPUS; t++)
            sumturns += turns[t];
        c = now();
        unsigned long took = c.w[0] - was.w[0];     /* the pages, and the racers' own stacks' few */
        int whole = all && took >= N && took <= N + 16 * CPUS && c.w[2] == was.w[2];
        apart = sumturns >= TURNS && sumturns > PER_TICK * ticks;
        raced = raced && whole;
        makings++;
        printf("t: touch four threads racing for N pages' first writes, making %d: writes %lu flushes %lu ok %d; "
               "%lu turns in %lu ticks, a race %d\n", makings, took, c.w[2] - was.w[2], whole, sumturns, ticks, apart);
        stop = 1;
        for (unsigned long i = 0; i < CPUS; i++)
            pthread_join(th[i], NULL);
        stop = 0;
        munmap(race, N * PG);
    }

    /* The control once more: the count still counts. */
    ctl = anon(C);
    if (!ctl)
        return 1;
    for (unsigned long i = 0; i < C; i++)
        sum += (unsigned char)ctl[i * PG];
    was = now();
    for (unsigned long i = 0; i < C; i++)
        ctl[i * PG] = 1;
    c = now();
    ran = c.w[2] - was.w[2];
    int still = ran >= C && ran <= CPUS * C && sum == 0;
    printf("t: touch control again: %lu flushes for %lu pages, %lu a page; the count still counts %d\n", ran, C,
           ran / C, still);
    counts = counts && still;

    printf("t: touch the count counts %d, and no first touch made a cross-call %d, the race whole %d and a race %d\n",
           counts, quiet, raced, apart);
    printf("t: done\n");
    for (;;)
        pause();
}
