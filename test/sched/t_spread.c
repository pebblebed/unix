/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The placement probe of PLAN.md's sp1 (doc/sched-survey.md), out of
 * the gate: nothing in test/boot or test/diff names it. Run as init
 * on either kernel by test/sched/run.sh. Every spinner counts and
 * checks the clock each SPIN_CHECK iterations; at 10, 100 and 1000
 * ticks (T = 10 ms) after its phase's start it notes its count, so a
 * spinner that was off its CPU at a mark notes what it had there.
 * CPUs occupied in a window = the counts' sum over the window / (the
 * solo rate times the window): 4.0 is every CPU of four. Lines:
 *   t: phase NAME            the start of a phase (the sampler's mark)
 *   t: sp NAME I 0xADDR      a spinner's stack, for the sampler
 *   r: NAME N W occ X.XX min A max B idle Z cpus C
 *   d: NAME N W I COUNT       spinner I's count in the window
 * per window W (10, 100, 1000): occ the CPUs occupied, A and B the
 * least and most a spinner got as a share of solo, Z the spinners
 * with no count in the window, C the CPUs sched_getcpu saw (Linux;
 * -1 where the call is refused). */
#include <errno.h>
#include <pthread.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>
#include <alloca.h>

#define TICK_MS 10
#define SPIN_CHECK (1u << 14)
#define NMARK 3
#define MAXN 16
static const long mark_ticks[NMARK] = { 10, 100, 1000 };

static long now_ms(void)
{
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec * 1000 + ts.tv_nsec / 1000000;
}

static int cpu_now(void)
{
    int c = sched_getcpu();
    return c < 0 ? -1 : c;
}

struct spinner {
    long t0;                         /* the phase's start, ms */
    uint64_t at[NMARK];              /* the count at each mark */
    uint64_t cpus[NMARK];            /* CPUs seen in each window, a mask */
    int refused;
    char pad[64];
};

static struct spinner sp[MAXN];

static void spin(struct spinner *s, const char *name, int i, long until_ticks)
{
    volatile uint64_t n = 0;
    int m = 0;
    int refused = 0;
    printf("t: sp %s %d %p\n", name, i, (void *)&n);
    fflush(stdout);
    while (m < NMARK && mark_ticks[m] <= until_ticks) {
        for (unsigned k = 0; k < SPIN_CHECK; k++)
            n = n + 1;
        if (!refused) {
            int c = cpu_now();
            if (c < 0)
                refused = 1;
            else
                s->cpus[m] |= 1ull << (c & 63);
        }
        long t = now_ms() - s->t0;
        while (m < NMARK && t >= mark_ticks[m] * TICK_MS) {
            s->at[m] = n;
            m++;
        }
    }
    s->refused = refused;
}

struct targ { int i; const char *name; long until; };

static void *thread_main(void *p)
{
    struct targ *a = p;
    spin(&sp[a->i], a->name, a->i, a->until);
    return NULL;
}

static double solo_rate;            /* counts per ms, one spinner alone */

static void report(const char *name, int n, long until)
{
    for (int m = 0; m < NMARK && mark_ticks[m] <= until; m++) {
        long w0 = m == 0 ? 0 : mark_ticks[m - 1], w1 = mark_ticks[m];
        double len = (double)(w1 - w0) * TICK_MS, sum = 0, lo = 1e18, hi = 0;
        int idle = 0;
        uint64_t mask = 0;
        int refused = 0;
        for (int i = 0; i < n; i++) {
            uint64_t d = sp[i].at[m] - (m == 0 ? 0 : sp[i].at[m - 1]);
            double share = d / (solo_rate * len);
            sum += d;
            if (share < lo) lo = share;
            if (share > hi) hi = share;
            if (d == 0) idle++;
            printf("d: %s %d %ld %d %llu\n", name, n, w1, i, (unsigned long long)d);
            mask |= sp[i].cpus[m];
            refused |= sp[i].refused;
        }
        printf("r: %s %d %ld occ %.2f min %.2f max %.2f idle %d cpus %d\n", name, n, w1,
               sum / (solo_rate * len), lo, hi, idle, refused ? -1 : __builtin_popcountll(mask));
    }
    fflush(stdout);
}

static void phase(const char *name)
{
    printf("t: phase %s\n", name);
    fflush(stdout);
}

static void threads(int n, long until)
{
    pthread_t th[MAXN];
    struct targ a[MAXN];
    char name[32];
    snprintf(name, sizeof name, "threads%d", n);
    phase(name);
    memset(sp, 0, sizeof sp);
    long t0 = now_ms();
    for (int i = 0; i < n; i++) {
        sp[i].t0 = t0;
        a[i] = (struct targ){ i, "thr", until };
        pthread_create(&th[i], NULL, thread_main, &a[i]);
    }
    for (int i = 0; i < n; i++)
        pthread_join(th[i], NULL);
    report("threads", n, until);
}

static void procs(int n, long until)
{
    int fd[MAXN][2];
    pid_t pid[MAXN];
    char name[32];
    snprintf(name, sizeof name, "procs%d", n);
    phase(name);
    memset(sp, 0, sizeof sp);
    long t0 = now_ms();
    for (int i = 0; i < n; i++) {
        pipe(fd[i]);
        sp[i].t0 = t0;
        pid[i] = fork();
        if (pid[i] < 0) {
            printf("r: fork %d of %d refused errno %d\n", i, n, errno);
            fflush(stdout);
            close(fd[i][1]);
            continue;
        }
        if (pid[i] == 0) {
            close(fd[i][0]);
            volatile char *gap = alloca(512 + 512 * (size_t)i);   /* a stack of its own depth */
            gap[0] = 0;
            spin(&sp[i], "proc", i, until);
            ssize_t w = write(fd[i][1], &sp[i], sizeof sp[i]);
            _exit(w == (ssize_t)sizeof sp[i] ? 0 : 1);
        }
        close(fd[i][1]);
    }
    for (int i = 0; i < n; i++) {
        size_t got = 0;
        while (got < sizeof sp[i]) {
            ssize_t r = read(fd[i][0], (char *)&sp[i] + got, sizeof sp[i] - got);
            if (r <= 0)
                break;
            got += (size_t)r;
        }
        close(fd[i][0]);
        if (pid[i] > 0)
            waitpid(pid[i], NULL, 0);
    }
    report("procs", n, until);
}

/* A producer and a consumer on a pipe: bytes moved in 1000 ticks, and
 * the CPUs each saw (Linux). */
static void pipepair(void)
{
    int fd[2], back[2];
    phase("pipe");
    pipe(fd);
    pipe(back);
    long t0 = now_ms();
    pid_t c = fork();
    if (c == 0) {
        static char buf[4096];
        uint64_t got = 0, mask = 0;
        close(fd[1]);
        printf("t: sp consumer 0 %p\n", (void *)&got);
        fflush(stdout);
        for (;;) {
            ssize_t r = read(fd[0], buf, sizeof buf);
            if (r <= 0)
                break;
            got += (uint64_t)r;
            int cpu = cpu_now();
            if (cpu >= 0)
                mask |= 1ull << cpu;
        }
        uint64_t out[2] = { got, mask };
        write(back[1], out, sizeof out);
        _exit(0);
    }
    close(fd[0]);
    static char buf[4096];
    uint64_t put = 0, mask = 0;
    printf("t: sp producer 0 %p\n", (void *)&put);
    fflush(stdout);
    while (now_ms() - t0 < 1000 * TICK_MS) {
        for (int k = 0; k < 16; k++) {
            ssize_t w = write(fd[1], buf, sizeof buf);
            if (w > 0)
                put += (uint64_t)w;
        }
        int cpu = cpu_now();
        if (cpu >= 0)
            mask |= 1ull << cpu;
    }
    close(fd[1]);
    uint64_t in[2] = { 0, 0 };
    read(back[0], in, sizeof in);
    waitpid(c, NULL, 0);
    long ms = now_ms() - t0;
    printf("r: pipe bytes %llu got %llu ms %ld kb_per_tick %.1f prodcpus %d conscpus %d\n",
           (unsigned long long)put, (unsigned long long)in[0], ms,
           (double)in[0] / 1024.0 / ((double)ms / TICK_MS),
           mask ? __builtin_popcountll(mask) : -1, in[1] ? __builtin_popcountll(in[1]) : -1);
    fflush(stdout);
}

int main(int argc, char **argv)
{
    (void)argc; (void)argv;
    long until = 1000;
    printf("t: ready\n");
    fflush(stdout);
    /* the solo rate: one spinner alone for 100 ticks */
    phase("solo");
    memset(sp, 0, sizeof sp);
    sp[0].t0 = now_ms();
    spin(&sp[0], "solo", 0, 100);
    solo_rate = (double)sp[0].at[1] / (100.0 * TICK_MS);
    printf("r: solo rate %.1f per ms first10 %.2f\n", solo_rate,
           (double)sp[0].at[0] / (solo_rate * 10 * TICK_MS));
    static const int ns[] = { 2, 4, 8, 16 };
    for (unsigned k = 0; k < sizeof ns / sizeof ns[0]; k++)
        threads(ns[k], until);
    for (unsigned k = 0; k < sizeof ns / sizeof ns[0]; k++)
        procs(ns[k], until);
    pipepair();
    phase("done");
    printf("t: done\n");
    fflush(stdout);
    for (;;)
        pause();
}
