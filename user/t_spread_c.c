/* Copyright 2026 Pebblebed Management Company, LLC. */
/* A differential test (test/diff/run.sh) of placement at creation
 * (PLAN.md, sp2; doc/sched-survey.md, 2.1 and (B)): four compute-bound
 * threads made one after another, and then four forked processes,
 * are on four CPUs at once soon after they are made. Hosted C against
 * musl 1.2.5, run as init on the reference kernel and on this one
 * with four CPUs (the harness's -smp 4); it needs no typed input.
 *
 * The measure reads no rate and compares none, so it is the same
 * under an emulator of any speed. Time from a phase's start is cut
 * into slots of one tick (T = 10 ms, the resolution of this kernel's
 * clock). A spinner counts its own turns of a short loop in each
 * slot. A slot in which it made at least three quarters of its usual
 * count (the median of its slots that have any) is a slot it had a
 * CPU for. The window is ticks 10 to 100: a kernel may take the first
 * ten to spread them (Linux's balance does; the survey's 2.1).
 *
 * The fact asked is that in ENOUGH slots of the window all four had
 * a CPU at once. Two spinners that share a CPU by timeslices never
 * both have one in a slot, so a kernel that leaves two of the four
 * on one CPU has no such slot, however the others fare. The survey's
 * measure, the CPUs occupied (the spinners' slots summed over the
 * window's), is printed and not judged: on this kernel a spinner
 * alone on its CPU still gives the CPU up at the end of each slice
 * to a boot exercise's busy thread of a worse level queued there,
 * for a tick or two (scheduler/loop.c picks before the outgoing
 * thread is queued again), which takes a fifth to a third of its
 * slots and has nothing to do with where it was made.
 *
 * Each fact is asked of up to TRIES makings, and is yes when one of
 * them has it. One making is not enough to ask of this kernel yet:
 * placement at creation puts the four on four CPUs, but a CPU that is
 * idle for an instant may steal one before its own CPU runs it, a
 * later one is then placed beside it, and nothing moves a thread off
 * a CPU where two of a level take turns while another CPU runs a
 * worse level (the survey's sp4, pull by level). Measured on four
 * CPUs under TCG, 40 boots each (2026-12-01): a making had it in 40
 * of 40 for threads and 38 of 40 for processes on this kernel, in 40
 * of 40 for both on the reference kernel, and in none of 80 on this
 * kernel before sp2, where all-four-at-once slots were 0 in every
 * making. With sp4 the fact is one making's.
 *
 * A process reports its slots down a pipe. One "t: " line per fact,
 * a yes or no both kernels must give; the "r: " lines have the
 * numbers and are not compared. */
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

#define N 4                      /* spinners, and the CPUs asked of the harness */
#define TICK_MS 10
#define FROM 10                  /* the window, in ticks from the phase's start */
#define UNTIL 100
#define TRIES 5                  /* makings a fact is asked of */
#define ENOUGH 9                 /* slots of the window with all four on a CPU: a tenth */
#define TURN (1u << 10)          /* iterations between two reads of the clock */

static long now_ms(void)
{
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec * 1000 + ts.tv_nsec / 1000000;
}

static int by_count(const void *a, const void *b)
{
    uint32_t x = *(const uint32_t *)a, y = *(const uint32_t *)b;
    return x < y ? -1 : x > y;
}

/* Spin from t0 to the window's end; on[s] is 1 for each slot s of the
 * window it had a CPU for. */
static void spin(long t0, uint8_t *on)
{
    static _Thread_local uint32_t turns[UNTIL];
    volatile uint64_t n = 0;
    memset(turns, 0, sizeof turns);
    for (;;) {
        for (unsigned k = 0; k < TURN; k++)
            n = n + 1;
        long slot = (now_ms() - t0) / TICK_MS;
        if (slot >= UNTIL)
            break;
        if (slot >= 0)
            turns[slot]++;
    }
    uint32_t some[UNTIL - FROM];
    int m = 0;
    for (int s = FROM; s < UNTIL; s++)
        if (turns[s] != 0)
            some[m++] = turns[s];
    qsort(some, (size_t)m, sizeof some[0], by_count);
    uint32_t usual = m != 0 ? some[m / 2] : 1;
    for (int s = FROM; s < UNTIL; s++)
        on[s - FROM] = turns[s] != 0 && 4 * (uint64_t)turns[s] >= 3 * (uint64_t)usual;
}

struct targ { long t0; uint8_t on[UNTIL - FROM]; };

static void *thread_main(void *p)
{
    struct targ *a = p;
    spin(a->t0, a->on);
    return NULL;
}

/* The slots of the window in which all four had a CPU. */
static int report(const char *what, struct targ *a)
{
    int had[N] = { 0 }, sum = 0, all = 0;
    for (int s = 0; s < UNTIL - FROM; s++) {
        int k = 0;
        for (int i = 0; i < N; i++) {
            had[i] += a[i].on[s];
            k += a[i].on[s];
        }
        sum += k;
        all += k == N;
    }
    printf("r: %s had a cpu for %d %d %d %d of %d slots, occupied %.2f, all four at once in %d\n", what,
           had[0], had[1], had[2], had[3], UNTIL - FROM, (double)sum / (UNTIL - FROM), all);
    fflush(stdout);
    return all;
}

static int threads(void)
{
    pthread_t th[N];
    static struct targ a[N];
    int made = 1;
    memset(a, 0, sizeof a);
    long t0 = now_ms();
    for (int i = 0; i < N; i++) {
        a[i].t0 = t0;
        if (pthread_create(&th[i], NULL, thread_main, &a[i]) != 0)
            made = 0;
    }
    for (int i = 0; i < N && made; i++)
        pthread_join(th[i], NULL);
    return made ? report("threads", a) : -1;
}

static int procs(void)
{
    pid_t pid[N];
    int fd[N][2];
    static struct targ a[N];
    int made = 1;
    memset(a, 0, sizeof a);
    fflush(stdout);
    for (int i = 0; i < N; i++)
        if (pipe(fd[i]) != 0)
            made = 0;
    long t0 = now_ms();
    for (int i = 0; i < N && made; i++) {
        pid[i] = fork();
        if (pid[i] == 0) {
            spin(t0, a[i].on);
            ssize_t w = write(fd[i][1], a[i].on, sizeof a[i].on);
            _exit(w == (ssize_t)sizeof a[i].on ? 0 : 1);
        }
        if (pid[i] < 0)
            made = 0;
    }
    for (int i = 0; i < N && made; i++) {
        size_t got = 0;
        close(fd[i][1]);
        while (got < sizeof a[i].on) {
            ssize_t r = read(fd[i][0], a[i].on + got, sizeof a[i].on - got);
            if (r <= 0)
                break;
            got += (size_t)r;
        }
        if (got != sizeof a[i].on)
            memset(a[i].on, 0, sizeof a[i].on);
        close(fd[i][0]);
        waitpid(pid[i], NULL, 0);
    }
    return made ? report("processes", a) : -1;
}

/* One fact: up to TRIES makings, until one has all four at once in
 * ENOUGH slots. A making that could not be made ends it. */
static void ask(const char *what, int (*making)(void))
{
    int all = 0, made = 1;
    for (int k = 0; k < TRIES && made && all < ENOUGH; k++) {
        all = making();
        made = all >= 0;
    }
    printf("t: four %s made: %d\n", what, made);
    printf("t: four spinning %s on four cpus at once, ticks %d to %d, in one making of %d: %s\n", what,
           FROM, UNTIL, TRIES, all >= ENOUGH ? "yes" : "no");
    fflush(stdout);
}

int main(void)
{
    printf("t: ready\n");
    fflush(stdout);
    ask("threads", threads);
    ask("processes", procs);
    printf("t: done\n");
    fflush(stdout);
    for (;;)
        pause();
}
