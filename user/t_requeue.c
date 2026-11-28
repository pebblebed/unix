/* Copyright 2026 Pebblebed Management Company, LLC. */
/* FUTEX_REQUEUE from every CPU at once, under ticks and wakes (PLAN.md,
 * G8p, Part 2, the depth assertion). The requeue is the one path that
 * holds two sleep-queue locks; the lock-order check panics when a
 * run-queue lock is taken above one core lock (concurrency/lockorder.c,
 * RQ_UNDER). So this is the load under which a pass that began inside
 * a requeue would show: waiters with short timeouts on NWORDS words
 * (their callouts kick them from the timer thread, under ticks),
 * movers that wake one and move the rest between two words in both
 * index orders, wakers, and yields. It runs as init on either kernel
 * (test/diff/run.sh build/kernel.bin t_requeue; not in the gate's
 * list) and prints one "t: " line both agree on; the counts, which are
 * the machine's, go on a "note: " line. A panic fails it. A mover's
 * two words always differ: a requeue of a word to itself takes one
 * lock, and on this kernel counts a waiter once a trip (PEB-1127;
 * PLAN.md, G8p, Part 2, F6), which would spend the six seconds there. */
#include <errno.h>
#include <limits.h>
#include <pthread.h>
#include <sched.h>
#include <stdio.h>
#include <time.h>
#include <sys/syscall.h>
#include <unistd.h>

#define NWORDS 16
#define NWAIT 12
#define NMOVE 4
#define NWAKE 2
#define SECONDS 6

/* A page apart, so the words fall on several sleep queues. */
static struct { int w; char pad[4096 - sizeof(int)]; } word[NWORDS];
static volatile int stop;
static long waits[NWAIT], moves[NMOVE], moved[NMOVE], wakes[NWAKE];

static long futex(int *u, long op, long v, long a3, int *u2)
{
    return syscall(SYS_futex, (long)u, op, v, a3, (long)u2, 0L);
}

static void *waiter(void *arg)
{
    long me_ = (long)arg;
    unsigned x = (unsigned)me_ * 2654435761u + 1;
    while (!stop) {
        x = x * 1103515245u + 12345u;
        struct timespec to = { 0, 200000L + (x >> 16) % 3000000L };
        futex(&word[(x >> 8) % NWORDS].w, 0 /* FUTEX_WAIT */, 0, (long)&to, NULL);
        waits[me_]++;
    }
    return NULL;
}

static void *mover(void *arg)
{
    long me_ = (long)arg;
    unsigned x = (unsigned)me_ * 40503u + 7;
    while (!stop) {
        x = x * 1103515245u + 12345u;
        int i = (x >> 8) % NWORDS, j = (i + 1 + (x >> 16) % (NWORDS - 1)) % NWORDS;
        long r = futex(&word[i].w, 3 /* FUTEX_REQUEUE */, 1, INT_MAX, &word[j].w);
        if (r > 0)
            moved[me_] += r;
        moves[me_]++;
        if ((x >> 24) % 8 == 0)
            sched_yield();
    }
    return NULL;
}

static void *waker(void *arg)
{
    long me_ = (long)arg;
    unsigned x = (unsigned)me_ * 69069u + 3;
    while (!stop) {
        x = x * 1103515245u + 12345u;
        futex(&word[(x >> 8) % NWORDS].w, 1 /* FUTEX_WAKE */, 2, 0, NULL);
        wakes[me_]++;
        if ((x >> 20) % 4 == 0)
            usleep(100);
    }
    return NULL;
}

int main(void)
{
    pthread_t tw[NWAIT], tm[NMOVE], tk[NWAKE];
    int bad = 0;
    for (long i = 0; i < NWAIT; i++)
        bad |= pthread_create(&tw[i], NULL, waiter, (void *)i);
    for (long i = 0; i < NMOVE; i++)
        bad |= pthread_create(&tm[i], NULL, mover, (void *)i);
    for (long i = 0; i < NWAKE; i++)
        bad |= pthread_create(&tk[i], NULL, waker, (void *)i);
    sleep(SECONDS);
    stop = 1;
    for (int i = 0; i < NWORDS; i++)
        futex(&word[i].w, 1, INT_MAX, 0, NULL);
    for (int i = 0; i < NMOVE; i++)
        pthread_join(tm[i], NULL);
    for (int i = 0; i < NWAKE; i++)
        pthread_join(tk[i], NULL);
    for (int i = 0; i < NWAIT; i++)
        pthread_join(tw[i], NULL);               /* a waiter still asleep ends by its timeout */
    long w = 0, m = 0, mv = 0, k = 0;
    for (int i = 0; i < NWAIT; i++)
        w += waits[i];
    for (int i = 0; i < NMOVE; i++)
        m += moves[i], mv += moved[i];
    for (int i = 0; i < NWAKE; i++)
        k += wakes[i];
    printf("note: requeue stress: %ld requeues counting %ld waiters, %ld waits ended, %ld wakes\n",
           m, mv, w, k);
    printf("t: requeue stress %s\n", !bad && m > 0 && w > 0 && k > 0 ? "ran" : "did not run");
    printf("t: done\n");
    fflush(stdout);
    for (;;)
        sleep(1);
}
