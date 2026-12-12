/* Copyright 2026 Pebblebed Management Company, LLC. */
/* A boot test (test/boot/run.sh, the case "init=/bin/t_slice_c") of
 * the end of a slice (PEB-1137; scheduler/INVARIANTS.md,
 * "Preemption is bounded"): a thread is not run on a CPU where a
 * thread of a better level waits. Hosted C against musl 1.2.5, run
 * as init on this kernel with four CPUs; it needs no typed input.
 *
 * Who is of a worse level. A user thread is of level 1 and the boot
 * exercise's six busy kernel threads are of level 2 (boot/start.c),
 * and they are never long off a queue: with four user spinners, one
 * a CPU, every one of the six is queued beside a spinner. The
 * program asks for no level: this kernel has no call that sets one.
 *
 * The measure is the kernel's own and reads no clock of the host's:
 * /dev/null's MEM_GETSCHED (files/mem.h) gives the ticks since boot,
 * every CPU's together; those of them that found a thread of a
 * better level queued on the CPU than the level of the thread
 * running there; and those that found the running thread's slice
 * spent with only a worse level queued, so that it ran on. The
 * program reads the three before and after stretches of UNTIL ticks
 * in which four threads spin, as many stretches as bring WANT ticks
 * (MAKINGS at most). A tick the emulator's host kept from a CPU is
 * in none of the counts, so a loaded host makes a stretch shorter
 * in ticks and nothing else.
 *
 * Two facts. The control: the stretch was the one asked about, the
 * ticks came and at a tenth of them or more a thread ran on past
 * its slice over a worse level (a kernel that gives the CPU away at
 * a slice's end has none: before the fix the count did not exist).
 * The fact judged, which means something only beside the control:
 * a better level waited at a tenth of the ticks or fewer. Measured
 * on four CPUs under TCG, 40 boots each (2026-12-02): 17 to 32 of
 * every hundred ticks before the fix, 2.5 to 3.3 after, and 33 to
 * 65 of every hundred kept past a slice. What is left is
 * the pass a wake enters, which still picks before the thread it
 * takes the CPU from is queued (pull by level, PEB-726); the next
 * tick mends each.
 *
 * Shown beside it and not judged: the slots of each stretch's window
 * (ticks FROM to UNTIL, t_spread_c.c's measure, which does read the
 * clock) that each spinner had a CPU for.
 *
 * The reference kernel has no such request, and the program says so
 * and ends: it is no differential test. */
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <fcntl.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ioctl.h>
#include <time.h>
#include <unistd.h>

#define N 4                      /* spinners, and the CPUs asked of the harness */
#define TICK_MS 10
#define FROM 10                  /* the window shown, in ticks from a stretch's start */
#define UNTIL 100                /* a stretch, in ticks */
#define MAKINGS 10               /* stretches, at most */
#define WANT 1000ul              /* ticks, every CPU's together, that are enough */
#define TURN (1u << 10)          /* iterations between two reads of the clock */
#define MEM_GETSCHED 0x89fa      /* files/mem.h */
#define MEM_SCHED_WORDS 4

struct count { unsigned long w[MEM_SCHED_WORDS]; };
static int fd = -1;

static struct count counts(void)
{
    struct count c;
    memset(&c, 0, sizeof c);
    ioctl(fd, MEM_GETSCHED, c.w);
    return c;
}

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

struct targ { long t0; int had; };

/* Spin from t0 to the window's end; the slots of the window it had a
 * CPU for. */
static void *spin(void *p)
{
    struct targ *a = p;
    static _Thread_local uint32_t turns[UNTIL];
    volatile uint64_t n = 0;
    memset(turns, 0, sizeof turns);
    for (;;) {
        for (unsigned k = 0; k < TURN; k++)
            n = n + 1;
        long slot = (now_ms() - a->t0) / TICK_MS;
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
    a->had = 0;
    for (int s = FROM; s < UNTIL; s++)
        a->had += turns[s] != 0 && 4 * (uint64_t)turns[s] >= 3 * (uint64_t)usual;
    return NULL;
}

/* One stretch: four spinners made, spun and joined; 0 if one could
 * not be made. */
static int making(void)
{
    pthread_t th[N];
    static struct targ a[N];
    int made = 0;
    memset(a, 0, sizeof a);
    long t0 = now_ms();
    for (int i = 0; i < N; i++) {
        a[i].t0 = t0;
        if (pthread_create(&th[i], NULL, spin, &a[i]) != 0)
            break;
        made++;
    }
    for (int i = 0; i < made; i++)
        pthread_join(th[i], NULL);
    printf("r: spinners had a cpu for %d %d %d %d of %d slots\n", a[0].had, a[1].had, a[2].had, a[3].had,
           UNTIL - FROM);
    fflush(stdout);
    return made == N;
}

int main(void)
{
    struct count probe;
    int made = 1;
    printf("t: ready\n");
    fflush(stdout);
    fd = open("/dev/null", O_RDWR);
    if (fd < 0 || ioctl(fd, MEM_GETSCHED, probe.w) != 0) {
        printf("t: slice no MEM_GETSCHED on this kernel\n");
    } else {
        struct count c0 = counts(), c1 = c0;
        int k = 0;
        while (k < MAKINGS && made && c1.w[0] - c0.w[0] < WANT) {
            made = making();
            c1 = counts();
            k++;
        }
        unsigned long ticks = c1.w[0] - c0.w[0], below = c1.w[1] - c0.w[1], kept = c1.w[2] - c0.w[2];
        unsigned long worse = c1.w[3] - c0.w[3];
        printf("r: %d stretches, ticks %lu, a better level waiting at %lu, kept past a slice at %lu, "
               "passes that gave a cpu to a worse level %lu\n", k, ticks, below, kept, worse);
        printf("t: slice four spinners made each time: %d\n", made);
        printf("t: slice the control, %lu ticks came and a tenth were kept past a slice: %d\n", WANT,
               ticks >= WANT && 10 * kept >= ticks);
        printf("t: slice a better level waited at a tenth of the ticks or fewer: %d\n", 10 * below <= ticks);
        printf("t: slice no pass gave a cpu to a worse level than the thread it took it from: %d\n",
               worse == 0);
    }
    printf("t: done\n");
    fflush(stdout);
    for (;;)
        pause();
}
