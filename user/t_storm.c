/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Many threads exiting at once, again and again (PLAN.md, X12d), for
 * the differential harness (test/diff). thread_exit pushes its record
 * on the zombie list by one exchange and stores the record's link
 * after it (threads/thread_life.c); the reaper takes the list whole
 * and recycles each record once its thread is published BLOCKED. This
 * program makes the pushes meet: MANY threads yield in a loop, so
 * that they are runnable and the four CPUs share them out, until one
 * store tells them all to exit; whichever run then exit at once, and
 * each CPU's next thread exits as soon as it runs. Then all are
 * joined, and the round is made again. (Threads asleep on a futex
 * and woken together all wake on the waker's CPU, and exit there one
 * after another.)
 * The threads are made by clone and end by exit, both called bare:
 * a pthread's exit takes musl's lock on its list of threads, which
 * the kernel releases as the thread dies, so pthreads exit one at a
 * time and their pushes never meet. A thread here runs a dozen
 * instructions of this file's own, on a stack it does not use.
 *
 * What is checked is the kernel's own count (/dev/null's
 * MEM_GETFRAMES, files/mem.h), which the reference kernel does not
 * have (ENOTTY), so there each line is printed as true:
 *   - every round made MANY threads and joined them (both kernels);
 *   - "reaped": the count of live threads (word 18: a record from
 *     thread_alloc to thread_free, zombies included) is after the
 *     last round exactly what it was after the warm-up. The boot
 *     exercise makes SLACK threads every 300 ms that run once and
 *     exit, so the count is read as the least of the samples of 700
 *     ms, when those are all reaped. A record lost from the zombie
 *     list stays live for good, and one is enough to fail. Tried on
 *     wrong kernels, 2026-11-16: a push that drops one record in
 *     fifty fails every run; a push that reads the head, stores the
 *     link and exchanges after a pause of 2000 empty loops failed one
 *     run of two; the same with no pause (three instructions apart)
 *     passed three of three, so this program does not find a window
 *     that narrow, and the proof is what says there is none. After
 *     each round the count is waited for, to within SLACK, so the
 *     next round finds its records in the cache;
 *   - "frames back": the frames held by every owner but the slab,
 *     the stacks and the page tables among them, are after the last
 *     round what they were after the warm-up, and so is the sum of
 *     the free frames and the slab's. A thread's unit and stack are
 *     kept in the caches when it is reaped, so the warm-up, of MANY
 *     + SPARE threads alive at once, is the most the rounds ever
 *     hold, and a round that leaked a frame would take one the
 *     warm-up did not. The threads run on stacks of this program's
 *     own array, so the process maps nothing new after the warm-up.
 *     The slab's own count is not compared (PEB-1160): how many
 *     frames a size class holds is not a function of how many of its
 *     objects are out. Measured, 777 boots: this line was 0 in 18,
 *     and in the 11 of them where the slab was counted class by
 *     class the objects out were the same after the warm-up and at
 *     the end in every class, while the 1024-byte class sat in one
 *     frame more (6 boots) or one fewer (5). So what this line no
 *     longer judges is a leaked slab object that keeps a frame the
 *     slab would have given back; the comparison before did not
 *     judge it either, since an object leaked into a frame other
 *     objects keep moves no frame, and it failed on no leak at all.
 *     The exact judge is the objects out, class by class, which the
 *     kernel does not yet count for a test.
 * The numbers are not printed: they are this kernel's alone. */
#include <errno.h>
#include <fcntl.h>
#include <sched.h>
#include <stdio.h>
#include <sys/ioctl.h>
#include <sys/syscall.h>
#include <time.h>
#include <unistd.h>
#include "warm_image.h"

#define FUTEX_WAIT 0                    /* the prefix has no linux/futex.h */

#define MANY 96                         /* threads exiting at once */
#define SPARE 16                        /* more, alive at once in the warm-up */
#define ROUNDS 6
#define STACK 4096                      /* a thread's stack, one of the array below */
#define SLACK 8                         /* start.c's SPAWN_PER_ROUND: its threads, coming and going */

#define MEM_GETFRAMES 0x89f8            /* files/mem.h */
#define MEM_FRAMES_WORDS 19
#define W_SLAB 2                        /* the slab's frames (FRAME_OWNER_SLAB) */
#define W_TEST 3                        /* the busy threads' passing test frames */
#define W_LIVE 18

struct count { unsigned long w[MEM_FRAMES_WORDS]; };

static int frames_fd = -1;              /* /dev/null where MEM_GETFRAMES answers: this kernel */
int storm_go;                           /* 0 yield, 1 exit */
static int tid[MANY + SPARE];           /* cleared and woken by the kernel as each thread ends */
/* The threads' stacks, the same in every round, so the process maps
 * nothing new after the warm-up: page-table frames of its own are
 * not what is counted. */
static char stacks[MANY + SPARE][STACK] __attribute__((aligned(4096)));

/* storm_clone(flags, stack top, &tid): clone; the child yields
 * while storm_go reads 0 and then exits, touching no memory but
 * that word. Returns the clone's answer to the parent. */
long storm_clone(unsigned long flags, void *stack, int *ctid);
__asm__(
    ".text\n"
    ".globl storm_clone\n"
    "storm_clone:\n"
    "    movq %rdx, %r10\n"             /* child_tid */
    "    xorl %edx, %edx\n"             /* parent_tid */
    "    xorl %r8d, %r8d\n"             /* tls */
    "    movl $56, %eax\n"              /* clone */
    "    syscall\n"
    "    testq %rax, %rax\n"
    "    jz 1f\n"
    "    ret\n"
    "1:  movl storm_go(%rip), %eax\n"
    "    testl %eax, %eax\n"
    "    jnz 2f\n"
    "    movl $24, %eax\n"              /* sched_yield */
    "    syscall\n"
    "    jmp 1b\n"
    "2:  xorl %edi, %edi\n"
    "    movl $60, %eax\n"              /* exit: this thread alone */
    "    syscall\n"
    "    hlt\n");

static void nap_ms(long ms)
{
    struct timespec ts = { ms / 1000, (ms % 1000) * 1000000L };
    nanosleep(&ts, NULL);
}

static int read_count(struct count *c)
{
    return ioctl(frames_fd, MEM_GETFRAMES, c->w);
}

/* The same frames held by every owner but the slab, and the same
 * stack cache; the free frames, the test's and the slab's as one
 * sum (t_frames.c has why the test frames and the thread counts are
 * left out; the head of this file, why the slab's are summed). */
static int same(const struct count *a, const struct count *b)
{
    for (int i = 1; i <= 16; i++)
        if (i != W_TEST && i != W_SLAB && a->w[i] != b->w[i])
            return 0;
    return a->w[0] + a->w[W_TEST] + a->w[W_SLAB] == b->w[0] + b->w[W_TEST] + b->w[W_SLAB];
}

/* A quiet moment: past the reaper's period, two reads 100 ms apart
 * that agree. 0 when one came. */
static int quiet_count(struct count *c)
{
    struct count prev;
    nap_ms(300);
    if (read_count(&prev) != 0)
        return -1;
    for (int tries = 0; tries < 20; tries++) {
        nap_ms(100);
        if (read_count(c) != 0)
            return -1;
        if (same(&prev, c))
            return 0;
        prev = *c;
    }
    return -1;
}

/* Make n threads that yield, tell them all to exit at once, and
 * wait for each to be gone. How many were made and ended. */
static int round_of(int n)
{
    const unsigned long flags = CLONE_VM | CLONE_FS | CLONE_FILES | CLONE_SIGHAND | CLONE_THREAD |
                                CLONE_SYSVSEM | CLONE_CHILD_CLEARTID;
    int made = 0, joined = 0;
    __atomic_store_n(&storm_go, 0, __ATOMIC_RELEASE);
    while (made < n) {
        __atomic_store_n(&tid[made], 1, __ATOMIC_RELEASE);
        if (storm_clone(flags, stacks[made] + STACK, &tid[made]) <= 0)
            break;
        made++;
    }
    nap_ms(20);                         /* let the CPUs share them out */
    __atomic_store_n(&storm_go, 1, __ATOMIC_RELEASE);
    for (int i = 0; i < made; i++) {
        while (__atomic_load_n(&tid[i], __ATOMIC_ACQUIRE) != 0)
            syscall(SYS_futex, &tid[i], FUTEX_WAIT, 1, NULL, NULL, 0);
        joined++;
    }
    return made == n ? joined : -1;
}

/* The live threads with the boot exercise's batch reaped: the least
 * of the samples of 700 ms (its period is 300 ms, the reaper's 200). */
static long least_live(void)
{
    struct count c;
    long least = -1;
    for (int i = 0; i < 14; i++) {
        if (read_count(&c) != 0)
            return -1;
        if (least < 0 || (long)c.w[W_LIVE] < least)
            least = (long)c.w[W_LIVE];
        nap_ms(50);
    }
    return least;
}

/* Wait for the reaper: the live threads back to at most `base` and
 * the slack. 1 when they came back. */
static int reaped(unsigned long base)
{
    struct count c;
    for (int tries = 0; tries < 40; tries++) {
        if (read_count(&c) != 0)
            return 0;
        if (c.w[W_LIVE] <= base + SLACK)
            return 1;
        nap_ms(20);
    }
    return 0;
}

int main(void)
{
    struct count warm, after;
    long live0 = 0;
    int ours, ok;
    setvbuf(stdout, NULL, _IOLBF, 0);

    warm_image();
    frames_fd = open("/dev/null", O_RDWR);
    ours = frames_fd >= 0 && read_count(&warm) == 0;

    /* The warm-up: the caches filled to more than a round holds. */
    ok = round_of(MANY + SPARE) == MANY + SPARE;
    ok = ok && round_of(MANY + SPARE) == MANY + SPARE;
    if (ours) {
        ok = ok && quiet_count(&warm) == 0;
        live0 = least_live();
        ok = ok && live0 >= 0;
    }

    int all = 1, back = 1;
    for (int r = 0; r < ROUNDS; r++) {
        if (round_of(MANY) != MANY)
            all = 0;
        if (ours && !reaped((unsigned long)live0))
            back = 0;
    }
    if (ours && least_live() != live0)
        back = 0;
    /* musl's printf can fault in more main-stack pages. Keep all
     * reporting outside the interval measured for leaks. */
    int recovered = !ours || (quiet_count(&after) == 0 && same(&warm, &after));
    printf("t: storm warm-up %d\n", ok);
    printf("t: storm rounds made and joined %d\n", all);
    printf("t: storm every thread reaped %d\n", back);
    printf("t: storm frames back %d\n", recovered);
    printf("t: done\n");
    for (;;)
        pause();
}
