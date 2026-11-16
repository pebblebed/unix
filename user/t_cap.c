/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The cap on threads, reached and given back (PLAN.md, t2). Hosted C
 * against musl 1.2.5, run as init by the boot test with a small cap
 * (test/boot/run.sh: init=/bin/t_cap threads=N). Not a differential
 * test: the counts are this kernel's own, read from /dev/null by
 * MEM_GETFRAMES (files/mem.h), which Linux does not have.
 *
 * A round makes threads by the system call alone, each asleep on a
 * word, until one is refused; holds the limit for a second, taking
 * again every place the kernel's own threads give back, and reads the
 * most threads alive in that second, which is the cap; lets the
 * threads go; and waits for the live count to be what it was before
 * the round, which is every thread reaped (a thread is counted until
 * thread_free takes its record back: threads/thread.h). ROUNDS
 * rounds.
 *
 * The verdict. Every round is refused with EAGAIN, at the same
 * number alive. After every round the live threads are as many as
 * at the start. And after the first round, which makes the units a
 * full cap needs (they are kept: threads/INVARIANTS.md, "Thread
 * cache"), a round moves no frame: every owner's count is the round
 * before's, but the slab's, which may keep an empty frame a class
 * (SLAB_CLASSES in all), the free count as many the other way.
 *
 * The live count is read with the boot exercise running beside
 * (start.c's spawner makes and ends threads of its own), so "as many
 * as at the start" is of the least read over a second, at the start
 * and after each round. */
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <sys/ioctl.h>
#include <sys/syscall.h>
#include <time.h>
#include <unistd.h>

#define MEM_GETFRAMES 0x89f8                         /* files/mem.h */
#define MEM_FRAMES_WORDS 19
#define ROUNDS 3
#define SLAB_CLASSES 8                               /* 16 to KMALLOC_MAX bytes (slab.h) */
#define MADE_MAX 100000

struct count { unsigned long w[MEM_FRAMES_WORDS]; };

static int frames_fd = -1;

static int read_count(struct count *c)
{
    return ioctl(frames_fd, MEM_GETFRAMES, c->w);
}

static void nap_ms(long ms)
{
    struct timespec ts = { ms / 1000, (ms % 1000) * 1000000L };
    nanosleep(&ts, NULL);
}

/* Free means free: frame_nfree with the busy threads' passing test
 * frames given back (user/t_frames.c). */
static unsigned long quiet_free(const struct count *c) { return c->w[0] + c->w[3]; }

static int same(const struct count *a, const struct count *b)
{
    for (int i = 1; i <= 16; i++)
        if (i != 3 && a->w[i] != b->w[i])
            return 0;
    return quiet_free(a) == quiet_free(b);
}

/* A quiet moment: past the reaper's period, two reads 100 ms apart
 * that agree (user/t_frames.c). */
static int quiet_count(struct count *c)
{
    struct count prev;
    nap_ms(300);
    if (read_count(&prev) != 0)
        return -1;
    for (int tries = 0; tries < 50; tries++) {
        nap_ms(100);
        if (read_count(c) != 0)
            return -1;
        if (same(&prev, c))
            return tries;
        prev = *c;
    }
    return 50;
}

/* The least threads alive over a second. */
static unsigned long live_least(void)
{
    struct count c;
    unsigned long least = ~0ul;
    for (int i = 0; i < 50; i++) {
        if (read_count(&c) == 0 && c.w[18] < least)
            least = c.w[18];
        nap_ms(20);
    }
    return least;
}

/* A thread made by the system call alone, sharing everything: the
 * child never returns to C and never touches its stack; it waits on
 * `forever` while it is 0, and exits (the thread alone) once it is
 * not. The parent gets clone's own answer (user/t_thread.c). */
static volatile int forever;
static char bare_stack[4096];

static long bare_thread(void)
{
    long ret;
    register long r10 __asm__("r10") = 0;
    register long r8 __asm__("r8") = 0;
    __asm__ volatile(
        "syscall\n"
        "test %%rax, %%rax\n"
        "jnz 2f\n"
        "1: cmpl $0, (%%rbx)\n"              /* released: exit, this thread only */
        "jne 3f\n"
        "mov $202, %%eax\n"                 /* futex(&forever, FUTEX_WAIT, 0, NULL) */
        "mov %%rbx, %%rdi\n"
        "xor %%esi, %%esi\n"
        "xor %%edx, %%edx\n"
        "xor %%r10d, %%r10d\n"
        "syscall\n"
        "jmp 1b\n"
        "3: mov $60, %%eax\n"
        "xor %%edi, %%edi\n"
        "syscall\n"
        "2:\n"
        : "=a"(ret)
        : "a"(56L),                          /* clone */
          "D"(0x100L | 0x200L | 0x400L | 0x800L | 0x10000L | 0x40000L),   /* VM FS FILES SIGHAND THREAD SYSVSEM */
          "S"((long)(bare_stack + sizeof bare_stack)), "d"(0L), "r"(r10), "r"(r8), "b"((long)&forever)
        : "rcx", "r11", "memory");
    return ret;
}

static const char *err_name(long e)
{
    return e == EAGAIN ? "EAGAIN" : e == ENOMEM ? "ENOMEM" : e == 0 ? "none" : "other";
}

int main(void)
{
    struct count base, c, prev;
    int failed = 0;
    setvbuf(stdout, NULL, _IOLBF, 0);
    frames_fd = open("/dev/null", O_RDONLY);
    if (frames_fd < 0 || read_count(&base) != 0) {
        printf("t: cap: no MEM_GETFRAMES here (errno %d): this kernel's test only\n", errno);
        printf("t: done\n");
        for (;;)
            pause();
    }
    unsigned long live0 = live_least();
    printf("t: cap start: %lu threads alive\n", live0);
    unsigned long limit = 0;
    prev = base;
    for (int r = 1; r <= ROUNDS; r++) {
        long made = 0, err = 0;
        unsigned long most = 0;
        __atomic_store_n(&forever, 0, __ATOMIC_SEQ_CST);
        while (made < MADE_MAX) {
            long ret = bare_thread();
            if (ret < 0) {
                err = -ret;
                break;
            }
            made++;
        }
        for (int i = 0; i < 100; i++) {
            if (read_count(&c) == 0 && c.w[18] > most)
                most = c.w[18];
            nap_ms(10);
            while (made < MADE_MAX && bare_thread() > 0)
                made++;
        }
        printf("t: cap round %d: refused with %s, %lu alive at the limit, made many %d\n", r, err_name(err),
               most, made >= 16);
        if (err != EAGAIN)
            failed = 1;
        if (r == 1)
            limit = most;
        else if (most != limit) {
            printf("t: cap round %d: the limit moved, %lu alive where round 1 had %lu\n", r, most, limit);
            failed = 1;
        }

        __atomic_store_n(&forever, 1, __ATOMIC_SEQ_CST);
        syscall(SYS_futex, (long)&forever, 1L /* FUTEX_WAKE */, 0x7fffffffL, 0L, 0L, 0L);
        unsigned long live = ~0ul;
        for (int i = 0; i < 20 && live != live0; i++)
            live = live_least();
        printf("t: cap round %d: let go, %lu threads alive (%lu at the start)\n", r, live, live0);
        if (live != live0) {
            printf("t: cap round %d: threads not reaped\n", r);
            failed = 1;
        }

        int tries = quiet_count(&c);
        printf("t: cap round %d: free %lu (%+ld) kstack %lu fpu %lu exec %lu slab %lu%s\n", r, quiet_free(&c),
               (long)quiet_free(&c) - (long)quiet_free(&base), c.w[5], c.w[8], c.w[7], c.w[2],
               tries >= 50 ? " NOT QUIET" : "");
        if (tries < 0 || tries >= 50)
            failed = 1;
        if (r >= 2) {
            int moved = 0;
            for (int t = 1; t <= 15; t++)
                if (t != 2 && t != 3 && c.w[t] != prev.w[t])
                    moved = 1;
            long ds = (long)c.w[2] - (long)prev.w[2], df = (long)quiet_free(&c) - (long)quiet_free(&prev);
            if (moved || ds > SLAB_CLASSES || ds < -SLAB_CLASSES || df > SLAB_CLASSES || df < -SLAB_CLASSES) {
                printf("t: cap round %d: frames moved, %ld fewer free than after round %d\n", r, -df, r - 1);
                failed = 1;
            }
        }
        prev = c;
    }
    if (!failed)
        printf("t: cap held: %lu alive at the limit in each of %d rounds, every thread reaped, frames back\n",
               limit, ROUNDS);
    printf("t: done\n");
    fflush(stdout);
    for (;;)
        pause();
}
