/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The empty page tables' differential test (test/diff/run.sh,
 * syscall/ABI.md; PLAN.md, m3b): a page table whose last entry is
 * unmapped goes back to the kernel. Hosted C against musl 1.2.5, run
 * as init on the reference kernel and on this one; no typed input.
 *
 * Until m3b an emptied table stayed until its process exited: 1 GB
 * mapped and unmapped left 514 of them, and a program that mapped
 * and unmapped across a wide range kept every table it ever needed.
 * On this kernel the count is the kernel's own (/dev/null's
 * MEM_GETFRAMES, files/mem.h: the frames that are page tables),
 * read when two reads agree; the reference kernel has no such
 * request and the lines about the count print what must be true
 * there too. Three parts. 1 GB mapped, a few pages of it written,
 * and unmapped: the tables are back to SLACK. A thousand pages
 * mapped, written and unmapped 4 MB apart: the tables never rise
 * past SLACK above where they began. Then a race, for SPAN_MS: the
 * main thread turns CHUNKS stretches of a reservation, a page table
 * each, into memory and back (mprotect, a store a page, mmap of
 * PROT_NONE over it, which unmaps and frees the table), while
 * TOUCHERS threads read and write the same pages, catching the
 * faults of a page that is not there; a word read must be zero or
 * the last store of its kind. The counts of rounds and faults
 * depend on the interleaving and go to a "note: " line, which the
 * harness shows and does not compare. Every "t: " line is a fact
 * both kernels agree on. It ends by sleeping. */
#include <errno.h>
#include <fcntl.h>
#include <pthread.h>
#include <setjmp.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/mman.h>
#include <time.h>
#include <unistd.h>

#define PG 4096ul
#define MB (1ul << 20)
#define GB (1ul << 30)
#define SLACK 4                          /* tables: the test's own stacks and heap may take one or two */
#define CHUNKS 16                        /* stretches of 2 MB: a page table each */
#define CHUNK_PAGES 8
#define TOUCHERS 3
#define SPAN_MS 2000
#define LOW_ROUNDS 50
#define WORDS (PG / sizeof(uint64_t))
#define TAG_MAIN 0xa000000000000000ull
#define TAG_USER 0xb000000000000000ull
#define TAG_MASK 0xf000000000000000ull

#define MEM_GETFRAMES 0x89f8             /* files/mem.h: this kernel's count */
#define MEM_FRAMES_WORDS 19
#define OWNER_PT 4
static int frames_fd = -1;               /* /dev/null where MEM_GETFRAMES answers: this kernel */

/* The frames that are page tables, at a quiet moment: two reads
 * 20 ms apart that agree. 0 on the reference kernel. */
static long tables(void)
{
    unsigned long a[MEM_FRAMES_WORDS], b[MEM_FRAMES_WORDS];
    struct timespec ts = { 0, 20000000L };
    if (frames_fd < 0)
        return 0;
    memset(a, 0, sizeof a);
    memset(b, 0, sizeof b);
    ioctl(frames_fd, MEM_GETFRAMES, a);
    for (int i = 0; i < 100; i++) {
        nanosleep(&ts, 0);
        ioctl(frames_fd, MEM_GETFRAMES, b);
        if (b[OWNER_PT] == a[OWNER_PT])
            break;
        a[OWNER_PT] = b[OWNER_PT];
    }
    return (long)b[OWNER_PT];
}

static long now_ms(void)
{
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec * 1000 + ts.tv_nsec / 1000000;
}

static char *area;
static volatile int go, done;
static volatile long faults, wrong, passes;
static __thread sigjmp_buf back;
static __thread volatile int catching;

static void on_fault(int sig)
{
    (void)sig;
    if (!catching)
        _exit(9);                        /* the main thread's own: not this test's */
    __sync_fetch_and_add(&faults, 1);
    siglongjmp(back, 1);
}

/* One access of a page by a toucher: word 0 is the main thread's,
 * word 1 + id its own; each reads the last store of its kind or
 * zero. A page that is not there faults: counted, skipped. */
static void touch(unsigned id, unsigned c, unsigned i, uint64_t mine)
{
    volatile uint64_t *p = (volatile uint64_t *)(area + c * 2 * MB + i * PG);
    if (sigsetjmp(back, 1) != 0)
        return;
    uint64_t a = p[0];
    if (a != 0 && a != (TAG_MAIN | c << 8 | i))
        __sync_fetch_and_add(&wrong, 1);
    p[1 + id] = mine;
    uint64_t b = p[1 + id];
    if (b != 0 && b != mine)
        __sync_fetch_and_add(&wrong, 1);
}

static void *toucher(void *arg)
{
    unsigned id = (unsigned)(uintptr_t)arg;
    catching = 1;
    __sync_fetch_and_add(&go, 1);
    for (uint64_t k = 0; !done; k++) {
        for (unsigned c = 0; c < CHUNKS; c++)
            for (unsigned i = 0; i < CHUNK_PAGES; i++)
                touch(id, c, i, TAG_USER | (uint64_t)id << 48 | (k & 0xffffffff) << 8 | i);
        __sync_fetch_and_add(&passes, 1);
    }
    return NULL;
}

int main(void)
{
    setvbuf(stdout, 0, _IOLBF, 0);
    unsigned long probe[MEM_FRAMES_WORDS];
    int fd = open("/dev/null", O_RDWR);
    if (fd >= 0 && ioctl(fd, MEM_GETFRAMES, probe) == 0)
        frames_fd = fd;

    /* 1 GB mapped, touched here and there, unmapped. */
    long t0 = tables();
    char *g = mmap(0, GB, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
    printf("t: mmap 1 GB %d\n", g != MAP_FAILED);
    if (g == MAP_FAILED)
        goto end;
    long t1 = tables();
    for (unsigned long i = 0; i < 64; i++)
        g[i * 16 * MB + 5 * PG] = 1;
    printf("t: its tables are there %d\n", frames_fd < 0 || t1 - t0 >= 512);
    printf("t: munmap it %d\n", munmap(g, GB));
    long t2 = tables();
    printf("t: and they are back %d\n", t2 - t0 <= SLACK);

    /* A thousand pages mapped, written and unmapped, 4 MB apart. */
    int ok = 1;
    long high = t2;
    for (int i = 0; i < 1000 && ok; i++) {
        char *p = mmap(0, 4 * MB, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        ok = p != MAP_FAILED && mprotect(p + (i % 2) * 2 * MB, PG, PROT_READ | PROT_WRITE) == 0;
        if (!ok)
            break;
        p[(i % 2) * 2 * MB] = 1;
        ok = munmap(p, 4 * MB) == 0;
        if (i % 100 == 99) {
            long t = tables();
            if (t > high)
                high = t;
        }
    }
    printf("t: a thousand pages mapped and unmapped at scattered addresses %d\n", ok);
    printf("t: the tables stayed flat %d\n", high - t2 <= SLACK);

    /* The race. */
    struct sigaction sa;
    memset(&sa, 0, sizeof sa);
    sa.sa_handler = on_fault;
    sigemptyset(&sa.sa_mask);
    sigaction(SIGSEGV, &sa, 0);
    sigaction(SIGBUS, &sa, 0);
    area = mmap(0, CHUNKS * 2 * MB + 2 * MB, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    printf("t: the reservation %d\n", area != MAP_FAILED);
    if (area == MAP_FAILED)
        goto end;
    area = (char *)(((uintptr_t)area + 2 * MB - 1) & ~(2 * MB - 1));    /* a page table a stretch */
    pthread_t th[TOUCHERS];
    int made = 0;
    for (unsigned i = 0; i < TOUCHERS; i++)
        made += pthread_create(&th[i], 0, toucher, (void *)(uintptr_t)i) == 0;
    printf("t: threads %d\n", made);
    while (go < made)
        ;
    long t3 = tables();
    int bad = 0;
    long start = now_ms();
    unsigned long r;
    for (r = 0; ; r++) {
        unsigned c = r % CHUNKS;
        char *p = area + c * 2 * MB;
        if (mprotect(p, CHUNK_PAGES * PG, PROT_READ | PROT_WRITE) != 0)
            bad++;
        else
            for (unsigned i = 0; i < CHUNK_PAGES; i++)
                *(volatile uint64_t *)(p + i * PG) = TAG_MAIN | c << 8 | i;
        if (r >= CHUNKS / 2) {                       /* half the stretches stand at a time */
            unsigned d = (r - CHUNKS / 2) % CHUNKS;
            if (mmap(area + d * 2 * MB, CHUNK_PAGES * PG, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED, -1, 0)
                == MAP_FAILED)
                bad++;
        }
        if (now_ms() - start >= SPAN_MS && passes > 0 && r >= CHUNKS)
            break;
    }
    done = 1;
    for (int i = 0; i < made; i++)
        pthread_join(th[i], 0);
    printf("note: %lu rounds, the touchers' passes %ld, their faults %ld%s\n", r, passes, faults,
           r < LOW_ROUNDS ? ": few (a loaded machine), this run judged little" : "");
    printf("t: calls that failed %d\n", bad);
    printf("t: the touchers ran %d\n", passes > 0);
    printf("t: words neither written nor zero %ld\n", wrong);
    printf("t: the stretches given back %d\n",
           mmap(area, CHUNKS * 2 * MB, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED, -1, 0) != MAP_FAILED);
    long t4 = tables();
    printf("t: and their tables with them %d\n", t4 - t3 <= SLACK);
end:
    printf("t: done\n");
    fflush(stdout);
    for (;;)
        pause();
}
