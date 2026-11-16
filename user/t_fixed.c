/* Copyright 2026 Pebblebed Management Company, LLC. */
/* mmap with MAP_FIXED over mapped pages while another thread of the
 * group uses them (PLAN.md, m5b): the differential test
 * (test/diff/run.sh, syscall/ABI.md), user/t_dontneed.c's shape.
 * Hosted C against musl 1.2.5, run as init on the reference kernel
 * and on this one; no typed input.
 *
 * The main thread writes a run of RUN_PAGES pages and maps the same
 * range again, private, anonymous and writable, with MAP_FIXED,
 * round after round for SPAN_MS milliseconds (ROUNDS at most); a
 * second thread meanwhile reads and writes the same pages. On the
 * reference kernel the replacement is one step to every other
 * thread: a page of the range reads either what was last written to
 * it or zero, and an access never faults. The second thread counts
 * its faults (SIGSEGV and SIGBUS, each caught and the access
 * skipped) and the words it read that are neither; both counts must
 * be zero. Neither depends on how the two threads interleave or on
 * how many rounds the time allowed, which is why the rounds are
 * bounded by the clock and not printed: a slow machine makes fewer
 * and prints the same lines. It ends by sleeping. */
#include <pthread.h>
#include <setjmp.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include <unistd.h>

#define PG 4096ul
#define RUN_PAGES 64
#define ROUNDS 2000
#define SPAN_MS 2000
#define WORDS (PG / sizeof(uint64_t))
#define TAG_MAIN 0xa000000000000000ull
#define TAG_USER 0xb000000000000000ull
#define TAG_MASK 0xf000000000000000ull

static uint64_t *run;
static volatile int go, done;
static volatile long faults, wrong, passes;
static __thread sigjmp_buf back;
static __thread volatile int catching;

static long now_ms(void)
{
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec * 1000 + ts.tv_nsec / 1000000;
}

static void on_fault(int sig)
{
    (void)sig;
    if (!catching)
        _exit(9);                                    /* the main thread's own: not this test's */
    faults++;
    siglongjmp(back, 1);
}

/* One access of page i by the second thread: word 0 is the main
 * thread's, word 1 its own; each must read its last store or zero. */
static void touch(unsigned i, uint64_t mine)
{
    volatile uint64_t *p = (volatile uint64_t *)(run + i * WORDS);
    if (sigsetjmp(back, 1) != 0)
        return;                                      /* faulted: counted, skipped */
    uint64_t a = p[0];
    if (a != 0 && (a & TAG_MASK) != TAG_MAIN)
        wrong++;
    p[1] = mine;
    uint64_t b = p[1];
    if (b != 0 && b != mine)
        wrong++;
}

static void *user(void *arg)
{
    (void)arg;
    catching = 1;
    go = 1;
    for (uint64_t k = 0; !done; k++) {
        for (unsigned i = 0; i < RUN_PAGES; i++)
            touch(i, TAG_USER | k << 8 | i);
        passes++;
    }
    return NULL;
}

int main(void)
{
    setvbuf(stdout, 0, _IOLBF, 0);
    struct sigaction sa;
    memset(&sa, 0, sizeof sa);
    sa.sa_handler = on_fault;
    sigemptyset(&sa.sa_mask);
    sigaction(SIGSEGV, &sa, 0);
    sigaction(SIGBUS, &sa, 0);
    void *m = mmap(0, RUN_PAGES * PG, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    printf("t: mmap %d\n", m != MAP_FAILED);
    if (m == MAP_FAILED)
        goto end;
    run = m;
    pthread_t t;
    printf("t: thread %d\n", pthread_create(&t, 0, user, 0));
    while (!go)
        ;
    int bad = 0;
    long t0 = now_ms();
    for (uint64_t r = 0; r < ROUNDS; r++) {
        for (unsigned i = 0; i < RUN_PAGES; i++)
            run[i * WORDS] = TAG_MAIN | r << 8 | i;  /* every page written: the whole run replaced */
        if (mmap(m, RUN_PAGES * PG, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED, -1, 0) != m)
            bad++;
        if (now_ms() - t0 >= SPAN_MS && passes > 0)
            break;                                   /* time is up, and the other thread has been round */
    }
    done = 1;
    pthread_join(t, 0);
    printf("t: map-fixed failures %d\n", bad);
    printf("t: the other thread ran %d\n", passes > 0);
    printf("t: faults between the steps %ld\n", faults);
    printf("t: words neither written nor zero %ld\n", wrong);
    mmap(m, RUN_PAGES * PG, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED, -1, 0);
    int z = 1;
    for (unsigned long w = 0; w < RUN_PAGES * WORDS; w++)
        z &= run[w] == 0;
    printf("t: zero after the last %d\n", z);
end:
    printf("t: done\n");
    fflush(stdout);
    for (;;)
        pause();
}
