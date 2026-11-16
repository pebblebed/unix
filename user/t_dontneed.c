/* Copyright 2026 Pebblebed Management Company, LLC. */
/* MADV_DONTNEED while another thread of the group uses the pages
 * (PLAN.md, m5c): the differential test (test/diff/run.sh,
 * syscall/ABI.md). Hosted C against musl 1.2.5, run as init on the
 * reference kernel and on this one; no typed input.
 *
 * The main thread writes a run of RUN_PAGES pages and gives them up
 * with MADV_DONTNEED, round after round for SPAN_MS milliseconds,
 * ROUNDS at most (by the clock since PLAN.md's m5b: ROUNDS rounds
 * are 2000 cross-calls and more, and beside other boots on a loaded
 * machine they did not end inside the harness's wait, 39 runs of 40
 * on this kernel before and after that change; the lines never
 * depended on the count); a second thread meanwhile reads
 * and writes the same pages, round and round. On the reference
 * kernel the replacement is one step to every other thread: a page
 * of the run reads either what was last written to it or zero, and
 * an access never faults. The second thread counts its faults
 * (SIGSEGV and SIGBUS, each caught and the access skipped) and the
 * words it read that are neither; both counts must be zero, and
 * neither depends on how the two threads interleave, so the lines
 * are the same on both kernels exactly when no access between the
 * two steps of a replacement faulted. It ends by sleeping.
 *
 * What a run judged it says on a line the harness shows and does
 * not compare (PLAN.md, j2): the rounds done, and below LOW_ROUNDS
 * that it judged little. Alone on a machine a span is 700 rounds
 * and more, and a kernel that replaces in two steps faulted in
 * every run measured, tens of times; beside three other boots and
 * four busy loops a span was 3 to 130 rounds, and that kernel
 * printed no fault in 8 runs of 30. So agreement after few rounds
 * is agreement, not a judgement, and the line says which. */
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
#define LOW_ROUNDS 200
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
    uint64_t r;
    for (r = 0; r < ROUNDS; r++) {
        for (unsigned i = 0; i < RUN_PAGES; i++)
            run[i * WORDS] = TAG_MAIN | r << 8 | i;  /* every page written: the whole run replaced */
        if (madvise(m, RUN_PAGES * PG, MADV_DONTNEED) != 0)
            bad++;
        if (now_ms() - t0 >= SPAN_MS && passes > 0)
            break;                                   /* time is up, and the other thread has been round */
    }
    if (r < ROUNDS)
        r++;                                         /* the round the break left */
    done = 1;
    pthread_join(t, 0);
    printf("note: %lu rounds, the other thread %ld%s\n", (unsigned long)r, passes,
           r < LOW_ROUNDS ? ": few (a loaded machine), this run judged little" : "");
    printf("t: madvise failures %d\n", bad);
    printf("t: the other thread ran %d\n", passes > 0);
    printf("t: faults between the steps %ld\n", faults);
    printf("t: words neither written nor zero %ld\n", wrong);
    madvise(m, RUN_PAGES * PG, MADV_DONTNEED);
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
