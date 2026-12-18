/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The third differential test (test/diff/run.sh, syscall/ABI.md):
 * threads as musl 1.2.5 makes them, so the calls are pthread_create's
 * clone with its flag set, the futex waits and wakes behind mutexes,
 * condition variables and join, tkill behind raise and cancellation,
 * and the timed waits (PLAN.md, decision 13); sched_getaffinity of
 * the caller and of another thread (n1e). It runs as init on the
 * reference Linux kernel and on this one and prints one "t: " line
 * per fact both must agree on. It ends by sleeping. */
#include <errno.h>
#include <fcntl.h>
#include <sys/mman.h>
#include <sys/mount.h>
#include <sys/wait.h>
#include <pthread.h>
#include <sched.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <sys/syscall.h>
#include <unistd.h>
#include "frame_words.h"

#define NTHREADS 8
#define ROUNDS 2000

static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t cv = PTHREAD_COND_INITIALIZER;
static long counter;
static int ready;

static void *bump(void *arg)
{
    long me_ = (long)arg;
    for (int i = 0; i < ROUNDS; i++) {
        pthread_mutex_lock(&mu);
        counter += me_;
        pthread_mutex_unlock(&mu);
    }
    return (void *)me_;
}

static void *waiter(void *arg)
{
    (void)arg;
    pthread_mutex_lock(&mu);
    while (!ready)
        pthread_cond_wait(&cv, &mu);
    pthread_mutex_unlock(&mu);
    return (void *)7;
}

static volatile sig_atomic_t got;
static void on_signal(int sig) { got = sig; }

static void *raiser(void *arg)
{
    (void)arg;
    raise(SIGUSR1);
    return (void *)(long)got;
}

static void *sleeper(void *arg)
{
    (void)arg;
    for (;;)
        sleep(1);                                    /* a cancellation point */
    return NULL;
}

enum {
    WAIT = 0, WAKE = 1, REQUEUE = 3, WAIT_BITS = 9, WAKE_BITS = 10,
    PRIVATE = 128, REALTIME = 256
};

static long fut(int *p, int op, int val, const struct timespec *ts, long bits)
{
    long r = syscall(SYS_futex, (long)p, (long)op, (long)val, (long)ts, 0L, bits);
    return r < 0 ? -errno : r;
}

static struct timespec deadline(int op, long ms)
{
    struct timespec ts;
    clock_gettime(op & REALTIME ? CLOCK_REALTIME : CLOCK_MONOTONIC, &ts);
    ts.tv_nsec += ms * 1000000;
    ts.tv_sec += ts.tv_nsec / 1000000000;
    ts.tv_nsec %= 1000000000;
    return ts;
}

static void bit_errors(int flags)
{
    int word = 0, op = WAIT_BITS | flags;
    struct timespec past = {0}, bad[] = {{-1, 0}, {0, -1}, {0, 1000000000}};
    printf("t: wait %x mismatch %ld zero %ld invalid %ld %ld %ld past %ld\n", op,
           fut(&word, op, 1, &past, -1), fut(&word, op, 1, NULL, 1L << 32),
           fut(&word, op, 1, bad, 1), fut(&word, op, 1, bad + 1, 1),
           fut(&word, op, 1, bad + 2, 1), fut(&word, op, 0, &past, 1));
    struct timespec end = deadline(op, 25);
    long r = fut(&word, op, 0, &end, 0x80000000L);
    struct timespec now = deadline(op, 0);
    printf("t: wait %x future %ld reached %d\n", op, r,
           now.tv_sec > end.tv_sec || (now.tv_sec == end.tv_sec && now.tv_nsec >= end.tv_nsec));
}

struct bit_wait {
    int *word, op, bits, timed;
    int done;
    long result;
};

static void *bit_waiter(void *arg)
{
    struct bit_wait *w = arg;
    struct timespec end = deadline(w->op, 3000);
    w->result = fut(w->word, w->op, 0, w->timed ? &end : NULL, w->bits);
    __atomic_store_n(&w->done, 1, __ATOMIC_RELEASE);
    return NULL;
}

/* A self-requeue counts sleepers without taking any off the list. */
static int queued(int *p, int priv, int count)
{
    for (int i = 0; i < 200; i++) {
        if (syscall(SYS_futex, (long)p, (long)(REQUEUE | priv), 0L, 3L, (long)p, 0L) == count)
            return 1;
        usleep(1000);
    }
    return 0;
}

static int finished(struct bit_wait *w)
{
    for (int i = 0; i < 200; i++) {
        if (__atomic_load_n(&w->done, __ATOMIC_ACQUIRE))
            return 1;
        usleep(1000);
    }
    return 0;
}

static int selective(int *p, int *alias, int priv, int limit)
{
    struct bit_wait a = {p, WAIT_BITS | priv, 1, 1, 0, 0};
    struct bit_wait b = {p, WAIT_BITS | priv | REALTIME, 2, 1, 0, 0};
    pthread_t first, second;
    if (pthread_create(&first, NULL, bit_waiter, &a))
        return 0;
    int ok = queued(p, priv, 1);
    if (pthread_create(&second, NULL, bit_waiter, &b)) {
        fut(p, WAKE | priv, 1, NULL, 0);
        pthread_join(first, NULL);
        return 0;
    }
    ok &= queued(p, priv, 2);
    ok &= fut(alias, WAKE_BITS | priv, 2, NULL, 4) == 0;
    ok &= fut(alias, WAKE_BITS | priv, limit, NULL, 6) == 1;
    ok &= finished(&b) && !__atomic_load_n(&a.done, __ATOMIC_ACQUIRE);
    ok &= fut(alias, WAKE | priv, 2, NULL, 0) == 1;
    pthread_join(first, NULL);
    pthread_join(second, NULL);
    return ok && !a.result && !b.result;
}

/* A plain waiter accepts every bit. Moving the bitset waiter keeps
 * its mask, even though the key and possibly the bucket change. */
static int bit_move(void)
{
    int from = 0, to = 0;
    struct bit_wait w = {&from, PRIVATE | WAIT_BITS, 1, 1, 0, 0};
    pthread_t th;
    if (pthread_create(&th, NULL, bit_waiter, &w))
        return 0;
    int ok = queued(&from, PRIVATE, 1);
    ok &= syscall(SYS_futex, (long)&from, (long)(PRIVATE | REQUEUE), 0L, 1L, (long)&to, 0L) == 1;
    ok &= fut(&to, PRIVATE | WAKE_BITS, 1, NULL, 2) == 0;
    ok &= fut(&to, PRIVATE | WAKE_BITS, 1, NULL, 1) == 1;
    pthread_join(th, NULL);
    ok &= w.result == 0;

    w = (struct bit_wait){&from, PRIVATE | WAIT, 0, 0, 0, 0};
    if (pthread_create(&th, NULL, bit_waiter, &w))
        return 0;
    ok &= queued(&from, PRIVATE, 1);
    ok &= fut(&from, PRIVATE | WAKE_BITS, 1, NULL, 0x80000000L) == 1;
    fut(&from, PRIVATE | WAKE, 1, NULL, 0);
    pthread_join(th, NULL);
    return ok && w.result == 0;
}

static int kill_waiter(int *p, int *alias, int timed)
{
    pid_t pid = fork();
    if (!pid) {
        struct timespec end = deadline(REALTIME, 5000);
        fut(p, WAIT_BITS | REALTIME, 0, timed ? &end : NULL, 1);
        _exit(1);
    }
    if (pid < 0)
        return 0;
    int ok = queued(alias, 0, 1), status;
    return !kill(pid, SIGKILL) && waitpid(pid, &status, 0) == pid &&
           WIFSIGNALED(status) && WTERMSIG(status) == SIGKILL && ok;
}

static void bit_signals(void)
{
    struct sigaction sa = { .sa_handler = on_signal }, old;
    sigemptyset(&sa.sa_mask);
    sigaction(SIGUSR1, &sa, &old);
    for (int i = 0; i < 4; i++) {
        int word = 0;
        sa.sa_flags = i & 2 ? SA_RESTART : 0;
        sigaction(SIGUSR1, &sa, NULL);
        struct bit_wait w = {&word, PRIVATE | WAIT_BITS, 1, i & 1, 0, 0};
        pthread_t th;
        if (pthread_create(&th, NULL, bit_waiter, &w))
            break;
        int ok = queued(&word, PRIVATE, 1);
        pthread_kill(th, SIGUSR1);
        if (i == 2) {
            /* Let the handler return and the untimed wait restart. */
            usleep(20000);
            ok &= queued(&word, PRIVATE, 1);
        } else {
            ok &= finished(&w);
        }
        long n = fut(&word, PRIVATE | WAKE, 1, NULL, 0);
        pthread_join(th, NULL);
        printf("t: bitset signal %d ready %d wake %ld result %ld\n", i, ok, n, w.result);
    }
    sigaction(SIGUSR1, &old, NULL);
}

static void bitsets(void)
{
    int word = 0;
    for (int flags = 0; flags <= PRIVATE + REALTIME; flags += PRIVATE)
        bit_errors(flags);
    printf("t: masks %ld %ld %ld faults %ld %ld alignment %ld clocks %ld %ld\n",
           fut(NULL, WAIT_BITS, 1, NULL, 0), fut(NULL, WAKE_BITS, 1, NULL, 0),
           fut(&word, PRIVATE | WAKE_BITS, 1, NULL, 0),
           fut(NULL, WAIT_BITS, 1, NULL, 1), fut(&word, WAIT_BITS, 1, (void *)1, 0),
           fut((void *)1, WAIT_BITS, 1, NULL, 1),
           fut(&word, REALTIME | WAIT, 1, NULL, 1), fut(&word, REALTIME | WAKE_BITS, 1, NULL, 0));
    int *high = (void *)-4096L;
    struct timespec bad = { -1, 0 };
    printf("t: high word %ld mask %ld time %ld pointer %ld wake %ld\n",
           fut(high, WAIT_BITS, 1, NULL, 1), fut(high, WAIT_BITS, 1, NULL, 0),
           fut(high, WAIT_BITS, 1, &bad, 1), fut(high, WAIT_BITS, 1, (void *)1, 0),
           fut(high, WAKE_BITS, 1, NULL, 0));
    bit_signals();
    printf("t: bitset move and plain wait %d\n", bit_move());

    int fd = open("/dev/null", O_RDONLY), back = 0, ok = 1;
    unsigned long before[FRAME_WORDS], after[FRAME_WORDS];
    for (int i = 0; i < FRAME_TRIES; i++) {
        usleep(500000);
        int census = !frame_words_quiet(fd, before);
        ok &= selective(&word, &word, PRIVATE, 2);
        if (!census || (!frame_words_quiet(fd, after) && !units_born(before, after))) {
            back = !census || frames_loose(after) >= frames_loose(before);
            break;
        }
    }
    close(fd);
    printf("t: selective private %d frames %d\n", ok, back);

    /* Shared wake through a second address for the same file word. */
    mount("tmpfs", "/mnt/a", "tmpfs", 0, "size=64k");
    fd = open("/mnt/a/bits", O_CREAT | O_RDWR, 0600);
    ftruncate(fd, 4096);
    int *p = mmap(NULL, 4096, PROT_READ | PROT_WRITE, MAP_SHARED, fd, 0);
    int *q = mmap(NULL, 4096, PROT_READ | PROT_WRITE, MAP_SHARED, fd, 0);
    if (p != MAP_FAILED && q != MAP_FAILED) {
        *p = 0;
        int untimed = kill_waiter(p, q, 0);
        printf("t: bitset SIGKILL %d %d\n", untimed, kill_waiter(p, q, 1));
        int zero = selective(p, q, 0, 0);
        int neg = selective(p, q, 0, -1);
        printf("t: selective shared zero %d negative %d\n", zero, neg);
    }
    munmap(p, 4096);
    munmap(q, 4096);
    close(fd);
    umount("/mnt/a");
}

/* FUTEX_REQUEUE against a waiter whose wait is ending (PLAN.md,
 * X12a (ii)): by its timeout, and by a signal. A waiter sleeps on
 * one word; at about the moment its wait ends another thread asks
 * to move one waiter to a second word and then wakes one there.
 * Which of the two comes first is the machine's, on either kernel,
 * so the three answers are not printed; what both kernels promise
 * of them is: the waiter is woken (0) exactly when the wake counts
 * it, a wake counts it only if the requeue moved it, and otherwise
 * its wait ends by its own cause, whether or not the requeue
 * counted it (the reference kernel moves a waiter that has not yet
 * taken itself off; this one ends that wait where it finds it, and
 * counts it the same). */
static int rq_a, rq_b;
static long rq_ns;

static void *rq_waiter(void *arg)
{
    (void)arg;
    struct timespec to = { 0, rq_ns };
    long r = syscall(SYS_futex, (long)&rq_a, 0L /* FUTEX_WAIT */, 0L, (long)&to, 0L, 0L);
    return (void *)(r == 0 ? 0L : (long)errno);
}

/* One round: 0 if the three answers are consistent. `sig`: end the
 * wait by a signal after `us` microseconds; otherwise by its timeout
 * of 20 ms, the requeue made `us` after the waiter starts. */
static int rq_round(int sig, long us)
{
    pthread_t w;
    rq_ns = sig ? 200000000L : 20000000L;
    if (pthread_create(&w, NULL, rq_waiter, NULL) != 0)
        return 1;
    usleep(us);
    if (sig)
        pthread_kill(w, SIGUSR1);
    long moved = syscall(SYS_futex, (long)&rq_a, 3L /* FUTEX_REQUEUE */, 0L, 1L, (long)&rq_b, 0L);
    long woke = syscall(SYS_futex, (long)&rq_b, 1L /* FUTEX_WAKE */, 1L, 0L, 0L, 0L);
    void *r;
    pthread_join(w, &r);
    long ra = (long)r;
    int own = sig ? (ra == EINTR || ra == ETIMEDOUT) : ra == ETIMEDOUT;
    if (!(ra == 0 || own))
        return 1;
    if ((ra == 0) != (woke == 1))
        return 1;
    if (woke == 1 && moved != 1)
        return 1;
    return (moved == 0 || moved == 1) && (woke == 0 || woke == 1) ? 0 : 1;
}

/* Wait directly on `target` rather than tight-polling a cross-word
 * requeue from a separate staging word. Under KVM on main, Linux 6.12
 * once printed "2, 2, 1" instead of "3, 3, 2" and stopped before the
 * last six lines (PEB-1159; seen once, not reproduced in 8 later KVM
 * runs of the old binary). By reading Linux 6.12's source,
 * futex_wait_queue() checks !plist_node_empty(&q->list) unlocked after
 * futex_queue() while cross-bucket requeue_futex() transiently empties
 * q->list between plist_del() and plist_add(), which could make a
 * waiter caught in that window retry FUTEX_WAIT on its staging word.
 * Waiting directly on `target` avoids any cross-word poll here;
 * cross_word_requeue() below separately tests strict cross-word moves
 * once the waiters are settled asleep. After all `n` threads reach the
 * syscall, poll same-word requeue (capped at 1 s) until all `n` are
 * queued; an over-counting kernel breaks out immediately with count > n
 * and an under-counting one breaks out at the cap with count < n. */
static int target;
static int rq_arrived;

static void *target_wait(void *unused)
{
    (void)unused;
    __atomic_fetch_add(&rq_arrived, 1, __ATOMIC_RELEASE);
    return (void *)syscall(SYS_futex, (long)&target, 0L /* WAIT */, 0L, 0L, 0L, 0L);
}

static void same_word_requeue(int n, long wake)
{
    pthread_t waiters[n];
    __atomic_store_n(&rq_arrived, 0, __ATOMIC_RELEASE);
    for (int i = 0; i < n; i++) {
        if (pthread_create(&waiters[i], NULL, target_wait, NULL) != 0)
            exit(1);
    }
    while (__atomic_load_n(&rq_arrived, __ATOMIC_ACQUIRE) < n)
        sched_yield();
    long count = 0;
    for (int tries = 0; tries < 200; tries++) {
        count = syscall(SYS_futex, (long)&target, 3L /* REQUEUE */, 0L, (long)(n + 1), (long)&target, 0L);
        if (count < 0 || count >= n)
            break;
        usleep(5000);
    }
    long with_wake = syscall(SYS_futex, (long)&target, 3L /* REQUEUE */, wake, (long)(n + 1), (long)&target, 0L);
    long left = syscall(SYS_futex, (long)&target, 1L /* WAKE */, (long)n, 0L, 0L, 0L);
    printf("t: requeue to same word %ld, with wake %ld, remaining %ld\n", count, with_wake, left);
    for (int i = 0; i < n; i++)
        pthread_join(waiters[i], NULL);
}

/* Strict cross-word FUTEX_REQUEUE on settled waiters: three words
 * spaced by a page so moves cross hash buckets on both kernels. Each
 * waiter signals arrival right before FUTEX_WAIT and the main thread
 * sleeps before issuing any requeue, establishing settled sleep without
 * using FUTEX_REQUEUE's own return or polling cross-word requeue during
 * waiter entry. */
static int cw_words[3][1024];
static int cw_arrived;

static void *cw_wait(void *unused)
{
    (void)unused;
    __atomic_fetch_add(&cw_arrived, 1, __ATOMIC_RELEASE);
    return (void *)syscall(SYS_futex, (long)&cw_words[0][0], 0L /* WAIT */, 0L, 0L, 0L, 0L);
}

static void cross_word_requeue(int n, long wake)
{
    pthread_t waiters[n];
    __atomic_store_n(&cw_arrived, 0, __ATOMIC_RELEASE);
    for (int i = 0; i < n; i++) {
        if (pthread_create(&waiters[i], NULL, cw_wait, NULL) != 0)
            exit(1);
    }
    while (__atomic_load_n(&cw_arrived, __ATOMIC_ACQUIRE) < n)
        sched_yield();
    usleep(n > 8 ? 100000 : 50000);
    long moved = syscall(SYS_futex, (long)&cw_words[0][0], 3L /* REQUEUE */, 0L, (long)(n + 1), (long)&cw_words[1][0], 0L);
    long left_src = syscall(SYS_futex, (long)&cw_words[0][0], 1L /* WAKE */, (long)n, 0L, 0L, 0L);
    long with_wake = syscall(SYS_futex, (long)&cw_words[1][0], 3L /* REQUEUE */, wake, (long)(n + 1), (long)&cw_words[2][0], 0L);
    long left_dst = syscall(SYS_futex, (long)&cw_words[1][0], 1L /* WAKE */, (long)n, 0L, 0L, 0L);
    long left_dst2 = syscall(SYS_futex, (long)&cw_words[2][0], 1L /* WAKE */, (long)n, 0L, 0L, 0L);
    printf("t: cross-word requeue %ld, left src %ld, with wake %ld, left dst %ld, remaining %ld\n",
           moved, left_src, with_wake, left_dst, left_dst2);
    for (int i = 0; i < n; i++)
        pthread_join(waiters[i], NULL);
}

/* A thread made by the system call alone, sharing everything: the
 * child never returns to C and never touches its stack; it waits on
 * `forever` while it is 0, and exits (the thread alone) once it is
 * not. The parent gets clone's own answer. */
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

/* sched_getaffinity (PLAN.md, n1e): the raw call answers the bytes
 * it wrote, which libc's wrapper turns into 0. The mask is the CPUs
 * the harness gives both kernels (-smp 4). A second thread waits on
 * a word so its id names a live thread. */
static int aff_tid, aff_go;
static void *aff_thread(void *arg)
{
    (void)arg;
    __atomic_store_n(&aff_tid, (int)syscall(SYS_gettid), __ATOMIC_SEQ_CST);
    while (!__atomic_load_n(&aff_go, __ATOMIC_SEQ_CST))
        usleep(1000);
    return NULL;
}

/* The raw call: its answer, or minus the error. */
static long aff(long pid, long len, void *p)
{
    long r = syscall(SYS_sched_getaffinity, pid, len, p);
    return r < 0 ? -errno : r;
}

static int popcount(const unsigned long *w, int n)
{
    int c = 0;
    for (int i = 0; i < n; i++)
        c += __builtin_popcountl(w[i]);
    return c;
}

static void affinity_lines(void)
{
    unsigned long m[1024];
    pthread_t t;
    pthread_create(&t, NULL, aff_thread, NULL);
    while (__atomic_load_n(&aff_tid, __ATOMIC_SEQ_CST) == 0)
        usleep(1000);

    memset(m, 0xff, sizeof m);
    long r = aff(0, 8, m);
    printf("t: affinity(0, 8): %ld, cpus %d\n", r, popcount(m, 1));
    cpu_set_t set;
    CPU_ZERO(&set);
    int lr = sched_getaffinity(0, sizeof set, &set);
    printf("t: affinity by libc: %d, CPU_COUNT %d\n", lr, CPU_COUNT(&set));
    memset(m, 0xff, sizeof m);
    r = aff(0, 16, m);
    printf("t: affinity(0, 16): %ld, cpus %d, word 1 %s\n", r, popcount(m, 1),
           m[1] == 0 ? "zero" : m[1] == ~0UL ? "untouched" : "other");
    memset(m, 0xff, sizeof m);
    r = aff(0, 8192, m);
    printf("t: affinity(0, 8192): %ld, cpus %d\n", r, r > 0 ? popcount(m, (int)(r / 8)) : -1);
    printf("t: affinity lengths 0 %ld, 4 %ld, 12 %ld, 2^32+8 %ld\n",
           aff(0, 0, m), aff(0, 4, m), aff(0, 12, m), aff(0, (1L << 32) + 8, m));
    memset(m, 0xff, sizeof m);
    r = aff(getpid(), 8, m);
    printf("t: affinity(getpid()): %ld, cpus %d\n", r, popcount(m, 1));
    memset(m, 0xff, sizeof m);
    r = aff(aff_tid, 8, m);
    printf("t: affinity(another thread): %ld, cpus %d\n", r, popcount(m, 1));
    printf("t: affinity pids 99999 %ld, -1 %ld, 2^32 %ld\n",
           aff(99999, 8, m), aff(-1, 8, m), aff(1L << 32, 8, m));
    printf("t: affinity pointers NULL %ld, 1 %ld, kernel %ld\n",
           aff(0, 8, NULL), aff(0, 8, (void *)1), aff(0, 8, (void *)0xffff800000000000UL));
    printf("t: affinity order: length then pointer %ld, pid then pointer %ld\n",
           aff(0, 4, NULL), aff(99999, 8, NULL));

    __atomic_store_n(&aff_go, 1, __ATOMIC_SEQ_CST);
    pthread_join(t, NULL);
}

int main(void)
{
    setvbuf(stdout, NULL, _IOLBF, 0);
    printf("t: hello from threads\n");
    affinity_lines();

    /* contended mutex on every CPU */
    pthread_t th[NTHREADS];
    int ok = 1;
    for (long i = 0; i < NTHREADS; i++)
        if (pthread_create(&th[i], NULL, bump, (void *)(i + 1)) != 0)
            ok = 0;
    long sum = 0;
    for (int i = 0; i < NTHREADS; i++) {
        void *r;
        if (pthread_join(th[i], &r) != 0)
            ok = 0;
        sum += (long)r;
    }
    printf("t: created and joined %d, results %ld, counter %ld\n", ok, sum, counter);
    printf("t: counter is %s\n", counter == ROUNDS * (NTHREADS * (NTHREADS + 1) / 2) ? "right" : "wrong");

    /* a condition variable: waiters sleep, a broadcast wakes them all */
    for (int i = 0; i < NTHREADS; i++)
        pthread_create(&th[i], NULL, waiter, NULL);
    usleep(50000);
    pthread_mutex_lock(&mu);
    ready = 1;
    pthread_cond_broadcast(&cv);
    pthread_mutex_unlock(&mu);
    long woke = 0;
    for (int i = 0; i < NTHREADS; i++) {
        void *r;
        pthread_join(th[i], &r);
        woke += (long)r;
    }
    printf("t: broadcast woke %ld\n", woke);

    /* a timed wait that times out, and one that does not */
    struct timespec ts;
    clock_gettime(CLOCK_REALTIME, &ts);
    ts.tv_nsec += 40000000;
    if (ts.tv_nsec >= 1000000000) { ts.tv_sec++; ts.tv_nsec -= 1000000000; }
    pthread_mutex_lock(&mu);
    ready = 0;
    int r = pthread_cond_timedwait(&cv, &mu, &ts);
    pthread_mutex_unlock(&mu);
    printf("t: timed wait %s\n", r == ETIMEDOUT ? "timed out" : "returned early");
    pthread_t w;
    pthread_create(&w, NULL, waiter, NULL);
    usleep(20000);
    pthread_mutex_lock(&mu);
    ready = 1;
    pthread_cond_signal(&cv);
    pthread_mutex_unlock(&mu);
    void *wr;
    pthread_join(w, &wr);
    printf("t: signalled waiter %ld\n", (long)wr);

    /* a thread-directed signal: raise in a thread is tkill */
    signal(SIGUSR1, on_signal);
    pthread_t rt;
    pthread_create(&rt, NULL, raiser, NULL);
    void *rr;
    pthread_join(rt, &rr);
    printf("t: raise in a thread saw %ld\n", (long)rr);

    bitsets();

    /* cancellation at a cancellation point */
    pthread_t st;
    pthread_create(&st, NULL, sleeper, NULL);
    usleep(20000);
    int cr = pthread_cancel(st);
    void *sr;
    pthread_join(st, &sr);
    printf("t: cancel %d, joined canceled %d\n", cr, sr == PTHREAD_CANCELED);

    /* a detached thread exits by unmapping its own stack */
    pthread_attr_t at;
    pthread_attr_init(&at);
    pthread_attr_setdetachstate(&at, PTHREAD_CREATE_DETACHED);
    pthread_t dt;
    printf("t: detached create %d\n", pthread_create(&dt, &at, bump, (void *)1));
    usleep(50000);
    printf("t: still here, counter %ld\n", counter);

    /* a requeue against a wait that is ending: by its timeout (the
     * requeue swept across the 20 ms), then by a signal */
    same_word_requeue(3, 1);
    /* Cross the kernel's 64-waiter batch in both the move and wake shares. */
    same_word_requeue(66, 65);
    cross_word_requeue(3, 1);
    cross_word_requeue(66, 1);
    int rq_odd = 0;
    for (int i = 0; i < 16; i++)
        rq_odd += rq_round(0, 14000 + 800 * i);
    printf("t: requeue against a timeout: %d odd\n", rq_odd);
    rq_odd = 0;
    for (int i = 0; i < 16; i++)
        rq_odd += rq_round(1, 3000 + 100 * i);
    printf("t: requeue against a signal: %d odd\n", rq_odd);

    /* The limit on threads: bare clones, each child asleep on a word
     * for good, until one is refused. The refusal is EAGAIN on both
     * kernels, each at its own limit (the reference's threads-max,
     * from its memory; this kernel's thread_cap, from its); the number
     * made
     * is not printed. pthread_create would not show it: musl makes
     * every clone failure EAGAIN. */
    long made = 0, err = 0;
    while (made < 100000) {
        long ret = bare_thread();
        if (ret < 0) {
            err = -ret;
            break;
        }
        made++;
    }
    printf("t: clone at the limit: %s, after many %d\n",
           err == EAGAIN ? "EAGAIN" : err == ENOMEM ? "ENOMEM" : err == 0 ? "none" : "other", made >= 256);

    /* The kernel at the limit and after it (PLAN.md, X13). For a
     * second the limit is held: a place the kernel gives back (its
     * own threads end too) is taken again, every 10 ms, so the
     * kernel's own creators meet the limit as well; it goes on. Then
     * the clones are let go, each exits, and a new clone and a
     * thread made, joined, succeed once their places are back: at
     * once on the reference kernel, after its reaper here, so both
     * are tried for up to three seconds. */
    for (int i = 0; i < 100; i++) {
        usleep(10000);
        while (bare_thread() > 0)
            made++;
    }
    printf("t: at the limit a second later: still here\n");
    __atomic_store_n(&forever, 1, __ATOMIC_SEQ_CST);
    syscall(SYS_futex, (long)&forever, 1L /* FUTEX_WAKE */, 0x7fffffffL, 0L, 0L, 0L);
    long again = -1;
    for (int i = 0; i < 300 && again < 0; i++) {
        again = bare_thread();
        if (again < 0)
            usleep(10000);
    }
    pthread_t at_end;
    void *at_end_r = NULL;
    int made_end = -1;
    for (int i = 0; i < 300 && made_end != 0; i++) {
        made_end = pthread_create(&at_end, NULL, bump, (void *)3);
        if (made_end != 0)
            usleep(10000);
    }
    if (made_end == 0)
        pthread_join(at_end, &at_end_r);
    printf("t: after the clones exit: a clone %s, a thread %s, joined %ld\n",
           again > 0 ? "made" : "refused", made_end == 0 ? "made" : "refused", (long)at_end_r);

    puts("t: done");
    fflush(stdout);
    pause();
}
