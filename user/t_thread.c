/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The third differential test (test/diff/run.sh, syscall/ABI.md):
 * threads as musl 1.2.5 makes them, so the calls are pthread_create's
 * clone with its flag set, the futex waits and wakes behind mutexes,
 * condition variables and join, tkill behind raise and cancellation,
 * and the timed waits (PLAN.md, decision 13). It runs as init on the
 * reference Linux kernel and on this one and prints one "t: " line
 * per fact both must agree on. It ends by sleeping. */
#include <errno.h>
#include <pthread.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <sys/syscall.h>
#include <unistd.h>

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

int main(void)
{
    setvbuf(stdout, NULL, _IOLBF, 0);
    printf("t: hello from threads\n");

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

    /* The limit on threads: bare clones, each child asleep on a word
     * for good, until one is refused. The refusal is EAGAIN on both
     * kernels, each at its own limit (the reference's threads-max,
     * from its memory; this kernel's THREADS_MAX); the number made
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

    fflush(stdout);
    for (;;)
        sleep(1);
}
