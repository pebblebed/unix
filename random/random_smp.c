/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Many CPUs drawing at once (random/INVARIANTS.md, "Requests at
 * once"): the emitted random/random.c, unchanged, linked on the host
 * with a ticket lock of the same shape (smp/concurrency/corelock.h)
 * and run by RANDOM_SMP_THREADS threads, each making requests as the
 * glue does and reseeding when told. What is counted is the request
 * number each request is given (q, the rekey block's nonce): no two
 * may be the same, and together they are 0 to N - 1. Also counted:
 * how many requests had another thread's section between their take
 * and their put (counted in the lock: a request's sections are its
 * thread's two acquisitions during the call), the case the number
 * is for: those requests took a key in force that another request
 * also took. No output byte is compared. Run by
 * `make -C random smp`, and with -fsanitize=thread by
 * `make -C random smp-tsan`, which reports any word the threads touch
 * outside the lock. */
#include <pthread.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "random/random.h"

#ifndef RANDOM_SMP_THREADS
#define RANDOM_SMP_THREADS 8
#endif
#ifndef RANDOM_SMP_REQUESTS
#define RANDOM_SMP_REQUESTS 20000
#endif

/* Sections in the order the lock served them; a thread's own count
 * of its acquisitions in the request it is making. */
static uint64_t served, overlapped;
static __thread int in_request, sections_taken;
static __thread uint64_t take_served;

void corelock_acquire(struct corelock *l)
{
    uint64_t t = __atomic_fetch_add(&l->next, 1, __ATOMIC_RELAXED);
    /* A host thread holding a ticket can be descheduled, which a CPU
     * with preemption off cannot: yield rather than spin it out. */
    for (unsigned spins = 0; __atomic_load_n(&l->owner, __ATOMIC_ACQUIRE) != t; spins++)
        if (spins < 64)
            __builtin_ia32_pause();
        else
            sched_yield();
    served++;
    if (in_request && sections_taken++ == 0)
        take_served = served;
    else if (in_request && served != take_served + 1)
        overlapped++;
}

void corelock_release(struct corelock *l)
{
    __atomic_store_n(&l->owner, l->owner + 1, __ATOMIC_RELEASE);
}

static uint64_t numbers[RANDOM_SMP_THREADS * RANDOM_SMP_REQUESTS];
static uint64_t reseeds;

static void seed(uint64_t x)
{
    uint32_t s[8];
    for (int i = 0; i < 8; i++) {
        x = x * 6364136223846793005u + 1442695040888963407u;
        s[i] = (uint32_t)(x >> 32);
    }
    random_reseed(s);
}

static void *drawer(void *arg)
{
    uint64_t id = (uint64_t)(uintptr_t)arg;
    uint32_t out[16 * RANDOM_REQUEST_BLOCKS];
    uint32_t q[3];
    for (uint64_t r = 0; r < RANDOM_SMP_REQUESTS; r++) {
        in_request = 1;
        sections_taken = 0;
        uint32_t due = random_request(out, 1 + (uint32_t)(r % RANDOM_REQUEST_BLOCKS), q);
        in_request = 0;
        if (sections_taken != 2) {
            fprintf(stderr, "random_smp: a request took the lock %d times\n", sections_taken);
            exit(1);
        }
        numbers[id * RANDOM_SMP_REQUESTS + r] = (uint64_t)q[1] << 32 | q[0];
        if (q[2] != 0) {
            fprintf(stderr, "random_smp: q[2] = %u\n", q[2]);
            exit(1);
        }
        if (due) {
            seed(id * 1000003u + r);
            __atomic_add_fetch(&reseeds, 1, __ATOMIC_RELAXED);
        }
    }
    return NULL;
}

static int cmp(const void *a, const void *b)
{
    uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;
    return x < y ? -1 : x > y;
}

int main(void)
{
    pthread_t t[RANDOM_SMP_THREADS];
    seed(1);
    for (uint64_t i = 0; i < RANDOM_SMP_THREADS; i++)
        if (pthread_create(&t[i], NULL, drawer, (void *)(uintptr_t)i) != 0)
            return 1;
    for (uint64_t i = 0; i < RANDOM_SMP_THREADS; i++)
        pthread_join(t[i], NULL);
    uint64_t n = RANDOM_SMP_THREADS * (uint64_t)RANDOM_SMP_REQUESTS;
    qsort(numbers, n, sizeof numbers[0], cmp);
    uint64_t shared = 0, gaps = 0;
    for (uint64_t i = 0; i < n; i++) {
        if (i > 0 && numbers[i] == numbers[i - 1])
            shared++;
        if (numbers[i] != i)
            gaps++;
    }
    printf("random_smp: %d threads, %lu requests, %lu with another section between take "
           "and put, %lu reseeds; %lu request numbers shared, %lu outside 0..%lu\n",
           RANDOM_SMP_THREADS, (unsigned long)n, (unsigned long)overlapped,
           (unsigned long)reseeds, (unsigned long)shared, (unsigned long)gaps,
           (unsigned long)(n - 1));
    return shared == 0 && gaps == 0 && overlapped > 0 ? 0 : 1;
}
