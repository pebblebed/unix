/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Storage for the thread table and the stacks. Zero-initialised: every
 * thread BLOCKED (not yet created), the initial state the proofs in
 * thread.lean start from. Trusted. */
#include "threads/thread.h"
#include "concurrency/turnstile.h"

struct thread threads[MAX_THREADS + 1];

/* Turnstile i is thread i's by birth (concurrency/turnstile.h). */
static struct turnstile turnstiles[MAX_THREADS + 1];
uint64_t turnstile_blocks;

struct turnstile *turnstile_born(const struct thread *t)
{
    return &turnstiles[thread_index(t)];
}
_Alignas(16) uint8_t thread_stacks[MAX_THREADS + 1][THREAD_STACK_SIZE];
