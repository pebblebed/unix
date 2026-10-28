/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Storage for the thread table and the stacks. Zero-initialised: every
 * thread BLOCKED (not yet created), the initial state the proofs in
 * thread.lean start from. Trusted. */
#include "threads/thread.h"

struct thread threads[MAX_THREADS + 1];
_Alignas(16) uint8_t thread_stacks[MAX_THREADS + 1][THREAD_STACK_SIZE];
