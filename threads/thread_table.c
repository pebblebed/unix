/* Storage for the thread table's state words and the per-CPU current
 * thread. Zero-initialised: every thread BLOCKED (not yet created), no
 * CPU running one, which is the initial state the proofs in
 * thread.lean start from.
 * Moves into the thread table and the CPU control block with
 * milestone 4. Trusted. */
#include "threads/thread.h"

uint64_t thread_state[MAX_THREADS + 1];
uint64_t cpu_current[MAX_CPUS];
uint64_t thread_wake_next[MAX_THREADS + 1];
uint64_t thread_qnext[MAX_THREADS + 1];
