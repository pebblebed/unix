/* Storage for the run queue heads, tails and locks. Zero-initialised:
 * every level empty, every lock free, the initial state the proofs in
 * runqueue.lean start from. Moves into the CPU control block with
 * milestone 4. Trusted. */
#include "scheduler/runqueue.h"

uint64_t rq_head[MAX_CPUS * NPRIO];
uint64_t rq_tail[MAX_CPUS * NPRIO];
struct corelock rq_lock[MAX_CPUS];
