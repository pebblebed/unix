/* Storage for the wake list heads. Zero-initialised: every list
 * empty, the initial state the proofs in wakelist.lean start from.
 * Moves into the CPU control block with milestone 4. Trusted. */
#include "scheduler/wakelist.h"

uint64_t wake_head[MAX_CPUS];
