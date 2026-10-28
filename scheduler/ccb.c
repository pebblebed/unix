/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The CPU control blocks. Zero-initialised: no current, no pending
 * wakeups, empty queues and free locks, which is the initial state the
 * proofs start from. Trusted. */
#include "scheduler/ccb.h"

struct ccb ccb[MAX_CPUS];
