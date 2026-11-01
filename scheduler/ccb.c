/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The CPU control blocks. Zero-initialised: no current, no pending
 * wakeups, empty queues and free locks, which is the initial state the
 * proofs start from. Trusted. */
#include "scheduler/ccb.h"
#include "scheduler/wakelist.h"

struct ccb ccb[MAX_CPUS];

/* The wake list's pending link: a record no thread is, so its address
 * is neither a thread's nor THREAD_NONE. */
struct thread wakelist_pending;
