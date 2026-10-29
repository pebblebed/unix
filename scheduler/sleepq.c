/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Storage for the sleep-queue locks. Zero-initialised: every lock
 * free, the initial state the proofs start from. Trusted. */
#include "scheduler/sleepq.h"

struct corelock sleepq_lock[NSLEEPQ + 1];
