/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The slab's storage: its lock, each class's list of free objects and
 * the count of frames carved into it. Trusted; zero is the start
 * state the proofs begin from (no frame taken, every list empty, the
 * lock free). slab.c is generated from slab.lean. */
#include "memory_management/slab_alloc/slab_prims.h"

struct adaptive slab_lock = ADAPTIVE_INIT(ADAPTIVE_SLAB);
uint64_t slab_free_list[SLAB_NCLASSES];
uint64_t slab_frames_taken[SLAB_NCLASSES];
