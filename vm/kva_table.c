/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Storage for the kernel virtual area: the lock and the in-flight
 * record. Trusted; the protocol over them is kva.c. */
#include "vm/kva.h"
#include "concurrency/adaptive.h"

struct adaptive kva_lock = ADAPTIVE_INIT(ADAPTIVE_KVA);
struct kva_op kva_op = { 0, { FRAME_NONE } };
