/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Trusted primitives for thread.c: the model's `Expr.cpu`. Until the
 * CPU control block exists there is one CPU. */
#pragma once
#include <stdint.h>
#include "scheduler/ccb.h"

static inline uint64_t cpu_id(void)
{
    return 0;
}
