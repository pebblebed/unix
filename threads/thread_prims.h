/* Trusted primitives for thread.c: the model's `Expr.cpu`. Until the
 * CPU control block exists there is one CPU. */
#pragma once
#include <stdint.h>

static inline uint64_t cpu_id(void)
{
    return 0;
}
