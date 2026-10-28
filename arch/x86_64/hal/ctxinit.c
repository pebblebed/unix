/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The initial frame for ctx_switch, matching ctx.S's pops. Trusted. */
#include "arch/x86_64/hal/ctx.h"

extern void ctx_entry(void);

uint64_t ctx_stack_init(void *stack, size_t size, void (*entry)(void *), void *arg)
{
    uint64_t top = ((uint64_t)stack + size) & ~(uint64_t)15;
    uint64_t *f = (uint64_t *)(top - 7 * 8);
    f[0] = 0;                       /* r15 */
    f[1] = 0;                       /* r14 */
    f[2] = (uint64_t)arg;           /* r13 */
    f[3] = (uint64_t)entry;         /* r12 */
    f[4] = 0;                       /* rbx */
    f[5] = 0;                       /* rbp */
    f[6] = (uint64_t)ctx_entry;     /* ret */
    return (uint64_t)f;
}
