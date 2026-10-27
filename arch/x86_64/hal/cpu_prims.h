/* Trusted primitives: CPU control. Axioms in arch/x86_64/INVARIANTS.md
 * ("hlt", "pause"). */
#pragma once

/* Halt until the next unmasked interrupt. With interrupts masked, halt
 * forever. */
static inline void hlt(void)
{
    __asm__ volatile ("hlt" : : : "memory");
}

/* Spin-loop hint; no architectural effect. */
static inline void pause(void)
{
    __asm__ volatile ("pause" : : : "memory");
}
