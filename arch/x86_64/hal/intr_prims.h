/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Trusted primitives for arch/x86_64/hal/intr.c.
 *
 * Each function here is one primitive statement of the model in
 * intr.lean, and the meaning the model gives it is an axiom about the
 * hardware, recorded in arch/x86_64/INVARIANTS.md:
 *
 *   cli()      IF := 0        (CLI)
 *   sti()      IF := 1        (STI; effective after the next instruction,
 *                              which is the shadow the model relies on)
 *   read_IF()  returns IF     (PUSHFQ; bit 9 of RFLAGS)
 *   hlt()      wait for an interrupt, or forever if IF = 0 (HLT);
 *              defined in cpu_prims.h, included here
 *
 * This file is the whole trust boundary of the module. Nothing else in
 * this directory touches the interrupt flag.
 */
#pragma once
#include <stdbool.h>
#include <stdint.h>
#include "arch/x86_64/hal/cpu_prims.h"

#define RFLAGS_IF (UINT64_C(1) << 9)

static inline void cli(void)
{
    __asm__ volatile ("cli" ::: "memory");
}

static inline void sti(void)
{
    __asm__ volatile ("sti" ::: "memory");
}

static inline bool read_IF(void)
{
    uint64_t rflags;
    __asm__ volatile ("pushfq\n\tpopq %0" : "=r"(rflags) : : "memory");
    return (rflags & RFLAGS_IF) != 0;
}
