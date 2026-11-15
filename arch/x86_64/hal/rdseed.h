/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The CPU's entropy instructions, RDSEED and RDRAND (hal/rdseed.c).
 * Trusted; axiom lines in arch/x86_64/INVARIANTS.md, hal/rdseed.c. */
#pragma once
#include <stdbool.h>
#include <stdint.h>

/* The most tries of one word: RDSEED answers "no data" while its
 * conditioner refills, RDRAND only on a failure of the unit (Intel's
 * DRNG guide: ten tries). Symbolic; no measurement stands behind the
 * first, which bounds a wait of the getrandom path. */
#define RDSEED_TRIES 1024
#define RDRAND_TRIES 10

/* CPUID.(EAX=07H,ECX=0):EBX bit 18 and CPUID.01H:ECX bit 30. */
bool cpu_has_rdseed(void);
bool cpu_has_rdrand(void);

/* One 64-bit word: true with the word in *w when the instruction set
 * the carry flag within its tries, false (and *w zero) when it never
 * did. Only on a CPU whose CPUID reports the instruction. */
bool rdseed64(uint64_t *w);
bool rdrand64(uint64_t *w);
