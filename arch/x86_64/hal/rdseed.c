/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Trusted: the CPU's entropy instructions (arch/x86_64/INVARIANTS.md,
 * hal/rdseed.c). RDSEED reads the output of the processor's entropy
 * conditioner, RDRAND that of the DRBG it seeds (Intel SDM vol. 2,
 * RDSEED, RDRAND; AMD the same encodings). Each sets the carry flag
 * when the destination holds a valid word and clears it, with the
 * destination zero, when none was ready. The words seed the kernel's
 * generator (random/random_glue.c, random/random.c emitted from
 * random/drbg.lean); nothing here is proved. */
#include <stdbool.h>
#include <stdint.h>
#include "arch/x86_64/hal/rdseed.h"
#include "arch/x86_64/hal/cpu_prims.h"

#define CPUID_7_EBX_RDSEED (1u << 18)
#define CPUID_1_ECX_RDRAND (1u << 30)

bool cpu_has_rdseed(void)
{
    return cpuid(0, 0).eax >= 7 && (cpuid(7, 0).ebx & CPUID_7_EBX_RDSEED) != 0;
}

bool cpu_has_rdrand(void)
{
    return (cpuid(1, 0).ecx & CPUID_1_ECX_RDRAND) != 0;
}

/* One try: the word and the carry flag. */
static inline bool rdseed_once(uint64_t *w)
{
    uint8_t ok;
    __asm__ volatile ("rdseed %0; setc %1" : "=r"(*w), "=qm"(ok) : : "cc");
    return ok != 0;
}

static inline bool rdrand_once(uint64_t *w)
{
    uint8_t ok;
    __asm__ volatile ("rdrand %0; setc %1" : "=r"(*w), "=qm"(ok) : : "cc");
    return ok != 0;
}

bool rdseed64(uint64_t *w)
{
    for (uint64_t i = 0; i < RDSEED_TRIES; i++) {
        if (rdseed_once(w))
            return true;
        pause();
    }
    *w = 0;
    return false;
}

bool rdrand64(uint64_t *w)
{
    for (uint64_t i = 0; i < RDRAND_TRIES; i++) {
        if (rdrand_once(w))
            return true;
        pause();
    }
    *w = 0;
    return false;
}
