/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Trusted: the generator's glue (random/INVARIANTS.md; an axiom line in
 * arch/x86_64/INVARIANTS.md for the seed's hardware). The generator
 * itself, chacha20_block, random_request and random_reseed, is
 * emitted from random/chacha.lean and random/drbg.lean. Here:
 * the choice of source at boot (RDSEED, else RDRAND, else the time
 * stamp counter with a warning), the seed's eight words, a request of
 * n bytes as the emitted functions make it, the byte copy out, and the
 * check of the emitted block against RFC 8439's 2.3.2 at boot. */
#include <stdbool.h>
#include <stdint.h>
#include "random/random.h"
#include "arch/x86_64/hal/rdseed.h"
#include "arch/x86_64/hal/cpu_prims.h"
#include "devices/console/console.h"
#include "lib/panic.h"

enum random_source { SRC_TSC, SRC_RDRAND, SRC_RDSEED };

/* Chosen once at boot, before smp_start; read after. */
static enum random_source random_src;

/* One 64-bit word of the chosen source: RDSEED, then RDRAND where the
 * CPU has it; false when the hardware gave none within its tries. The
 * TSC fallback is not entropy: it is what the generator was seeded
 * from before (proc/sys.c's xorshift), kept so the kernel runs. */
static bool seed_word(uint64_t *w)
{
    if (random_src == SRC_RDSEED && rdseed64(w))
        return true;
    if (random_src >= SRC_RDRAND && cpu_has_rdrand() && rdrand64(w))
        return true;
    if (random_src == SRC_TSC) {
        *w = rdtsc();
        return true;
    }
    return false;
}

/* Eight seed words mixed into the key; the count restarts. A source
 * that gives nothing at a reseed leaves the key as it was (the xor of
 * zeros) and restarts the count. */
static void reseed(void)
{
    uint32_t s[8];
    for (uint64_t i = 0; i < 4; i++) {
        uint64_t w;
        if (!seed_word(&w))
            w = 0;
        s[2 * i] = (uint32_t)w;
        s[2 * i + 1] = (uint32_t)(w >> 32);
    }
    random_reseed(s);
    for (uint64_t i = 0; i < 8; i++)
        s[i] = 0;
    RANDOM_WIPED(s);
}

/* RFC 8439, 2.3.2: key 00..1f, counter 1, nonce
 * 00:00:00:09:00:00:00:4a:00:00:00:00. */
static const uint32_t rfc_key[8] = { 0x03020100u, 0x07060504u, 0x0b0a0908u, 0x0f0e0d0cu,
                                     0x13121110u, 0x17161514u, 0x1b1a1918u, 0x1f1e1d1cu };
static const uint32_t rfc_nonce[3] = { 0x09000000u, 0x4a000000u, 0x00000000u };
static const uint32_t rfc_block[16] = {
    0xe4e7f110u, 0x15593bd1u, 0x1fdd0f50u, 0xc47120a3u, 0xc7f4d1c7u, 0x0368c033u,
    0x9aaa2204u, 0x4e6cd4c3u, 0x466482d2u, 0x09aa9f07u, 0x05d7c214u, 0xa2028bd9u,
    0xd19c12b5u, 0xb94e16deu, 0xe883d0cbu, 0x4e3c50a2u };

void random_init(void)
{
    uint32_t out[16];
    chacha20_block(rfc_key, 1, rfc_nonce, out);
    for (uint64_t i = 0; i < 16; i++)
        if (out[i] != rfc_block[i])
            panic("random: chacha20_block differs from RFC 8439 2.3.2 at word %lu", i);

    uint64_t w;
    if (cpu_has_rdseed() && rdseed64(&w))
        random_src = SRC_RDSEED;
    else if (cpu_has_rdrand() && rdrand64(&w))
        random_src = SRC_RDRAND;
    else
        random_src = SRC_TSC;
    reseed();
    if (random_src == SRC_TSC)
        printk("random: WARNING: no RDSEED or RDRAND answered; getrandom is seeded from the "
               "time stamp counter and is not fit for keys\n");
    else
        printk("random: chacha20 matches RFC 8439 2.3.2; seeded from %s\n",
               random_src == SRC_RDSEED ? "RDSEED" : "RDRAND");
}

/* One request: the emitted random_request (the key in force and a
 * request number taken under the lock, the rekey block outside it,
 * the key replaced under the lock, the output blocks outside it), the
 * first n bytes copied (x86 stores a word little-endian, RFC 8439's
 * serialization), the words wiped; a reseed when the count says so.
 * q is the request number, which is no secret, and is not wiped. */
void random_bytes(uint8_t *buf, uint64_t n)
{
    uint32_t out[16 * RANDOM_REQUEST_BLOCKS];
    uint32_t q[3];
    if (n > RANDOM_REQUEST_MAX)
        panic("random_bytes: %lu bytes", n);
    uint32_t due = random_request(out, (uint32_t)((n + 63) / 64), q);
    const uint8_t *src = (const uint8_t *)out;
    for (uint64_t i = 0; i < n; i++)
        buf[i] = src[i];
    for (uint64_t i = 0; i < 16 * RANDOM_REQUEST_BLOCKS; i++)
        out[i] = 0;
    RANDOM_WIPED(out);
    if (due)
        reseed();
}
