/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from random/chacha.lean and random/drbg.lean by `lake
 * build random_gen`. Do not edit. chacha20_block is RFC 8439's block
 * function (`blockBody_spec`); random_request and random_reseed are
 * the generator under fast key erasure (`request_spec`,
 * `numbers_distinct`, `reseed_spec`; the lock's sections,
 * `request_sections`, `reseed_sections`, `no_block_locked`). The
 * glue that makes a request and seeds the key is
 * random/random_glue.c (trusted).
 */
#include <stdint.h>
#include "random/random.h"
#include "concurrency/corelock.h"

/* The generator's lock (class random, concurrency/LOCKORDER) and the
 * words it guards: the key, the count of requests since the last
 * reseed, and the request number (64 bits, low word and high word),
 * which is never reset. The nonce of the output blocks is zero and
 * never written. */
struct corelock random_lock = CORELOCK_INIT;
static uint32_t random_key[8];
static uint32_t random_count;
static uint32_t random_reqlo;
static uint32_t random_reqhi;
static const uint32_t random_nonce[3] = { 0, 0, 0 };

_Static_assert(RANDOM_RESEED_REQUESTS == 4096u, "random/drbg.lean");
_Static_assert(RANDOM_REQUEST_MAX == 256, "random/drbg.lean");
_Static_assert(RANDOM_REQUEST_BLOCKS == 4, "random/drbg.lean");

void chacha20_block(const uint32_t key[8], uint32_t counter, const uint32_t nonce[3], uint32_t out[16])
{
    uint32_t x[16];
    uint32_t y[16];
    uint32_t r;
    x[0] = 0x61707865u;
    x[1] = 0x3320646eu;
    x[2] = 0x79622d32u;
    x[3] = 0x6b206574u;
    x[4] = key[0];
    x[5] = key[1];
    x[6] = key[2];
    x[7] = key[3];
    x[8] = key[4];
    x[9] = key[5];
    x[10] = key[6];
    x[11] = key[7];
    x[12] = counter;
    x[13] = nonce[0];
    x[14] = nonce[1];
    x[15] = nonce[2];
    y[0] = x[0];
    y[1] = x[1];
    y[2] = x[2];
    y[3] = x[3];
    y[4] = x[4];
    y[5] = x[5];
    y[6] = x[6];
    y[7] = x[7];
    y[8] = x[8];
    y[9] = x[9];
    y[10] = x[10];
    y[11] = x[11];
    y[12] = x[12];
    y[13] = x[13];
    y[14] = x[14];
    y[15] = x[15];
    for (r = 0; r < 10; r++) {
        x[0] = x[0] + x[4];
        x[12] = x[12] ^ x[0];
        x[12] = (x[12] << 16) | (x[12] >> 16);
        x[8] = x[8] + x[12];
        x[4] = x[4] ^ x[8];
        x[4] = (x[4] << 12) | (x[4] >> 20);
        x[0] = x[0] + x[4];
        x[12] = x[12] ^ x[0];
        x[12] = (x[12] << 8) | (x[12] >> 24);
        x[8] = x[8] + x[12];
        x[4] = x[4] ^ x[8];
        x[4] = (x[4] << 7) | (x[4] >> 25);
        x[1] = x[1] + x[5];
        x[13] = x[13] ^ x[1];
        x[13] = (x[13] << 16) | (x[13] >> 16);
        x[9] = x[9] + x[13];
        x[5] = x[5] ^ x[9];
        x[5] = (x[5] << 12) | (x[5] >> 20);
        x[1] = x[1] + x[5];
        x[13] = x[13] ^ x[1];
        x[13] = (x[13] << 8) | (x[13] >> 24);
        x[9] = x[9] + x[13];
        x[5] = x[5] ^ x[9];
        x[5] = (x[5] << 7) | (x[5] >> 25);
        x[2] = x[2] + x[6];
        x[14] = x[14] ^ x[2];
        x[14] = (x[14] << 16) | (x[14] >> 16);
        x[10] = x[10] + x[14];
        x[6] = x[6] ^ x[10];
        x[6] = (x[6] << 12) | (x[6] >> 20);
        x[2] = x[2] + x[6];
        x[14] = x[14] ^ x[2];
        x[14] = (x[14] << 8) | (x[14] >> 24);
        x[10] = x[10] + x[14];
        x[6] = x[6] ^ x[10];
        x[6] = (x[6] << 7) | (x[6] >> 25);
        x[3] = x[3] + x[7];
        x[15] = x[15] ^ x[3];
        x[15] = (x[15] << 16) | (x[15] >> 16);
        x[11] = x[11] + x[15];
        x[7] = x[7] ^ x[11];
        x[7] = (x[7] << 12) | (x[7] >> 20);
        x[3] = x[3] + x[7];
        x[15] = x[15] ^ x[3];
        x[15] = (x[15] << 8) | (x[15] >> 24);
        x[11] = x[11] + x[15];
        x[7] = x[7] ^ x[11];
        x[7] = (x[7] << 7) | (x[7] >> 25);
        x[0] = x[0] + x[5];
        x[15] = x[15] ^ x[0];
        x[15] = (x[15] << 16) | (x[15] >> 16);
        x[10] = x[10] + x[15];
        x[5] = x[5] ^ x[10];
        x[5] = (x[5] << 12) | (x[5] >> 20);
        x[0] = x[0] + x[5];
        x[15] = x[15] ^ x[0];
        x[15] = (x[15] << 8) | (x[15] >> 24);
        x[10] = x[10] + x[15];
        x[5] = x[5] ^ x[10];
        x[5] = (x[5] << 7) | (x[5] >> 25);
        x[1] = x[1] + x[6];
        x[12] = x[12] ^ x[1];
        x[12] = (x[12] << 16) | (x[12] >> 16);
        x[11] = x[11] + x[12];
        x[6] = x[6] ^ x[11];
        x[6] = (x[6] << 12) | (x[6] >> 20);
        x[1] = x[1] + x[6];
        x[12] = x[12] ^ x[1];
        x[12] = (x[12] << 8) | (x[12] >> 24);
        x[11] = x[11] + x[12];
        x[6] = x[6] ^ x[11];
        x[6] = (x[6] << 7) | (x[6] >> 25);
        x[2] = x[2] + x[7];
        x[13] = x[13] ^ x[2];
        x[13] = (x[13] << 16) | (x[13] >> 16);
        x[8] = x[8] + x[13];
        x[7] = x[7] ^ x[8];
        x[7] = (x[7] << 12) | (x[7] >> 20);
        x[2] = x[2] + x[7];
        x[13] = x[13] ^ x[2];
        x[13] = (x[13] << 8) | (x[13] >> 24);
        x[8] = x[8] + x[13];
        x[7] = x[7] ^ x[8];
        x[7] = (x[7] << 7) | (x[7] >> 25);
        x[3] = x[3] + x[4];
        x[14] = x[14] ^ x[3];
        x[14] = (x[14] << 16) | (x[14] >> 16);
        x[9] = x[9] + x[14];
        x[4] = x[4] ^ x[9];
        x[4] = (x[4] << 12) | (x[4] >> 20);
        x[3] = x[3] + x[4];
        x[14] = x[14] ^ x[3];
        x[14] = (x[14] << 8) | (x[14] >> 24);
        x[9] = x[9] + x[14];
        x[4] = x[4] ^ x[9];
        x[4] = (x[4] << 7) | (x[4] >> 25);
    }
    out[0] = x[0] + y[0];
    out[1] = x[1] + y[1];
    out[2] = x[2] + y[2];
    out[3] = x[3] + y[3];
    out[4] = x[4] + y[4];
    out[5] = x[5] + y[5];
    out[6] = x[6] + y[6];
    out[7] = x[7] + y[7];
    out[8] = x[8] + y[8];
    out[9] = x[9] + y[9];
    out[10] = x[10] + y[10];
    out[11] = x[11] + y[11];
    out[12] = x[12] + y[12];
    out[13] = x[13] + y[13];
    out[14] = x[14] + y[14];
    out[15] = x[15] + y[15];
    x[0] = 0;
    x[1] = 0;
    x[2] = 0;
    x[3] = 0;
    x[4] = 0;
    x[5] = 0;
    x[6] = 0;
    x[7] = 0;
    x[8] = 0;
    x[9] = 0;
    x[10] = 0;
    x[11] = 0;
    x[12] = 0;
    x[13] = 0;
    x[14] = 0;
    x[15] = 0;
    RANDOM_WIPED(x);
    y[0] = 0;
    y[1] = 0;
    y[2] = 0;
    y[3] = 0;
    y[4] = 0;
    y[5] = 0;
    y[6] = 0;
    y[7] = 0;
    y[8] = 0;
    y[9] = 0;
    y[10] = 0;
    y[11] = 0;
    y[12] = 0;
    y[13] = 0;
    y[14] = 0;
    y[15] = 0;
    RANDOM_WIPED(y);
}

uint32_t random_request(uint32_t *out, uint32_t m, uint32_t q[3])
{
    uint32_t k[8];
    uint32_t b[16];
    uint32_t p[8];
    uint32_t hit;
    uint32_t ret;
    uint32_t j;
    q[2] = 0;
    corelock_acquire(&random_lock);
    k[0] = random_key[0];
    k[1] = random_key[1];
    k[2] = random_key[2];
    k[3] = random_key[3];
    k[4] = random_key[4];
    k[5] = random_key[5];
    k[6] = random_key[6];
    k[7] = random_key[7];
    q[0] = random_reqlo;
    q[1] = random_reqhi;
    random_reqhi = random_reqhi + (random_reqlo >= 0xffffffffu);
    random_reqlo = random_reqlo + 1;
    random_count = random_count + 1;
    ret = (random_count >= RANDOM_RESEED_REQUESTS);
    corelock_release(&random_lock);
    chacha20_block(k, 0, q, b);
    corelock_acquire(&random_lock);
    hit = (random_key[0] == k[0]);
    hit = hit ? (random_key[1] == k[1]) : 0;
    hit = hit ? (random_key[2] == k[2]) : 0;
    hit = hit ? (random_key[3] == k[3]) : 0;
    hit = hit ? (random_key[4] == k[4]) : 0;
    hit = hit ? (random_key[5] == k[5]) : 0;
    hit = hit ? (random_key[6] == k[6]) : 0;
    hit = hit ? (random_key[7] == k[7]) : 0;
    random_key[0] = hit ? b[0] : random_key[0];
    random_key[1] = hit ? b[1] : random_key[1];
    random_key[2] = hit ? b[2] : random_key[2];
    random_key[3] = hit ? b[3] : random_key[3];
    random_key[4] = hit ? b[4] : random_key[4];
    random_key[5] = hit ? b[5] : random_key[5];
    random_key[6] = hit ? b[6] : random_key[6];
    random_key[7] = hit ? b[7] : random_key[7];
    corelock_release(&random_lock);
    p[0] = b[8];
    p[1] = b[9];
    p[2] = b[10];
    p[3] = b[11];
    p[4] = b[12];
    p[5] = b[13];
    p[6] = b[14];
    p[7] = b[15];
    b[0] = 0;
    b[1] = 0;
    b[2] = 0;
    b[3] = 0;
    b[4] = 0;
    b[5] = 0;
    b[6] = 0;
    b[7] = 0;
    b[8] = 0;
    b[9] = 0;
    b[10] = 0;
    b[11] = 0;
    b[12] = 0;
    b[13] = 0;
    b[14] = 0;
    b[15] = 0;
    RANDOM_WIPED(b);
    k[0] = 0;
    k[1] = 0;
    k[2] = 0;
    k[3] = 0;
    k[4] = 0;
    k[5] = 0;
    k[6] = 0;
    k[7] = 0;
    RANDOM_WIPED(k);
    for (j = 0; j < m; j++) {
        chacha20_block(p, (j + 1), random_nonce, out + 16 * j);
    }
    p[0] = 0;
    p[1] = 0;
    p[2] = 0;
    p[3] = 0;
    p[4] = 0;
    p[5] = 0;
    p[6] = 0;
    p[7] = 0;
    RANDOM_WIPED(p);
    return ret;
}

void random_reseed(const uint32_t s[8])
{
    corelock_acquire(&random_lock);
    random_key[0] = random_key[0] ^ s[0];
    random_key[1] = random_key[1] ^ s[1];
    random_key[2] = random_key[2] ^ s[2];
    random_key[3] = random_key[3] ^ s[3];
    random_key[4] = random_key[4] ^ s[4];
    random_key[5] = random_key[5] ^ s[5];
    random_key[6] = random_key[6] ^ s[6];
    random_key[7] = random_key[7] ^ s[7];
    random_count = 0;
    corelock_release(&random_lock);
}
