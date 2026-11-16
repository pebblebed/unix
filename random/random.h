/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The kernel's random generator (random/INVARIANTS.md): ChaCha20
 * under fast key erasure, keyed from RDSEED. random.c is emitted from
 * random/chacha.lean and random/drbg.lean; random_glue.c is the
 * trusted remainder. */
#pragma once
#include <stdint.h>
#include "concurrency/corelock.h"

/* The requests between reseeds; the most bytes and blocks of one
 * request (the dispatcher's chunk, SYS_WRITE_MAX). random/drbg.lean
 * has the same numbers. */
#define RANDOM_RESEED_REQUESTS 4096u
#define RANDOM_REQUEST_MAX     256
#define RANDOM_REQUEST_BLOCKS  4

/* After a wipe's stores: the array is used, so the stores are not
 * dead to the compiler (random_gen.lean). Trusted. */
#define RANDOM_WIPED(a) __asm__ volatile ("" : : "r"(a) : "memory")

extern struct corelock random_lock;

/* RFC 8439's block of key, counter and nonce into out (emitted). */
void chacha20_block(const uint32_t key[8], uint32_t counter, const uint32_t nonce[3], uint32_t out[16]);

/* random_request: one request (random/drbg.lean). Under random_lock,
 * the key in force and the request number taken (the number into
 * q[0..2), q[2] = 0) and advanced, the count advanced; no lock held,
 * block 0 of the key with q as its nonce; under the lock again, the
 * key in force replaced by that block's words 0..7 if it is still the
 * key taken; no lock held, blocks 1..m of the per-request key (words
 * 8..15) into out, 16 words each, every copy of a key or of block 0
 * wiped. 1 when a reseed is due. random_reseed: under the lock, the
 * key xored with s, the count 0. (Emitted.) */
uint32_t random_request(uint32_t *out, uint32_t m, uint32_t q[3]);
void random_reseed(const uint32_t s[8]);

/* The glue (random_glue.c, trusted). random_init: once at boot on
 * the boot CPU, before any user program: the source chosen, the key
 * seeded, the emitted block checked against RFC 8439 2.3.2, one line
 * printed. random_bytes: n <= RANDOM_REQUEST_MAX bytes into buf, one
 * request. */
void random_init(void);
void random_bytes(uint8_t *buf, uint64_t n);
