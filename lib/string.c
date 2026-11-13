/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from lib/string.lean by `lake build string_gen`. Do not
 * edit. The Lean files hold five of lib/string.h's routines (memcpy,
 * memset, memcmp, strlen, strncmp), the proofs of what each writes,
 * reads and returns (lib/string_run.lean), and the printer that
 * produced this text. strstr is lib/strstr.c, trusted. memcpy and
 * memset are also what the compiler emits for struct copies and
 * clears; this file is built with the kernel's -ffreestanding
 * -fno-builtin, so no body here is compiled into a call of itself.
 */
#include <stddef.h>
#include <stdint.h>
#include "lib/string.h"

void * memcpy(void *dst, const void *src, size_t n);
void * memset(void *dst, int c, size_t n);
int memcmp(const void *a, const void *b, size_t n);
size_t strlen(const char *str);
int strncmp(const char *a, const char *b, size_t n);

void * memcpy(void *dst, const void *src, size_t n)
{
    uint8_t *d;
    const uint8_t *sp;
    uint64_t mb;
    d = dst;
    sp = src;
    while (n != 0) {
        mb = *(const uint8_t *)(sp);
        *d = mb;
        d = d + 1;
        sp = sp + 1;
        n = n - 1;
    }
    return dst;
}

void * memset(void *dst, int c, size_t n)
{
    uint8_t *d;
    d = dst;
    while (n != 0) {
        *d = (c) % (256);
        d = d + 1;
        n = n - 1;
    }
    return dst;
}

int memcmp(const void *a, const void *b, size_t n)
{
    const uint8_t *x;
    const uint8_t *y;
    int r;
    uint64_t xb;
    uint64_t yb;
    x = a;
    y = b;
    r = 0;
    while (n != 0) {
        xb = *(const uint8_t *)(x);
        yb = *(const uint8_t *)(y);
        if (xb != yb) {
            if (xb < yb) {
                r = -1;
            } else {
                r = 1;
            }
            return r;
        }
        x = x + 1;
        y = y + 1;
        n = n - 1;
    }
    return r;
}

size_t strlen(const char *str)
{
    const char *p;
    uint64_t pb;
    size_t n;
    p = str;
    pb = *(const uint8_t *)(p);
    while (pb != 0) {
        p = p + 1;
        pb = *(const uint8_t *)(p);
    }
    n = p - str;
    return n;
}

int strncmp(const char *a, const char *b, size_t n)
{
    const char *sx;
    const char *sy;
    int r;
    uint64_t xb;
    uint64_t yb;
    sx = a;
    sy = b;
    r = 0;
    while (n != 0) {
        xb = *(const uint8_t *)(sx);
        yb = *(const uint8_t *)(sy);
        if (xb != yb) {
            if (xb < yb) {
                r = -1;
            } else {
                r = 1;
            }
            return r;
        }
        if (xb == 0) {
            return r;
        }
        sx = sx + 1;
        sy = sy + 1;
        n = n - 1;
    }
    return r;
}
