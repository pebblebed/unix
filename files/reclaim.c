/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/reclaim.lean by `lake build reclaim_gen`. Do not edit.
 */
#include <stdint.h>

uint64_t reclaim_scan(uint64_t used);
uint64_t reclaim_isolate(uint64_t clean, uint64_t busy, uint64_t builders);
uint64_t reclaim_recheck(uint64_t same, uint64_t clean);
uint64_t reclaim_drop(uint64_t valid, uint64_t shared, uint64_t dropped);

uint64_t reclaim_scan(uint64_t used)
{
    uint64_t r;
    if (used < 8) {
        r = 1;
    } else {
        r = 0;
    }
    return r;
}

uint64_t reclaim_isolate(uint64_t clean, uint64_t busy, uint64_t builders)
{
    uint64_t r;
    if (clean == 1 && busy == 0 && builders == 0) {
        r = 1;
    } else {
        r = 0;
    }
    return r;
}

uint64_t reclaim_recheck(uint64_t same, uint64_t clean)
{
    uint64_t r;
    if (same == 1 && clean == 1) {
        r = 1;
    } else {
        r = 0;
    }
    return r;
}

uint64_t reclaim_drop(uint64_t valid, uint64_t shared, uint64_t dropped)
{
    uint64_t r;
    if (valid == 1 && shared == dropped + 1) {
        r = 1;
    } else {
        r = 0;
    }
    return r;
}
