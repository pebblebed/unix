/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from time/epoch.lean by `lake build epoch_gen`. Do not
 * edit. The Lean file holds epoch_seconds, the CMOS clock's register
 * bytes to seconds since 1970 (BCD or binary, 12- or 24-hour, the
 * years 2000 to 2099), the proof that it computes POSIX's seconds
 * since the Epoch of a valid date (`epoch_calendar`), and
 * time/epoch_gen.lean the printer that produced this text. The bytes
 * are read by arch/x86_64/hal/rtc.c (trusted).
 */
#include <stdint.h>
#include "time/epoch.h"

/* Seconds since 1970 at the boot CPU's tick zero, to the second:
 * written once by start_kernel before smp_start, read after. */
uint64_t boot_epoch;

uint64_t epoch_seconds(uint64_t sec, uint64_t mnt, uint64_t hr, uint64_t mday, uint64_t mon, uint64_t yr, uint64_t regb);

uint64_t epoch_seconds(uint64_t sec, uint64_t mnt, uint64_t hr, uint64_t mday, uint64_t mon, uint64_t yr, uint64_t regb)
{
    uint64_t pm;
    uint64_t r;
    uint64_t q;
    uint64_t d;
    uint64_t i;
    uint64_t m;
    uint64_t t;
    pm = 0;
    if ((regb) % (4) < 2) {
        if (127 < hr) {
            pm = 12;
        }
        hr = (hr) % (128);
    }
    if ((regb) % (8) < 4) {
        r = (sec) % (16);
        q = sec - r;
        sec = r;
        while (0 < q) {
            q = q - 16;
            sec = sec + 10;
        }
    }
    if ((regb) % (8) < 4) {
        r = (mnt) % (16);
        q = mnt - r;
        mnt = r;
        while (0 < q) {
            q = q - 16;
            mnt = mnt + 10;
        }
    }
    if ((regb) % (8) < 4) {
        r = (hr) % (16);
        q = hr - r;
        hr = r;
        while (0 < q) {
            q = q - 16;
            hr = hr + 10;
        }
    }
    if ((regb) % (8) < 4) {
        r = (mday) % (16);
        q = mday - r;
        mday = r;
        while (0 < q) {
            q = q - 16;
            mday = mday + 10;
        }
    }
    if ((regb) % (8) < 4) {
        r = (mon) % (16);
        q = mon - r;
        mon = r;
        while (0 < q) {
            q = q - 16;
            mon = mon + 10;
        }
    }
    if ((regb) % (8) < 4) {
        r = (yr) % (16);
        q = yr - r;
        yr = r;
        while (0 < q) {
            q = q - 16;
            yr = yr + 10;
        }
    }
    if ((regb) % (4) < 2) {
        hr = (hr) % (12) + pm;
    }
    d = 10957;
    i = 0;
    while (i < yr) {
        d = d + 365;
        if ((i) % (4) == 0) {
            d = d + 1;
        }
        i = i + 1;
    }
    m = 1;
    while (m < mon) {
        if (m == 2) {
            d = d + 28;
            if ((yr) % (4) == 0) {
                d = d + 1;
            }
        } else {
            if (m == 4 || m == 6 || m == 9 || m == 11) {
                d = d + 30;
            } else {
                d = d + 31;
            }
        }
        m = m + 1;
    }
    d = d + mday - 1;
    t = d * 24;
    t = t + hr;
    t = t * 60;
    t = t + mnt;
    t = t * 60;
    t = t + sec;
    return t;
}
