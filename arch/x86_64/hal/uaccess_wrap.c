/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from arch/x86_64/hal/uaccess_wrap.lean by `lake build
 * uaccess_wrap_gen`. Do not edit. The Lean file holds the two copy
 * wrappers, the proof that each makes at most UACCESS_COW_TRIES + 1
 * raw copies, each of the range it was given, asking vm to make the
 * range's pages readable (a copy in) or the thread's own (a copy
 * out) only after a residue (raw_calls_bounded,
 * raw_in_calls_bounded, fault_in_asked, fault_in_read_asked,
 * args_kept), and the printer that produced this text. The enter,
 * the leave and the fault-ins are hal/uaccess_wrap_prims.h
 * (hal/user.c).
 */
#include <stdint.h>
#include "arch/x86_64/hal/uaccess_wrap_prims.h"
#include "arch/x86_64/hal/user.h"

uint64_t uaccess_copy_in(void *dst, const void *src, uint64_t n);
uint64_t uaccess_copy_out(void *dst, const void *src, uint64_t n);
uint64_t uaccess_file_in(void *dst, const void *src, uint64_t n);
uint64_t uaccess_file_out(void *dst, const void *src, uint64_t n);

uint64_t uaccess_copy_in(void *dst, const void *src, uint64_t n)
{
    uint64_t left;
    uint64_t again;
    uint64_t ok;
    uint64_t t;
    uint64_t more;
    t = 0;
    more = 1;
    while (more == 1) {
        uaccess_enter();
        left = uaccess_copy_in_raw(dst, src, n);
        again = uaccess_leave_retry();
        if (left == 0 || t == UACCESS_COW_TRIES || again == 0) {
            more = 0;
        } else {
            ok = uaccess_fault_in_read(src, n);
            if (ok == 0) {
                more = 0;
            } else {
                t = t + 1;
            }
        }
    }
    return left;
}

uint64_t uaccess_copy_out(void *dst, const void *src, uint64_t n)
{
    uint64_t left;
    uint64_t again;
    uint64_t ok;
    uint64_t t;
    uint64_t more;
    t = 0;
    more = 1;
    while (more == 1) {
        uaccess_enter();
        left = uaccess_copy_out_raw(dst, src, n);
        again = uaccess_leave_retry();
        if (left == 0 || t == UACCESS_COW_TRIES || again == 0) {
            more = 0;
        } else {
            ok = uaccess_fault_in(dst, n);
            if (ok == 0) {
                more = 0;
            } else {
                t = t + 1;
            }
        }
    }
    return left;
}

uint64_t uaccess_file_in(void *dst, const void *src, uint64_t n)
{
    uint64_t left;
    uint64_t again;
    uint64_t ok;
    uint64_t t;
    uint64_t more;
    t = 0;
    more = 1;
    while (more == 1) {
        uaccess_enter();
        left = uaccess_copy_in_raw(dst, src, n);
        again = uaccess_file_leave(src, n, left);
        if (left == 0 || t == UACCESS_COW_TRIES || again == 0) {
            more = 0;
        } else {
            ok = uaccess_retry_in(src, n);
            if (ok == 0) {
                more = 0;
            } else {
                t = t + 1;
            }
        }
    }
    return left;
}

uint64_t uaccess_file_out(void *dst, const void *src, uint64_t n)
{
    uint64_t left;
    uint64_t again;
    uint64_t ok;
    uint64_t t;
    uint64_t more;
    t = 0;
    more = 1;
    while (more == 1) {
        uaccess_enter();
        left = uaccess_copy_out_raw(dst, src, n);
        again = uaccess_file_leave(dst, n, left);
        if (left == 0 || t == UACCESS_COW_TRIES || again == 0) {
            more = 0;
        } else {
            ok = uaccess_retry_out(dst, n);
            if (ok == 0) {
                more = 0;
            } else {
                t = t + 1;
            }
        }
    }
    return left;
}
