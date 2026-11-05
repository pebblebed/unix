/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from syscall/dispatch.lean by `lake build dispatch_gen`.
 * Do not edit. The Lean file holds the dispatcher, the proof that the
 * one call which touches user memory is reached only with a checked
 * range (site_checked: n <= SYS_WRITE_MAX and p + n <= USER_TOP), and
 * the printer that produced this text. The primitives are
 * syscall/dispatch_prims.h; the HAL calls syscall_dispatch from its
 * syscall entry with the user's registers (arch/x86_64/hal/user.S).
 */
#include <stdint.h>
#include "syscall/syscall.h"
#include "syscall/dispatch_prims.h"
#include "arch/x86_64/boot/layout.h"

uint64_t syscall_dispatch(uint64_t nr, uint64_t a0, uint64_t a1, uint64_t a2);

uint64_t syscall_dispatch(uint64_t nr, uint64_t a0, uint64_t a1, uint64_t a2)
{
    uint64_t left;
    uint64_t p;
    uint64_t n;
    uint64_t ret;
    if (nr == SYS_write) {
        p = a1;
        n = a2;
        if (n < SYS_WRITE_MAX + 1 && p < USER_TOP - n + 1) {
            left = sys_write_user(p, n);
            if (left == 0) {
                ret = n;
            } else {
                ret = ERR(EFAULT);
            }
        } else {
            ret = ERR(EFAULT);
        }
    } else {
        if (nr == SYS_exit) {
            sys_exit(a0);
            ret = 0;
        } else {
            ret = ERR(ENOSYS);
        }
    }
    return ret;
}
