/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from devices/console/printk.lean by `lake build printk_gen`.
 * Do not edit. The Lean file holds the program, the console's write,
 * and the proofs, of every CPU writing: one CPU at a time is between
 * the console lock's two calls, under x86-TSO too, and every byte
 * handed to console_emit is inside the caller's count. console_emit,
 * console_flush and the console lock are devices/console/printk.c's
 * (console_io_prims.h).
 */
#include <stdint.h>
#include "devices/console/console.h"
#include "devices/console/console_io_prims.h"
#include "concurrency/corelock.h"

void console_write(const char *s, unsigned long n);

void console_write(const char *s, unsigned long n)
{
    uint64_t i;
    corelock_acquire(&console_lock);
    i = 0;
    while (i < n) {
        console_emit(s[i]);
        i = i + 1;
    }
    console_flush();
    corelock_release(&console_lock);
}
