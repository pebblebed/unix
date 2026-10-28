/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Kernel panic: say why, then halt with interrupts masked. Trusted.
 * Single-CPU for now; stopping the other CPUs comes with SMP. */
#include <stdarg.h>
#include "lib/panic.h"
#include "devices/console/console.h"
#include "arch/x86_64/hal/intr.h"
#include "arch/x86_64/hal/cpu_prims.h"

void panic(const char *fmt, ...)
{
    va_list ap;
    intr_disable();
    /* Without the console lock: it may be held by the very context
     * that faulted, and a panicking CPU must not spin. Lines may
     * interleave with another CPU's output; acceptable here and in
     * the exception dump, nowhere else. */
    printk_nolock("panic: ");
    va_start(ap, fmt);
    vprintk(fmt, ap);
    va_end(ap);
    printk_nolock("\n");
    for (;;)
        hlt();
}
