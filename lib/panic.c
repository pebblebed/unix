/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Kernel panic: stop the other CPUs, say why, then halt with
 * interrupts masked. Trusted. */
#include <stdarg.h>
#include "lib/panic.h"
#include "devices/console/console.h"
#include "arch/x86_64/hal/intr.h"
#include "arch/x86_64/hal/cpu_prims.h"
#include "arch/x86_64/hal/smp.h"

void panic(const char *fmt, ...)
{
    va_list ap;
    intr_disable();
    smp_stop_others();                   /* the stop IPI: they halt where they are */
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
