/* Copyright 2026 Pebblebed Management Company, LLC. */
/* First C on x86_64. Called by boot.S in long mode at the high address
 * with interrupts masked. Milestone 4: consoles, GDT and IDT, the
 * optional self-test, the scheduler with this context as idle, the
 * x2APIC timer, two kernel threads that are preempted by the tick,
 * and the idle loop. */
#include <stdint.h>
#include "arch/x86_64/boot/layout.h"
#include "arch/x86_64/boot/multiboot.h"
#include "arch/x86_64/hal/serial.h"
#include "arch/x86_64/hal/vga.h"
#include "arch/x86_64/hal/intr.h"
#include "arch/x86_64/hal/trap.h"
#include "arch/x86_64/hal/cpu_prims.h"
#include "arch/x86_64/hal/apic.h"
#include "devices/console/console.h"
#include "lib/string.h"
#include "time/tick.h"
#include "scheduler/sched.h"
#include "scheduler/ccb.h"
#include "arch/x86_64/hal/smp.h"
#include "threads/thread_prims.h"

/* Divider 16 in apic.c. QEMU's APIC bus clock makes this a few ticks
 * a second; the real period is unknown until calibration exists. */
#define TIMER_INITIAL_COUNT 6250000u

void start_kernel(uint32_t magic, uint32_t info_phys);

/* A kernel thread that never yields: it runs until the tick preempts
 * it, so two of them at one priority alternate by timeslice. */
static void kthread_busy(void *arg)
{
    const char *name = arg;
    for (uint64_t round = 1;; round++) {
        for (volatile uint64_t spin = 0; spin < 10000000; spin++)
            ;
        printk("kthread %s: round %lu, tick %lu, cpu %lu\n",
               name, round, ticks_read(), cpu_id());
    }
}

static const char *boot_cmdline(uint32_t magic, uint32_t info_phys)
{
    if (magic != MULTIBOOT_BOOTLOADER_MAGIC)
        return "";
    const struct multiboot_info *mb =
        (const struct multiboot_info *)phys_to_virt(info_phys);
    if (!(mb->flags & MB_INFO_CMDLINE))
        return "";
    return (const char *)phys_to_virt(mb->cmdline);
}

/* Self-tests requested on the command line, e.g. "selftest=div0". */
static void selftest(const char *cmdline)
{
    const char *p = strstr(cmdline, "selftest=");
    if (!p)
        return;
    p += sizeof "selftest=" - 1;
    if (strncmp(p, "div0", 4) == 0) {
        /* Both operands volatile: with a constant dividend clang
         * rewrites 1 / x as a compare-and-select and emits no idiv. */
        volatile int one = 1, zero = 0;
        printk("selftest: dividing by zero\n");
        printk("selftest: %d\n", one / zero);   /* #DE */
        printk("selftest: FAILED, divide returned\n");
    } else {
        printk("selftest: unknown test\n");
    }
}

void start_kernel(uint32_t magic, uint32_t info_phys)
{
    /* Descriptor tables and the per-CPU base first: everything from
     * the console lock on reads cpu_id() through %gs. */
    cpu_init_percpu(0);

    serial_init();
    vga_init();
    console_register(serial_putc);
    console_register(vga_putc);

    printk("Hello from Pebblebed UNIX\n");
    if (magic != MULTIBOOT_BOOTLOADER_MAGIC)
        printk("warning: multiboot magic %x, expected %x\n",
               magic, MULTIBOOT_BOOTLOADER_MAGIC);

    const char *cmdline = boot_cmdline(magic, info_phys);
    printk("cmdline: \"%s\"\n", cmdline);
    selftest(cmdline);

    sched_init();
    legacy_pic_mask_all();
    apic_init();
    apic_timer_start(TIMER_INITIAL_COUNT);
    printk("timer: x2APIC id %u, periodic, vector %u, count %u\n",
           apic_id(), VECTOR_TIMER, TIMER_INITIAL_COUNT);

    intr_set(true);
    smp_start();

    static const char *const names[] = { "A", "B", "C", "D", "E", "F" };
    for (unsigned i = 0; i < sizeof names / sizeof names[0]; i++)
        thread_create(names[i], kthread_busy, (void *)names[i], 1);

    sched_idle_loop();
}
