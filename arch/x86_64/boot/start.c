/* First C on x86_64. Called by boot.S in long mode at the high address
 * with interrupts masked. Milestone 3: consoles, GDT and IDT, the
 * optional self-test, then the x2APIC timer, and an idle loop that
 * reports ticks. */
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

/* Divider 16 in apic.c. QEMU's APIC bus clock makes this a few ticks
 * a second; the real period is unknown until calibration exists. */
#define TIMER_INITIAL_COUNT 6250000u

void start_kernel(uint32_t magic, uint32_t info_phys);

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
    serial_init();
    vga_init();
    console_register(serial_putc);
    console_register(vga_putc);

    printk("Hello from Pebblebed UNIX\n");
    if (magic != MULTIBOOT_BOOTLOADER_MAGIC)
        printk("warning: multiboot magic %x, expected %x\n",
               magic, MULTIBOOT_BOOTLOADER_MAGIC);

    gdt_init();
    idt_init();

    const char *cmdline = boot_cmdline(magic, info_phys);
    printk("cmdline: \"%s\"\n", cmdline);
    selftest(cmdline);

    legacy_pic_mask_all();
    apic_init();
    apic_timer_start(TIMER_INITIAL_COUNT);
    printk("timer: x2APIC id %u, periodic, vector %u, count %u\n",
           apic_id(), VECTOR_TIMER, TIMER_INITIAL_COUNT);

    /* The idle pattern: mask, check for work, else wait. intr_wait is
     * sti;hlt; a tick latched during the check wakes it (intr.lean,
     * wait_no_window). */
    uint64_t last = 0;
    for (;;) {
        intr_disable();
        uint64_t t = ticks_read();
        if (t != last) {
            intr_set(true);
            printk("tick %lu\n", t);
            last = t;
            continue;
        }
        intr_wait();
    }
}
