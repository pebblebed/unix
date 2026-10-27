/* First C on x86_64. Called by boot.S in long mode at the high address
 * with interrupts masked. Milestone 2: consoles, GDT and IDT, then a
 * deliberate divide-by-zero if the command line asks for it. */
#include <stdint.h>
#include "arch/x86_64/boot/layout.h"
#include "arch/x86_64/boot/multiboot.h"
#include "arch/x86_64/hal/serial.h"
#include "arch/x86_64/hal/vga.h"
#include "arch/x86_64/hal/intr.h"
#include "arch/x86_64/hal/trap.h"
#include "arch/x86_64/hal/cpu_prims.h"
#include "devices/console/console.h"
#include "lib/string.h"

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

    printk("interrupts %s; halting\n", intr_enabled() ? "unmasked" : "masked");
    intr_disable();
    for (;;)
        hlt();
}
