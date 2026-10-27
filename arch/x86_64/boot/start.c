/* First C on x86_64. Called by boot.S in long mode at the high address
 * with interrupts masked. Milestone 1: bring up the consoles, say
 * hello, halt. */
#include <stdint.h>
#include "arch/x86_64/hal/serial.h"
#include "arch/x86_64/hal/vga.h"
#include "arch/x86_64/hal/intr.h"
#include "arch/x86_64/hal/cpu_prims.h"
#include "devices/console/console.h"

#define MULTIBOOT_BOOTLOADER_MAGIC 0x2BADB002

void start_kernel(uint32_t magic, uint32_t info_phys);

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
    printk("multiboot info at %x; interrupts %s; halting\n",
           info_phys, intr_enabled() ? "unmasked" : "masked");

    intr_disable();
    for (;;)
        hlt();
}
