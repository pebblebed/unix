/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The I/O APIC: the route from a device's interrupt line to a CPU's
 * vector. Trusted; axiom in arch/x86_64/INVARIANTS.md ("hal/ioapic.c").
 *
 * One I/O APIC at the architectural address, its two registers
 * (IOREGSEL, IOWIN) reached through a page of the kernel virtual
 * area mapped uncached by the HAL at init: the page is not RAM and
 * not a frame of the allocator, so the mapping is the HAL's own,
 * outside vm/kva.lean's accounting, made once and never unmapped.
 * A redirection entry sends global interrupt n (the ISA line's
 * number, with no override read: the machine QEMU presents routes
 * IRQ 4 as GSI 4) to one vector on one CPU, fixed delivery,
 * physical destination, edge-triggered and active high as ISA lines
 * are. The legacy PICs stay masked (apic.c), so a device's line
 * arrives this way or not at all. */
#include <stddef.h>
#include <stdint.h>
#include "arch/x86_64/hal/ioapic.h"
#include "arch/x86_64/hal/mmu.h"
#include "arch/x86_64/hal/page.h"
#include "vm/kva_region.h"
#include "devices/console/console.h"
#include "lib/panic.h"

#define IOAPIC_PHYS      0xFEC00000ull
#define IOREGSEL         0x00
#define IOWIN            0x10
#define IOAPIC_REG_ID    0x00
#define IOAPIC_REG_VER   0x01
#define IOAPIC_REG_REDIR 0x10     /* two registers per entry */
#define REDIR_MASKED     (UINT64_C(1) << 16)
#define REDIR_LEVEL      (UINT64_C(1) << 15)

static volatile uint32_t *ioapic;            /* the mapped page */
static unsigned ioapic_entries;

static uint32_t ioapic_read(uint32_t reg)
{
    ioapic[IOREGSEL / 4] = reg;
    return ioapic[IOWIN / 4];
}

static void ioapic_write(uint32_t reg, uint32_t v)
{
    ioapic[IOREGSEL / 4] = reg;
    ioapic[IOWIN / 4] = v;
}

void ioapic_init(void)
{
    uintptr_t va = kva_alloc(1);
    if (va == 0)
        panic("ioapic: no page in the area");
    *mmu_kpte(va) = IOAPIC_PHYS | PTE_P | PTE_RW | PTE_PCD | PTE_PWT | PTE_G | PTE_NX;
    ioapic = (volatile uint32_t *)va;
    uint32_t ver = ioapic_read(IOAPIC_REG_VER);
    ioapic_entries = ((ver >> 16) & 0xff) + 1;
    for (unsigned i = 0; i < ioapic_entries; i++) {  /* every line masked until routed */
        ioapic_write(IOAPIC_REG_REDIR + 2 * i, REDIR_MASKED);
        ioapic_write(IOAPIC_REG_REDIR + 2 * i + 1, 0);
    }
    printk("ioapic: id %u, version %x, %u lines, at %lx\n", ioapic_read(IOAPIC_REG_ID) >> 24, ver & 0xff,
           ioapic_entries, (uint64_t)va);
}

void ioapic_route(unsigned gsi, uint8_t vector, uint32_t apic_id)
{
    if (ioapic == NULL || gsi >= ioapic_entries)
        panic("ioapic: no line %u", gsi);
    if (apic_id > 0xff)
        panic("ioapic: apic id %u needs interrupt remapping", apic_id);
    ioapic_write(IOAPIC_REG_REDIR + 2 * gsi + 1, apic_id << 24);
    ioapic_write(IOAPIC_REG_REDIR + 2 * gsi, vector);    /* fixed, physical, edge, high, unmasked */
}

/* The same for a level-triggered line (a PCI function's INTx): the
 * entry's trigger mode bit set, active high as the machine presents
 * it. The I/O APIC sends the vector while the line is high and its
 * remote-IRR bit is clear, sets the bit on delivery and clears it on
 * the local APIC's end-of-interrupt for that vector, so a stub that
 * lowers the line at the device before its EOI is entered once per
 * assertion. */
void ioapic_route_level(unsigned gsi, uint8_t vector, uint32_t apic_id)
{
    if (ioapic == NULL || gsi >= ioapic_entries)
        panic("ioapic: no line %u", gsi);
    if (apic_id > 0xff)
        panic("ioapic: apic id %u needs interrupt remapping", apic_id);
    ioapic_write(IOAPIC_REG_REDIR + 2 * gsi + 1, apic_id << 24);
    ioapic_write(IOAPIC_REG_REDIR + 2 * gsi, (uint32_t)(vector | REDIR_LEVEL));  /* fixed, physical, level, high */
}
