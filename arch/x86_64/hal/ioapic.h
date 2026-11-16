/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The I/O APIC (hal/ioapic.c): device interrupt lines to vectors.
 * Trusted; axiom in arch/x86_64/INVARIANTS.md. */
#pragma once
#include <stdint.h>

/* Map the I/O APIC and mask every line. Once, on the boot CPU, after
 * the kernel virtual area exists. */
void ioapic_init(void);

/* Route global interrupt gsi to vector on the CPU with the APIC id
 * given: fixed delivery, edge-triggered, active high, unmasked. The
 * vector's handler is registered first (hal/trap.h, intr_register). */
void ioapic_route(unsigned gsi, uint8_t vector, uint32_t apic_id);

/* The same for a level-triggered line, active high (a PCI function's
 * INTx as the machine routes it): the vector's stub lowers the line
 * at the device before its end-of-interrupt. */
void ioapic_route_level(unsigned gsi, uint8_t vector, uint32_t apic_id);
