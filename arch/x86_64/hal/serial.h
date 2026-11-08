/* Copyright 2026 Pebblebed Management Company, LLC. */
/* 16550 UART on COM1 (hal/serial.c). Trusted; axiom in
 * arch/x86_64/INVARIANTS.md. */
#pragma once
#include <stdint.h>

/* The port at 115200 8N1, no interrupts; from boot. */
void serial_init(void);
/* One character, polled; a console (devices/console/console.h). */
void serial_putc(char c);

/* The receive side: the interrupt thread, pinned to the calling CPU,
 * delivers each byte received to `deliver` (the terminal's input,
 * devices/tty/tty.h); the line is routed through the I/O APIC and
 * the UART's receive interrupt enabled. Once, on the boot CPU, after
 * ioapic_init and the scheduler. */
void serial_rx_init(void (*deliver)(uint8_t c));
#define SERIAL_PRIO 0                /* the interrupt thread's priority: the highest */
