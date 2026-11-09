/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The PS/2 keyboard on IRQ 1 (hal/keyboard.c). Trusted; axiom in
 * arch/x86_64/INVARIANTS.md. The second device interrupt, the same
 * shape as the serial port's (root INVARIANTS.md, "Interrupts are
 * threads"): a stub hands off to a pinned thread that reads the
 * controller and delivers characters to the terminal, for the
 * text-mode display (hal/vga.c). */
#pragma once
#include <stdbool.h>
#include <stdint.h>

/* The receive side: the interrupt thread, pinned to the calling CPU,
 * translates each scan code the controller gives to a character and
 * delivers it to `deliver` (the terminal's input, devices/tty/tty.h);
 * IRQ 1 is routed through the I/O APIC. Once, on the boot CPU, after
 * ioapic_init and the scheduler. */
void keyboard_init(void (*deliver)(uint8_t c));
#define KEYBOARD_PRIO 0              /* the interrupt thread's priority: the highest, as the serial's */

/* The scan-code decoder, exposed for the boot self-test (start.c,
 * "selftest=kbd"): feed one set-1 scan code and, when it completes a
 * character, return it (0 none), advancing the shift and caps state
 * the two pointers hold. A pure function of the code and that state,
 * which the interrupt thread also calls. */
char keyboard_decode(uint8_t code, bool *shift, bool *caps);
