/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The PS/2 keyboard on IRQ 1 (hal/keyboard.c). Trusted; axiom in
 * arch/x86_64/INVARIANTS.md. The second device interrupt, the same
 * shape as the serial port's (root INVARIANTS.md, "Interrupts are
 * threads"): a stub hands off to a pinned thread that reads the
 * controller and delivers bytes to the terminal, for the text-mode
 * display (hal/vga.c): a character for a printing key, the Linux
 * console's escape sequence for an arrow or a navigation key, US
 * layout, the numeric keypad with NumLock off. */
#pragma once
#include <stdbool.h>
#include <stdint.h>

/* The receive side: the interrupt thread, pinned to the calling CPU,
 * translates each scan code the controller gives to the bytes the key
 * sends and delivers them in order to `deliver` (the terminal's
 * input, devices/tty/tty.h); IRQ 1 is routed through the I/O APIC.
 * Once, on the boot CPU, after ioapic_init and the scheduler. */
void keyboard_init(void (*deliver)(uint8_t c));
#define KEYBOARD_PRIO 0              /* the interrupt thread's priority: the highest, as the serial's */

/* The scan-code decoder, exposed for the boot self-test (start.c,
 * "selftest=kbd"): feed one set-1 scan code and write the bytes it
 * completes into `out`, returning how many (0 none, at most
 * KEYBOARD_SEQ_MAX), advancing the state `st` holds. A printing key
 * is one byte; a navigation key is the escape sequence the Linux
 * console sends in its default mode (ESC [ A, ESC [ 3 ~, ...). A pure
 * function of the code and that state, which the interrupt thread
 * also calls with its own. */
#define KEYBOARD_SEQ_MAX 4           /* the longest sequence a key sends: ESC [ n ~ */
struct keyboard_state {
    bool shift;                      /* a shift key is held */
    bool caps;                       /* caps lock is on */
    bool extended;                   /* the last code was the 0xE0 prefix */
};
unsigned keyboard_decode(uint8_t code, struct keyboard_state *st, uint8_t out[KEYBOARD_SEQ_MAX]);
