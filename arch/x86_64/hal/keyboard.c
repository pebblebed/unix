/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The PS/2 keyboard (hal/keyboard.h). Trusted; axiom in
 * arch/x86_64/INVARIANTS.md ("hal/keyboard.c"). The second device
 * interrupt, the serial port's shape (hal/serial.c): the 8042
 * controller raises ISA IRQ 1 while its output buffer holds a byte;
 * the stub does one thing, handoff_post to the keyboard interrupt
 * thread (time/handoff.c, the proved stub-to-thread handoff), then
 * acknowledges, reading no register. The thread, pinned to that CPU
 * as the handoff requires, drains the controller's output buffer
 * (status port bit 0 set), translates each set-1 scan code to a
 * character through the line discipline's input (devices/tty/tty.c)
 * and blocks on the handoff flag. The controller holds IRQ 1 while a
 * byte waits, so a scan code that arrives during the drain is taken
 * by the same drain or raises the line again, and the handoff's
 * theorem says the post is never lost.
 *
 * The scan codes are set 1 (the 8042 translates the keyboard's set 2
 * to set 1 by default): a make code 0x01..0x58, its break code the
 * make code with bit 7 set. keyboard_decode is the translation, a
 * pure function of the code and the shift and caps state, so the boot
 * self-test drives it with a fixed sequence (start.c). Only the keys
 * a shell needs are mapped; an unmapped code gives no character. The
 * extended codes (0xE0 prefix: the arrows, the keypad) are dropped,
 * their prefix swallowing the next code. */
#include <stddef.h>
#include "arch/x86_64/hal/keyboard.h"
#include "arch/x86_64/hal/portio_prims.h"
#include "arch/x86_64/hal/cpu_prims.h"
#include "arch/x86_64/hal/apic.h"
#include "arch/x86_64/hal/ioapic.h"
#include "arch/x86_64/hal/trap.h"
#include "scheduler/sched.h"
#include "scheduler/ccb.h"
#include "threads/thread.h"
#include "threads/thread_prims.h"
#include "time/handoff.h"
#include "devices/console/console.h"
#include "lib/panic.h"

#define KBD_IRQ      1
#define KBD_DATA     0x60            /* the controller's output buffer */
#define KBD_STATUS   0x64            /* bit 0: a byte is ready to read */
#define KBD_STAT_OBF 0x01

/* Scan codes (set 1). The modifiers and the keys that are not a
 * printing character. */
#define SC_LSHIFT 0x2A
#define SC_RSHIFT 0x36
#define SC_CAPS   0x3A
#define SC_EXTEND 0xE0
#define SC_BREAK  0x80

/* The unshifted and shifted character of each make code 0x00..0x58,
 * 0 where there is none. Enter is '\n', backspace 0x08, tab '\t',
 * space ' '. */
static const char base[0x59] = {
    [0x01] = 27,    /* escape */
    [0x02] = '1', [0x03] = '2', [0x04] = '3', [0x05] = '4', [0x06] = '5',
    [0x07] = '6', [0x08] = '7', [0x09] = '8', [0x0A] = '9', [0x0B] = '0',
    [0x0C] = '-', [0x0D] = '=', [0x0E] = '\b', [0x0F] = '\t',
    [0x10] = 'q', [0x11] = 'w', [0x12] = 'e', [0x13] = 'r', [0x14] = 't',
    [0x15] = 'y', [0x16] = 'u', [0x17] = 'i', [0x18] = 'o', [0x19] = 'p',
    [0x1A] = '[', [0x1B] = ']', [0x1C] = '\n', [0x1E] = 'a', [0x1F] = 's',
    [0x20] = 'd', [0x21] = 'f', [0x22] = 'g', [0x23] = 'h', [0x24] = 'j',
    [0x25] = 'k', [0x26] = 'l', [0x27] = ';', [0x28] = '\'', [0x29] = '`',
    [0x2B] = '\\', [0x2C] = 'z', [0x2D] = 'x', [0x2E] = 'c', [0x2F] = 'v',
    [0x30] = 'b', [0x31] = 'n', [0x32] = 'm', [0x33] = ',', [0x34] = '.',
    [0x35] = '/', [0x39] = ' ',
};
static const char shift[0x59] = {
    [0x02] = '!', [0x03] = '@', [0x04] = '#', [0x05] = '$', [0x06] = '%',
    [0x07] = '^', [0x08] = '&', [0x09] = '*', [0x0A] = '(', [0x0B] = ')',
    [0x0C] = '_', [0x0D] = '+', [0x0E] = '\b', [0x0F] = '\t',
    [0x10] = 'Q', [0x11] = 'W', [0x12] = 'E', [0x13] = 'R', [0x14] = 'T',
    [0x15] = 'Y', [0x16] = 'U', [0x17] = 'I', [0x18] = 'O', [0x19] = 'P',
    [0x1A] = '{', [0x1B] = '}', [0x1C] = '\n', [0x1E] = 'A', [0x1F] = 'S',
    [0x20] = 'D', [0x21] = 'F', [0x22] = 'G', [0x23] = 'H', [0x24] = 'J',
    [0x25] = 'K', [0x26] = 'L', [0x27] = ':', [0x28] = '"', [0x29] = '~',
    [0x2B] = '|', [0x2C] = 'Z', [0x2D] = 'X', [0x2E] = 'C', [0x2F] = 'V',
    [0x30] = 'B', [0x31] = 'N', [0x32] = 'M', [0x33] = '<', [0x34] = '>',
    [0x35] = '?', [0x39] = ' ',
};

static bool is_letter(char c) { return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z'); }

char keyboard_decode(uint8_t code, bool *shiftp, bool *caps)
{
    static bool extended;                        /* the state within the thread; the self-test's is its own */
    if (code == SC_EXTEND) {
        extended = true;
        return 0;
    }
    if (extended) {                              /* an extended key: swallow its make or break code */
        extended = false;
        return 0;
    }
    bool brk = (code & SC_BREAK) != 0;
    uint8_t make = code & ~(uint8_t)SC_BREAK;
    if (make == SC_LSHIFT || make == SC_RSHIFT) {
        *shiftp = !brk;
        return 0;
    }
    if (make == SC_CAPS) {
        if (!brk)
            *caps = !*caps;                      /* toggles on press */
        return 0;
    }
    if (brk || make >= 0x59)
        return 0;
    char c = *shiftp ? shift[make] : base[make];
    if (*caps && is_letter(c))                   /* caps lock inverts a letter's case */
        c = *shiftp ? base[make] : shift[make];
    return c;
}

/* --- The receive thread --------------------------------------------- */

static uint64_t kbd_pending;                     /* the handoff flag */
static struct thread *kbd_thread;
static void (*kbd_deliver)(uint8_t c);

static void kbd_stub(struct trap_frame *f)
{
    (void)f;
    if (kbd_thread != THREAD_NONE)
        handoff_post(&kbd_pending, kbd_thread);
    apic_eoi();
}

static void kbd_drain(void *arg)
{
    (void)arg;
    static bool shiftdown, caps;
    while (inb(KBD_STATUS) & KBD_STAT_OBF) {
        char c = keyboard_decode(inb(KBD_DATA), &shiftdown, &caps);
        if (c != 0)
            kbd_deliver((uint8_t)c);
    }
}

static void kbd_thread_main(void *arg)
{
    (void)arg;
    handoff_loop(&kbd_pending, kbd_drain, NULL);
}

void keyboard_init(void (*deliver)(uint8_t c))
{
    kbd_deliver = deliver;
    intr_register(VECTOR_KEYBOARD, kbd_stub);
    kbd_thread = thread_create_pinned("keyboard", kbd_thread_main, NULL, KEYBOARD_PRIO);
    while (inb(KBD_STATUS) & KBD_STAT_OBF)        /* drop any byte left from firmware before the line is routed */
        (void)inb(KBD_DATA);
    ioapic_route(KBD_IRQ, VECTOR_KEYBOARD, (uint32_t)this_ccb()->apic_id);
    printk("keyboard: receive on irq %u, vector %u, cpu %lu, thread %lu\n", KBD_IRQ, VECTOR_KEYBOARD, cpu_id(),
           thread_tid(kbd_thread));
}
