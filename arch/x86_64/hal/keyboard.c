/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The PS/2 keyboard (hal/keyboard.h). Trusted; axiom in
 * arch/x86_64/INVARIANTS.md ("hal/keyboard.c"). The second device
 * interrupt, the serial port's shape (hal/serial.c): the 8042
 * controller raises ISA IRQ 1 while its output buffer holds a byte;
 * the stub does one thing, handoff_post to the keyboard interrupt
 * thread (time/handoff.c, the proved stub-to-thread handoff), then
 * acknowledges, reading no register. The thread, pinned to that CPU
 * as the handoff requires, drains the controller's output buffer
 * (status port bit 0 set), translates each set-1 scan code to the
 * bytes its key sends, handed in order to the line discipline's input
 * (devices/tty/tty.c), and blocks on the handoff flag. The controller
 * holds IRQ 1 while a byte waits, so a scan code that arrives during
 * the drain is taken by the same drain or raises the line again, and
 * the handoff's theorem says the post is never lost.
 *
 * The scan codes are set 1 (the 8042 translates the keyboard's set 2
 * to set 1 by default): a make code 0x01..0x58, its break code the
 * make code with bit 7 set. keyboard_decode is the translation, a
 * pure function of the code and the decoder's state (shift, caps, an
 * 0xE0 just seen), so the boot self-test drives it with a fixed
 * sequence (start.c). A key sends what the Linux console sends in its
 * default mode, US layout: a printing key its character; an extended
 * key (the 0xE0 prefix, then its code) an arrow's ESC [ A..D or a
 * navigation key's ESC [ n ~, the keypad's Enter and slash their
 * characters; the numeric keypad's own codes, NumLock taken as off
 * (as at boot), the navigation key of the same legend, its operators
 * their characters, its 5 nothing. The "fake shifts" the controller
 * wraps around an extended key (0xE0 then a shift's make or break)
 * and an extended break send nothing and leave the shift alone.
 * Only the keys a shell needs are mapped; an unmapped code, Ctrl and
 * Alt among them, either hand, sends nothing. */
#include <stddef.h>
#include "arch/x86_64/hal/keyboard.h"
#include "arch/x86_64/hal/portio_prims.h"
#include "arch/x86_64/hal/cpu_prims.h"
#include "arch/x86_64/hal/apic.h"
#include "arch/x86_64/hal/ioapic.h"
#include "arch/x86_64/hal/trap.h"
#include "concurrency/corelock_prims.h"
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

/* The sequences of the navigation keys, as the Linux console sends
 * them in its default mode (cursor keys not in application mode).
 * None is longer than KEYBOARD_SEQ_MAX. */
#define SEQ_UP     "\033[A"
#define SEQ_DOWN   "\033[B"
#define SEQ_RIGHT  "\033[C"
#define SEQ_LEFT   "\033[D"
#define SEQ_HOME   "\033[1~"
#define SEQ_INSERT "\033[2~"
#define SEQ_DELETE "\033[3~"
#define SEQ_END    "\033[4~"
#define SEQ_PGUP   "\033[5~"
#define SEQ_PGDN   "\033[6~"

/* What each code after the 0xE0 prefix sends, 0 where nothing. */
static const char *const ext_seq[0x59] = {
    [0x48] = SEQ_UP,   [0x50] = SEQ_DOWN,   [0x4D] = SEQ_RIGHT,  [0x4B] = SEQ_LEFT,
    [0x47] = SEQ_HOME, [0x52] = SEQ_INSERT, [0x53] = SEQ_DELETE, [0x4F] = SEQ_END,
    [0x49] = SEQ_PGUP, [0x51] = SEQ_PGDN,
    [0x1C] = "\n",                               /* keypad Enter */
    [0x35] = "/",                                /* keypad slash */
};

/* What each numeric keypad code sends with NumLock off, 0 where
 * nothing (the 5, 0x4C). */
static const char *const pad_seq[0x59] = {
    [0x47] = SEQ_HOME, [0x48] = SEQ_UP,     [0x49] = SEQ_PGUP,
    [0x4B] = SEQ_LEFT, [0x4D] = SEQ_RIGHT,
    [0x4F] = SEQ_END,  [0x50] = SEQ_DOWN,   [0x51] = SEQ_PGDN,
    [0x52] = SEQ_INSERT, [0x53] = SEQ_DELETE,
    [0x37] = "*", [0x4A] = "-", [0x4E] = "+",
};

static bool is_letter(char c) { return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z'); }

static unsigned send(const char *seq, uint8_t out[KEYBOARD_SEQ_MAX])
{
    unsigned n = 0;
    while (seq[n] != 0 && n < KEYBOARD_SEQ_MAX) {
        out[n] = (uint8_t)seq[n];
        n++;
    }
    return n;
}

unsigned keyboard_decode(uint8_t code, struct keyboard_state *st, uint8_t out[KEYBOARD_SEQ_MAX])
{
    if (code == SC_EXTEND) {
        st->extended = true;
        return 0;
    }
    bool brk = (code & SC_BREAK) != 0;
    uint8_t make = code & ~(uint8_t)SC_BREAK;
    if (st->extended) {                          /* the code after 0xE0 */
        st->extended = false;
        if (brk || make >= 0x59 || ext_seq[make] == 0)
            return 0;                            /* a break, a fake shift, an unmapped key */
        return send(ext_seq[make], out);
    }
    if (make == SC_LSHIFT || make == SC_RSHIFT) {
        st->shift = !brk;
        return 0;
    }
    if (make == SC_CAPS) {
        if (!brk)
            st->caps = !st->caps;                /* toggles on press */
        return 0;
    }
    if (brk || make >= 0x59)
        return 0;
    if (pad_seq[make] != 0)
        return send(pad_seq[make], out);
    char c = st->shift ? shift[make] : base[make];
    if (st->caps && is_letter(c))                /* caps lock inverts a letter's case */
        c = st->shift ? base[make] : shift[make];
    if (c == 0)
        return 0;
    out[0] = (uint8_t)c;
    return 1;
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
    static struct keyboard_state st;             /* the thread's own; the self-test's is its own */
    while (inb(KBD_STATUS) & KBD_STAT_OBF) {
        uint8_t seq[KEYBOARD_SEQ_MAX];
        unsigned n = keyboard_decode(inb(KBD_DATA), &st, seq);
        for (unsigned i = 0; i < n; i++)         /* a key's bytes, in order */
            kbd_deliver(seq[i]);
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
    while (inb(KBD_STATUS) & KBD_STAT_OBF)        /* drop any byte left from firmware before the line is routed */
        (void)inb(KBD_DATA);
    /* The thread pinned to this CPU and the line routed to this CPU,
     * with no preemption between, as the serial's (PEB-1167). */
    preempt_disable();
    kbd_thread = thread_create_pinned("keyboard", kbd_thread_main, NULL, KEYBOARD_PRIO);
    uint64_t cpu = cpu_id();
    ioapic_route(KBD_IRQ, VECTOR_KEYBOARD, (uint32_t)this_ccb()->apic_id);
    preempt_enable();
    printk("keyboard: receive on irq %u, vector %u, cpu %lu, thread %lu\n", KBD_IRQ, VECTOR_KEYBOARD, cpu,
           thread_tid(kbd_thread));
}
