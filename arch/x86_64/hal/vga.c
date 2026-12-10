/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Text-mode (VGA) console: 80x25 cells of (char, attribute) at
 * physical 0xB8000, reached through the kernel's high mapping.
 * Trusted; axiom in arch/x86_64/INVARIANTS.md ("hal/vga.c").
 *
 * A RAM shadow mirrors 0xB8000 so scroll shifts in RAM and flushes
 * 500 64-bit stores to VGA MMIO with zero VGA MMIO reads. The
 * hardware CRTC cursor (ports 0x3D4/0x3D5) is updated once per
 * console write by vga_flush() (called from console_flush() at the
 * end of vprintk() and console_write(), under console_lock on normal
 * paths and unlocked on panic) instead of once per character in
 * vga_putc(). Under KVM every MMIO/port access exits the guest: a
 * scrolling 80-character line was 1,920 VGA reads, 2,080 VGA writes
 * and 320 CRTC outbs, and is now 580 VGA writes and four CRTC outbs
 * (the measurements are in PLAN.md, PEB-1136).
 *
 * Panic safety: panic() stops the other CPUs with smp_stop_others()
 * and calls printk_nolock() / vprintk() without taking console_lock,
 * possibly interrupting a CPU mid-vga_putc(), mid-scroll() or
 * mid-vga_flush(). Every printing byte is written directly to both
 * shadow and 0xB8000, scroll() writes the entire shadow
 * unconditionally and drops row back to VGA_ROWS - 1 only after a
 * compiler barrier past the flush, and both vga_putc() and
 * vga_flush() clamp row and col on entry so an interrupted update
 * never indexes past the buffer, a half-finished scroll is
 * re-flushed cleanly, and vga_flush() writes all four CRTC registers
 * fresh. */
#include <stdint.h>
#include "arch/x86_64/hal/vga.h"
#include "arch/x86_64/hal/portio_prims.h"
#include "arch/x86_64/boot/layout.h"

#define VGA_PHYS       0xB8000
#define VGA_COLS       80
#define VGA_ROWS       25
#define VGA_CELLS      (VGA_ROWS * VGA_COLS)
#define VGA_QWORDS     (VGA_CELLS / 4)
#define VGA_ROW_QWORDS (VGA_COLS / 4)
#define VGA_ATTR       0x07               /* light grey on black */
#define CRTC_INDEX     0x3D4
#define CRTC_DATA      0x3D5
#define CRTC_CURSOR_HI 0x0E
#define CRTC_CURSOR_LO 0x0F

#define vga   ((volatile uint16_t *)(KERNEL_VMA + VGA_PHYS))
#define vga64 ((volatile uint64_t *)(KERNEL_VMA + VGA_PHYS))

static union {
    uint16_t cells[VGA_CELLS];
    uint64_t qwords[VGA_QWORDS];
} shadow;
_Static_assert(sizeof shadow.cells == sizeof shadow.qwords, "VGA_CELLS must be a multiple of 4");

static unsigned row, col;

static uint16_t cell(char c) { return (uint16_t)((VGA_ATTR << 8) | (uint8_t)c); }

static uint64_t blank_qword(void)
{
    uint64_t w = cell(' ');
    w |= w << 16;
    w |= w << 32;
    return w;
}

static void move_cursor(void)
{
    unsigned pos = row * VGA_COLS + col;
    outb(CRTC_INDEX, CRTC_CURSOR_HI);
    outb(CRTC_DATA, (uint8_t)(pos >> 8));
    outb(CRTC_INDEX, CRTC_CURSOR_LO);
    outb(CRTC_DATA, (uint8_t)pos);
}

static void flush_shadow(void)
{
    for (unsigned i = 0; i < VGA_QWORDS; i++)
        vga64[i] = shadow.qwords[i];
}

static void scroll(void)
{
    for (unsigned i = 0; i < (VGA_ROWS - 1) * VGA_ROW_QWORDS; i++)
        shadow.qwords[i] = shadow.qwords[i + VGA_ROW_QWORDS];
    uint64_t blank4 = blank_qword();
    for (unsigned i = (VGA_ROWS - 1) * VGA_ROW_QWORDS; i < VGA_QWORDS; i++)
        shadow.qwords[i] = blank4;
    flush_shadow();
    /* Keep row >= VGA_ROWS until the full screen has been flushed to
     * 0xB8000, so a panic interrupting scroll() sees row >= VGA_ROWS
     * and re-flushes shadow cleanly before writing the panic line. */
    __asm__ volatile("" ::: "memory");
    row = VGA_ROWS - 1;
}

void vga_init(void)
{
    uint64_t blank4 = blank_qword();
    for (unsigned i = 0; i < VGA_QWORDS; i++)
        shadow.qwords[i] = blank4;
    flush_shadow();
    __asm__ volatile("" ::: "memory");
    row = col = 0;
    move_cursor();
}

void vga_putc(char c)
{
    if (col >= VGA_COLS) {
        col = 0;
        row++;
    }
    if (row >= VGA_ROWS)
        scroll();

    if (c == '\n') {
        col = 0;
        row++;
    } else {
        uint16_t v = cell(c);
        unsigned idx = row * VGA_COLS + col;
        shadow.cells[idx] = v;
        vga[idx] = v;
        if (++col == VGA_COLS) {
            col = 0;
            row++;
        }
    }
    if (row >= VGA_ROWS)
        scroll();
}

void vga_flush(void)
{
    if (col >= VGA_COLS) {
        col = 0;
        row++;
    }
    if (row >= VGA_ROWS)
        scroll();
    move_cursor();
}
