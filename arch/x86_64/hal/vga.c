/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Text-mode (VGA) console: 80x25 cells of (char, attribute) at
 * physical 0xB8000, reached through the kernel's high mapping.
 * Trusted. */
#include <stdint.h>
#include "arch/x86_64/hal/vga.h"
#include "arch/x86_64/hal/portio_prims.h"
#include "arch/x86_64/boot/layout.h"

#define VGA_PHYS   0xB8000
#define VGA_COLS   80
#define VGA_ROWS   25
#define VGA_ATTR   0x07               /* light grey on black */
#define CRTC_INDEX 0x3D4
#define CRTC_DATA  0x3D5
#define CRTC_CURSOR_HI 0x0E
#define CRTC_CURSOR_LO 0x0F

#define vga ((volatile uint16_t *)(KERNEL_VMA + VGA_PHYS))
static unsigned row, col;

static uint16_t cell(char c) { return (uint16_t)((VGA_ATTR << 8) | (uint8_t)c); }

static void move_cursor(void)
{
    unsigned pos = row * VGA_COLS + col;
    outb(CRTC_INDEX, CRTC_CURSOR_HI);
    outb(CRTC_DATA, (uint8_t)(pos >> 8));
    outb(CRTC_INDEX, CRTC_CURSOR_LO);
    outb(CRTC_DATA, (uint8_t)pos);
}

static void scroll(void)
{
    for (unsigned i = 0; i < (VGA_ROWS - 1) * VGA_COLS; i++)
        vga[i] = vga[i + VGA_COLS];
    for (unsigned i = (VGA_ROWS - 1) * VGA_COLS; i < VGA_ROWS * VGA_COLS; i++)
        vga[i] = cell(' ');
    row = VGA_ROWS - 1;
}

void vga_init(void)
{
    for (unsigned i = 0; i < VGA_ROWS * VGA_COLS; i++)
        vga[i] = cell(' ');
    row = col = 0;
    move_cursor();
}

void vga_putc(char c)
{
    if (c == '\n') {
        col = 0;
        row++;
    } else {
        vga[row * VGA_COLS + col] = cell(c);
        if (++col == VGA_COLS) {
            col = 0;
            row++;
        }
    }
    if (row == VGA_ROWS)
        scroll();
    move_cursor();
}
