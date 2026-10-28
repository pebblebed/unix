/* Copyright 2026 Pebblebed Management Company, LLC. */
/* 16550 UART on COM1. Trusted; polled; used from boot onward. */
#include "arch/x86_64/hal/serial.h"
#include "arch/x86_64/hal/portio_prims.h"
#include "arch/x86_64/hal/cpu_prims.h"

#define COM1 0x3F8
#define REG_DATA  0
#define REG_IER   1
#define REG_DLL   0
#define REG_DLM   1
#define REG_FCR   2
#define REG_LCR   3
#define REG_MCR   4
#define REG_LSR   5

#define LCR_DLAB  0x80
#define LCR_8N1   0x03
#define FCR_ENABLE_CLEAR_14 0xC7
#define MCR_DTR_RTS_OUT2 0x0B
#define LSR_THRE  0x20

void serial_init(void)
{
    outb(COM1 + REG_IER, 0x00);          /* no interrupts */
    outb(COM1 + REG_LCR, LCR_DLAB);
    outb(COM1 + REG_DLL, 0x01);          /* 115200 baud */
    outb(COM1 + REG_DLM, 0x00);
    outb(COM1 + REG_LCR, LCR_8N1);
    outb(COM1 + REG_FCR, FCR_ENABLE_CLEAR_14);
    outb(COM1 + REG_MCR, MCR_DTR_RTS_OUT2);
}

void serial_putc(char c)
{
    if (c == '\n')
        serial_putc('\r');
    while ((inb(COM1 + REG_LSR) & LSR_THRE) == 0)
        pause();
    outb(COM1 + REG_DATA, (uint8_t)c);
}
