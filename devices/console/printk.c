/* Copyright 2026 Pebblebed Management Company, LLC. */
/* printk and the console multiplexer. Trusted; architecture-independent.
 * The console write is emitted (console_io.c, from printk.lean). */
#include <stdarg.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "devices/console/console.h"
#include "devices/console/console_io_prims.h"
#include "concurrency/corelock.h"

#define MAX_CONSOLES 4

/* One message at a time across CPUs. Lock class console,
 * concurrency/LOCKORDER. Taken for the whole of one printk, so lines
 * from different CPUs do not interleave characters; console_write
 * (console_io.c, emitted from printk.lean) takes it for its n bytes. */
struct corelock console_lock = CORELOCK_INIT;

static console_putc_fn consoles[MAX_CONSOLES];
static console_flush_fn flushes[MAX_CONSOLES];
static unsigned nconsoles;

bool console_register(console_putc_fn putc, console_flush_fn flush)
{
    if (nconsoles == MAX_CONSOLES)
        return false;
    consoles[nconsoles] = putc;
    flushes[nconsoles] = flush;
    nconsoles++;
    return true;
}

/* One byte to every registered console, in registration order. */
void console_emit(char c)
{
    for (unsigned i = 0; i < nconsoles; i++)
        consoles[i](c);
}

/* Flush every registered console that provides a flush callback, in
 * registration order. Called at the end of vprintk() and
 * console_write() (under console_lock on normal paths; unlocked in
 * panic / exception dumps). */
void console_flush(void)
{
    for (unsigned i = 0; i < nconsoles; i++)
        if (flushes[i] != NULL)
            flushes[i]();
}

static int emit(char c)
{
    console_emit(c);
    return 1;
}

static int emit_str(const char *s)
{
    int n = 0;
    for (; *s; s++)
        n += emit(*s);
    return n;
}

/* Print v in the given base, right-aligned in a field of `width`
 * characters padded with `pad`; a leading '-' is counted in the width
 * and precedes zero padding. */
static int emit_unsigned(unsigned long long v, unsigned base,
                         bool negative, unsigned width, char pad)
{
    char buf[sizeof v * 8 + 1];
    unsigned i = sizeof buf;
    int n = 0;
    buf[--i] = '\0';
    do {
        unsigned d = (unsigned)(v % base);
        buf[--i] = (char)(d < 10 ? '0' + d : 'a' + d - 10);
        v /= base;
    } while (v);
    unsigned len = (unsigned)(sizeof buf - 1 - i) + (negative ? 1 : 0);
    if (negative && pad == '0')
        n += emit('-');
    for (; len < width; len++)
        n += emit(pad);
    if (negative && pad != '0')
        n += emit('-');
    n += emit_str(&buf[i]);
    return n;
}

enum length { L_INT, L_LONG, L_LLONG, L_SIZE };

int printk(const char *fmt, ...)
{
    va_list ap;
    va_start(ap, fmt);
    corelock_acquire(&console_lock);
    int n = vprintk(fmt, ap);
    corelock_release(&console_lock);
    va_end(ap);
    return n;
}

int printk_nolock(const char *fmt, ...)
{
    va_list ap;
    va_start(ap, fmt);
    int n = vprintk(fmt, ap);
    va_end(ap);
    return n;
}

int vprintk(const char *fmt, va_list ap)
{
    int n = 0;

    for (; *fmt; fmt++) {
        if (*fmt != '%') {
            n += emit(*fmt);
            continue;
        }
        fmt++;
        char pad = ' ';
        unsigned width = 0;
        if (*fmt == '0') {
            pad = '0';
            fmt++;
        }
        while (*fmt >= '0' && *fmt <= '9')
            width = width * 10 + (unsigned)(*fmt++ - '0');
        enum length len = L_INT;
        for (;;) {
            if (*fmt == 'l')
                len = len == L_LONG ? L_LLONG : L_LONG;
            else if (*fmt == 'z')
                len = L_SIZE;
            else
                break;
            fmt++;
        }
        switch (*fmt) {
        case 'c':
            n += emit((char)va_arg(ap, int));
            break;
        case 's': {
            const char *s = va_arg(ap, const char *);
            n += emit_str(s ? s : "(null)");
            break;
        }
        case 'd':
        case 'i': {
            long long v = len == L_INT   ? va_arg(ap, int)
                        : len == L_LONG  ? va_arg(ap, long)
                        : len == L_SIZE  ? (long long)va_arg(ap, size_t)
                                         : va_arg(ap, long long);
            if (v < 0)
                n += emit_unsigned(-(unsigned long long)v, 10, true, width, pad);
            else
                n += emit_unsigned((unsigned long long)v, 10, false, width, pad);
            break;
        }
        case 'u':
        case 'x': {
            unsigned long long v = len == L_INT  ? va_arg(ap, unsigned)
                                 : len == L_LONG ? va_arg(ap, unsigned long)
                                 : len == L_SIZE ? va_arg(ap, size_t)
                                                 : va_arg(ap, unsigned long long);
            n += emit_unsigned(v, *fmt == 'x' ? 16 : 10, false, width, pad);
            break;
        }
        case 'p':
            n += emit_str("0x");
            n += emit_unsigned((uintptr_t)va_arg(ap, void *), 16, false, 16, '0');
            break;
        case '%':
            n += emit('%');
            break;
        case '\0':
            fmt--;              /* leave the loop on the terminator */
            break;
        default:
            n += emit('%');
            n += emit(*fmt);
            break;
        }
    }
    console_flush();
    return n;
}
