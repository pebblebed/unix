/* printk and the console multiplexer. Trusted; architecture-independent. */
#include <stdarg.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "devices/console/console.h"

#define MAX_CONSOLES 4

static console_putc_fn consoles[MAX_CONSOLES];
static unsigned nconsoles;

bool console_register(console_putc_fn putc)
{
    if (nconsoles == MAX_CONSOLES)
        return false;
    consoles[nconsoles++] = putc;
    return true;
}

static int emit(char c)
{
    for (unsigned i = 0; i < nconsoles; i++)
        consoles[i](c);
    return 1;
}

static int emit_str(const char *s)
{
    int n = 0;
    for (; *s; s++)
        n += emit(*s);
    return n;
}

/* Print v in the given base; digits are emitted most significant first. */
static int emit_unsigned(unsigned long long v, unsigned base)
{
    char buf[sizeof v * 8 + 1];
    unsigned i = sizeof buf;
    buf[--i] = '\0';
    do {
        unsigned d = (unsigned)(v % base);
        buf[--i] = (char)(d < 10 ? '0' + d : 'a' + d - 10);
        v /= base;
    } while (v);
    return emit_str(&buf[i]);
}

enum length { L_INT, L_LONG, L_LLONG, L_SIZE };

int printk(const char *fmt, ...)
{
    va_list ap;
    int n = 0;

    va_start(ap, fmt);
    for (; *fmt; fmt++) {
        if (*fmt != '%') {
            n += emit(*fmt);
            continue;
        }
        fmt++;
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
            if (v < 0) {
                n += emit('-');
                n += emit_unsigned(-(unsigned long long)v, 10);
            } else {
                n += emit_unsigned((unsigned long long)v, 10);
            }
            break;
        }
        case 'u':
        case 'x': {
            unsigned long long v = len == L_INT  ? va_arg(ap, unsigned)
                                 : len == L_LONG ? va_arg(ap, unsigned long)
                                 : len == L_SIZE ? va_arg(ap, size_t)
                                                 : va_arg(ap, unsigned long long);
            n += emit_unsigned(v, *fmt == 'x' ? 16 : 10);
            break;
        }
        case 'p':
            n += emit_str("0x");
            n += emit_unsigned((uintptr_t)va_arg(ap, void *), 16);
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
    va_end(ap);
    return n;
}
