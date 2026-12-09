/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Console output. Any number of consoles may be registered; printk
 * writes each character to all of them, in registration order. */
#pragma once

typedef void (*console_putc_fn)(char);
typedef void (*console_flush_fn)(void);

/* Register a console (flush may be NULL). Returns false if the table is full. */
_Bool console_register(console_putc_fn putc, console_flush_fn flush);

/* Write n bytes as they are, under the console lock: the console
 * device's write (files/consdev.c). */
void console_write(const char *s, unsigned long n);

/* Minimal formatted output. Conversions: %c %s %d %i %u %x %p %%,
 * with l, ll and z length modifiers, an optional 0 flag and a field
 * width (e.g. %016lx). Returns characters written. */
int printk(const char *fmt, ...) __attribute__((format(printf, 1, 2)));
int vprintk(const char *fmt, __builtin_va_list ap);

/* printk without the console lock: for panic and the exception dump,
 * which may run on a CPU that already holds it. Output may interleave
 * with other CPUs'. Nowhere else. */
int printk_nolock(const char *fmt, ...) __attribute__((format(printf, 1, 2)));
