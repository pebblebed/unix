/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The line discipline (devices/tty/ldisc.c, generated from
 * devices/tty/ldisc.lean): what a byte's arrival, a read, a flush and
 * a change of mode do to a terminal's input queue. Each is called
 * with the terminal's lock held (class tty) and runs from start to
 * finish under it; the theorems are devices/tty/ldisc_input.lean's and
 * ldisc_take.lean's, of a function run alone. */
#pragma once
#include <stdint.h>

struct tty;

/* One byte through the discipline: nonzero when a read may now
 * proceed; *sig the signal for the foreground group, 0 none. c is a
 * byte (below 256). TTY_INPUT_MAX instructions at most. */
uint64_t tty_ldisc_input(struct tty *t, uint64_t c, uint64_t *sig);
/* The bytes a read of n takes, into buf, or 0 with *ready 0 when it
 * must wait; expired says VTIME's timer has run out. */
uint64_t tty_ldisc_take(struct tty *t, uint8_t *buf, uint64_t n, uint64_t expired, uint64_t vmin, uint64_t vtime, uint64_t *ready);
/* The queue emptied. */
void tty_ldisc_flush(struct tty *t);
/* The queue after ICANON went from was to now. */
void tty_ldisc_mode(struct tty *t, uint64_t was, uint64_t now);
/* Nonzero when a read would not wait for input. */
uint64_t tty_ldisc_readable(struct tty *t);
