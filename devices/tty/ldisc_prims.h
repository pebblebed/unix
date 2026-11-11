/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The line discipline's one primitive (devices/tty/ldisc.lean, "The
 * echo"; arch/x86_64/INVARIANTS.md, "devices/tty/ldisc_prims.h"):
 * trusted. tty_emit writes one token to the terminal's output: a
 * value below 256 is that byte; TTY_EMIT_ERASE is backspace, space,
 * backspace; TTY_EMIT_CARET + c is the two characters ^ and c with
 * bit 6 flipped (^C for 3, ^? for 127). It is implemented in
 * devices/tty/tty.c over the console multiplexer and touches no word
 * of the terminal's queue. */
#pragma once
#include <stdint.h>

struct tty;

#define TTY_EMIT_ERASE 256
#define TTY_EMIT_CARET 512

void tty_emit(struct tty *t, uint64_t tok);
