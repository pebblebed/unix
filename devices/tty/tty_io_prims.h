/* Copyright 2026 Pebblebed Management Company, LLC. */
/* What the generated terminal entries (devices/tty/tty_io.c, from
 * tty_io.lean and tty_rw.lean) call beside the lock and the discipline, trusted
 * (arch/x86_64/INVARIANTS.md): tty_wake_readers(t) counts the
 * terminal's sequence word up under the sleep queue's lock and wakes
 * the channel and the poll queue (devices/tty/tty.c; to the model one
 * step, the count: devices/tty/ldisc_wait.lean, `wakeS`);
 * proc_send_pgrp(pgid, sig) delivers the signal to every process of
 * the group (proc/proc.c), and is to the model a call with no effect
 * on the terminal. For tty_read: proc_tty_check(t, sig) (proc/proc.c)
 * answers 0 or the error a background caller returns with, its group
 * stopped; tty_now_ticks() is the clock VTIME is kept on;
 * tty_vtime_left is VTIME's timer, called under the terminal's lock,
 * reading t->len and writing only its caller's three words;
 * tty_wait_readers(t, seq, ticks) sleeps on the terminal's channel
 * while t->seq is seq, compared under the sleep queue's lock, for at
 * most ticks, and answers the sleep queue's reason (to the model: it
 * returns once the word differs, or earlier for any reason,
 * devices/tty/tty_rw.lean, `waitS`). All three are devices/tty/tty.c's. */
#pragma once
#include <stdint.h>
#include "proc/proc.h"

struct tty;

void tty_wake_readers(struct tty *t);
uint64_t tty_now_ticks(void);
uint64_t tty_vtime_left(struct tty *t, uint64_t vmin, uint64_t vtime, uint64_t start, uint64_t *seen,
                        uint64_t *mark, uint64_t *expired);
uint64_t tty_wait_readers(struct tty *t, uint64_t seq, uint64_t ticks);

/* tty_ioctl's copies, each under the terminal's lock (devices/tty/
 * tty.c): the termios out and in, the window size out and in, the
 * count of queued bytes out. To the model tty_set_termios stores the
 * twenty-one words the discipline reads (devices/tty/ldisc_lock.lean,
 * `storeTio`) from the caller's argument, and the others touch no
 * word of the model's. */
void tty_get_termios(struct tty *t, void *buf);
void tty_set_termios(struct tty *t, const void *buf);
void tty_get_winsize(struct tty *t, void *buf);
void tty_set_winsize(struct tty *t, const void *buf);
void tty_fionread(struct tty *t, void *buf);

/* tty_write's output (devices/tty/tty.c): the n bytes of buf to the
 * terminal's device, in order, under no lock of the terminal's; to
 * the model a step that touches no word of the model's. */
void tty_out(struct tty *t, const void *buf, uint64_t n);
