/* Copyright 2026 Pebblebed Management Company, LLC. */
/* What the generated terminal entry (devices/tty/tty_io.c, from
 * tty_io.lean) calls beside the lock and the discipline, trusted
 * (arch/x86_64/INVARIANTS.md): tty_wake_readers(t) counts the
 * terminal's sequence word up under the sleep queue's lock and wakes
 * the channel and the poll queue (devices/tty/tty.c; to the model one
 * step, the count: devices/tty/ldisc_wait.lean, `wakeS`);
 * proc_send_pgrp(pgid, sig) delivers the signal to every process of
 * the group (proc/proc.c), and is to the model a call with no effect
 * on the terminal. */
#pragma once
#include <stdint.h>
#include "proc/proc.h"

struct tty;

void tty_wake_readers(struct tty *t);
