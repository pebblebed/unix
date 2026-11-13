/* Copyright 2026 Pebblebed Management Company, LLC. */
/* What the generated console write (devices/console/console_io.c, from
 * printk.lean) calls beside the core lock, trusted (arch/x86_64/
 * INVARIANTS.md): console_emit(c) writes the byte to every registered
 * console in registration order (devices/console/printk.c; to the
 * model a step with no effect), and console_lock is the console's
 * lock, class console (concurrency/LOCKORDER), printk.c's, which
 * printk takes for the whole of one message. */
#pragma once
#include "concurrency/corelock.h"

extern struct corelock console_lock;

void console_emit(char c);
