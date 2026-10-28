/* Copyright 2026 Pebblebed Management Company, LLC. */
#pragma once

/* Print a message and stop this CPU for good. */
__attribute__((noreturn, format(printf, 1, 2)))
void panic(const char *fmt, ...);
