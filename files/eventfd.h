/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Eventfds (files/eventfd.c, emitted; files/eventfd_alloc.c,
 * trusted): sys_eventfd2 makes one as an open file and installs it. */
#pragma once
#include <stdint.h>

#define EFD_SEMAPHORE 1                 /* refused: EINVAL (syscall/ABI.md) */
#define EFD_CLOEXEC   02000000          /* O_CLOEXEC */
#define EFD_NONBLOCK  04000             /* O_NONBLOCK */

uint64_t sys_eventfd2(uint64_t initval, uint64_t flags);
