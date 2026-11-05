/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The system-call surface: numbers, bounds and the error convention,
 * as the dispatcher emitted from syscall/dispatch.lean spells them
 * (syscall/INVARIANTS.md). Numbers and errno values are Linux x86_64's,
 * since the binaries are Linux's. */
#pragma once
#include <stdint.h>

/* Numbers (Linux x86_64). */
#define SYS_write   1
#define SYS_exit    60

/* The most bytes one write takes; the dispatcher refuses longer
 * requests with EFAULT rather than copying in pieces, until files
 * (item 13) give write a real sink. */
#define SYS_WRITE_MAX 256

/* errno values (Linux), and the return convention: an error is the
 * negated errno as an unsigned word, the top 4096 values. */
#define EFAULT 14
#define ENOSYS 38
#define ERR(e) ((uint64_t)-(e))

/* The dispatcher (syscall/dispatch.c, emitted). Called by the HAL's
 * syscall entry in the calling thread's context, interrupts enabled,
 * with the user's rax, rdi, rsi, rdx; its result goes back in rax. */
uint64_t syscall_dispatch(uint64_t nr, uint64_t a0, uint64_t a1, uint64_t a2);
