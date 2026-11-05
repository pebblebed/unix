/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The trusted primitives of the emitted syscall/dispatch.c
 * (syscall/dispatch.lean names each by the text of its call);
 * arch/x86_64/INVARIANTS.md, "hal/user.c". */
#pragma once
#include <stdint.h>

/* write's sink: copy n bytes from the user range [p, p + n) through
 * a user-access site and print them. Precondition, proved at the one
 * call (dispatch.lean, site_checked): n <= SYS_WRITE_MAX and
 * p + n <= USER_TOP. Returns the number of bytes that could not be
 * copied, 0 when the whole range was mapped and readable. Runs in
 * thread context with no core lock held (arch/INVARIANTS.md, "User
 * memory access"). arch/x86_64/hal/user.c. */
uint64_t sys_write_user(uint64_t p, uint64_t n);

/* exit: end the calling thread with the status. Does not return.
 * arch/x86_64/hal/user.c. */
void sys_exit(uint64_t status) __attribute__((noreturn));
