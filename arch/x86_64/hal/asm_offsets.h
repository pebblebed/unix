/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Offsets the assembly reads through %gs: fields of struct ccb
 * (scheduler/ccb.h, which includes this file and asserts each). The
 * syscall entry (hal/user_entry.S) runs before it has a stack it can
 * trust, so these are the only words it may touch. */
#pragma once

#define CCB_KSTACK_TOP 144      /* the current thread's kernel stack top: rsp on entry from user mode */
#define CCB_USER_RSP   152      /* the user rsp the syscall entry parks while it switches stacks */
