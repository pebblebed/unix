/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Context switch. Trusted; ctx.S. Axiom in arch/x86_64/INVARIANTS.md. */
#pragma once
#include <stddef.h>
#include <stdint.h>

/* Save callee-saved state and the stack pointer of the caller into
 * *save_rsp, switch to the stack at new_rsp, restore, return there. */
void ctx_switch(uint64_t *save_rsp, uint64_t new_rsp);

/* Lay out a new thread's stack so that ctx_switch to it lands in
 * thread_start(entry, arg) with an aligned stack. Returns the rsp. */
uint64_t ctx_stack_init(void *stack, size_t size, void (*entry)(void *), void *arg);
