/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Kernel stacks. Trusted; memory_management/INVARIANTS.md, "Kernel
 * stacks". For now a pool of KSTACK_POOL physically contiguous stacks
 * carved from the boot allocator, under a core lock, so a stack can
 * be taken from any thread or idle context and never blocks. PLAN.md
 * item 9 replaces the pool with stacks mapped from arbitrary frames
 * with a guard page below each; this interface stays. */
#pragma once
#include <stdint.h>

#define KSTACK_SIZE 16384            /* bytes, a multiple of FRAME_SIZE */
#define KSTACK_POOL 128              /* stacks in the boot pool */

/* Boot CPU, after boot_mem_init and before boot_mem_release: carve
 * the pool. */
void kstack_init(void);

/* The base of a free stack (its lowest address; the top is base +
 * KSTACK_SIZE), or NULL when the pool is empty. Core lock: callable
 * with preemption enabled from any thread or idle context, never from
 * a stub. */
void *kstack_alloc(void);

/* Return a stack no thread will run on again (threads/INVARIANTS.md,
 * "Exit is terminal"). */
void kstack_free(void *base);

/* Stacks free, for the boot harness. */
extern uint64_t kstack_nfree;
