/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Kernel stacks: KSTACK_SIZE bytes mapped from arbitrary frames into a
 * slot of the stacks' slot arena (vm/slot_arena.h), a stretch of the
 * kernel virtual area, with an unmapped guard page below, so
 * an overrun faults (a double fault, reported on the CPU's reserved
 * stack) instead of smashing a neighbour. Trusted; vm/INVARIANTS.md,
 * "Kernel stacks". A stack is never handed to a device and its address
 * is never translated to a physical one (PLAN.md, 8b). Ready stacks sit
 * in a cache under a core lock, so taking one never blocks: the idle
 * thread creates threads at bring-up. */
#pragma once
#include <stdint.h>
#include "arch/x86_64/hal/page.h"

#define KSTACK_SIZE  16384                     /* bytes, whole pages */
#define KSTACK_PAGES (KSTACK_SIZE / PAGE_SIZE)
#define KSTACK_BOOT  40                        /* stacks mapped at boot; at least THREAD_CACHE_BOOT */
/* The arena's slots: one for every stack that can be out at once, the
 * boot's and one for each thread unit made after it (vm/INVARIANTS.md,
 * "The runs out at once"): kstack_slots = thread_cap + KSTACK_BOOT,
 * fixed by kstack_init from the boot's cap (threads/thread.h) and
 * never written again. KSTACK_SLOTS_MAX is the most it can be, the
 * size of the arena's two static arrays; THREADS_MAX is
 * threads/thread.h's. */
#define KSTACK_SLOTS_MAX (THREADS_MAX + KSTACK_BOOT)
extern uint64_t kstack_slots;

/* Boot CPU, after boot_mem_release (frames and the area's tables come
 * from the frame allocator) and thread_cap_init, and before
 * thread_cache_init: make the arena over one stretch of
 * kstack_slots * (KSTACK_PAGES + 1) pages from the region allocator,
 * never freed, and map KSTACK_BOOT stacks into the cache. */
void kstack_init(void);

/* The base of a stack no live thread has (its lowest address; the top
 * is base + KSTACK_SIZE; the guard page is below base), from the cache,
 * or newly mapped in a slot of the arena when the cache is empty and
 * the caller is a thread (threads/thread.h, thread_may_block); NULL
 * otherwise, or when the arena has no slot or memory is short. Core
 * lock: callable from idle. */
void *kstack_alloc(void);

/* Unmap a stack no thread will run on again (threads/INVARIANTS.md,
 * "Exit is terminal") as one batch through kva_unmap_run, one
 * shootdown, and return its frames, zeroed, and its slot. Thread
 * context. */
void kstack_free(void *base);

/* Stacks in the cache, for the boot harness; the arena's slots out,
 * now and at most so far, for the boot's line. */
extern uint64_t kstack_nfree;
extern uint64_t kstack_slots_out, kstack_slots_high;
