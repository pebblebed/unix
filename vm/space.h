/* Copyright 2026 Pebblebed Management Company, LLC. */
/* An address space as the HAL and the TLB model see it: a root and
 * the CPU set (vm/INVARIANTS.md, "CPU set of a space" and "Address
 * spaces"; tlb.lean's `root` and `cpuset`). space.c (trusted) makes
 * and unmakes one; its user half's mappings are the emitted vm code's
 * (PLAN.md, item 9, the address-space stages). */
#pragma once
#include <stdint.h>

struct frame;

struct space {
    uint64_t root;      /* physical address of the top-level table; what the HAL loads */
    uint64_t cpus;      /* bit c set while CPU c may hold this space's non-global pairs:
                           set before c loads root, cleared after c loads another
                           (space_switch, arch/x86_64/hal/mmu.c) */
    struct frame *root_frame;   /* the root's frame; FRAME_NONE for kernel_space, whose root is static */
};

/* A new space: a root whose kernel half is the kernel's and whose user
 * half is empty, in no CPU's set. NULL when memory is short. Thread
 * context. */
struct space *space_create(void);

/* Unmake a space no CPU has loaded (its set is empty) and whose user
 * half is empty again; tlb.lean's destroy step when it exists (PLAN.md,
 * item 9, stage C), the root page then in no TLB. Panics otherwise.
 * Thread context. */
void space_destroy(struct space *S);

/* The one space until user spaces exist: the kernel tables hal/mmu.c
 * builds at boot. Defined there. */
extern struct space kernel_space;

/* The kernel half's CPU set: every CPU that has ever loaded a root,
 * since every root carries the kernel half. Bit c is set by CPU c's
 * first space_switch and never cleared. A kernel-half shootdown
 * targets this set. */
extern uint64_t kernel_cpus;
