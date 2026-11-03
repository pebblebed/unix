/* Copyright 2026 Pebblebed Management Company, LLC. */
/* An address space as the HAL and the TLB model see it: a root and
 * the CPU set (vm/INVARIANTS.md, "CPU set of a space"; tlb.lean's
 * `root` and `cpuset`). The mapping structures that give a page its
 * status are owed with the emitted vm code (PLAN.md, item 9). */
#pragma once
#include <stdint.h>

struct space {
    uint64_t root;      /* physical address of the top-level table; what the HAL loads */
    uint64_t cpus;      /* bit c set while CPU c may hold this space's non-global pairs:
                           set before c loads root, cleared after c loads another
                           (space_switch, arch/x86_64/hal/mmu.c) */
};

/* The one space until user spaces exist: the kernel tables hal/mmu.c
 * builds at boot. Defined there. */
extern struct space kernel_space;

/* The kernel half's CPU set: every CPU that has ever loaded a root,
 * since every root carries the kernel half. Bit c is set by CPU c's
 * first space_switch and never cleared. A kernel-half shootdown
 * targets this set. */
extern uint64_t kernel_cpus;
