/* Copyright 2026 Pebblebed Management Company, LLC. */
/* An address space as the HAL and the TLB model see it: a root and
 * the CPU set (vm/INVARIANTS.md, "CPU set of a space" and "Address
 * spaces"; tlb.lean's `root` and `cpuset`). space.c (trusted) makes
 * and unmakes one; its user half's mappings are the emitted vm code's
 * (PLAN.md, item 9, the address-space stages). */
#pragma once
#include <stdint.h>
#include "concurrency/adaptive.h"

struct frame;

/* The longest batch space_unmap_run takes: the record's capacity. */
#define SPACE_RUN_MAX 16

/* A space's in-flight record: the frames the batch in flight has
 * detached, frame[0..n). tlb.lean's detached status for the space's
 * user half, concrete (space.lean). */
struct space_op {
    uint64_t n;
    struct frame *frame[SPACE_RUN_MAX];
};

struct space {
    uint64_t root;      /* physical address of the top-level table; what the HAL loads */
    uint64_t cpus;      /* bit c set while CPU c may hold this space's non-global pairs:
                           set before c loads root, cleared after c loads another
                           (space_switch, arch/x86_64/hal/mmu.c) */
    struct frame *root_frame;   /* the root's frame; FRAME_NONE for kernel_space, whose root is static */
    struct adaptive lock;       /* serialises the user half's mappers (class space, concurrency/LOCKORDER);
                                   mmu_upte makes tables under it */
    struct space_op op;         /* the in-flight record of the user half's one batch */
};

/* The user half's mappings: emitted from vm/space.lean (space.c).
 * space_map writes the entry of an unmapped page to name f, a
 * writable, user-accessible, non-executable data page; space_unmap_run
 * unmaps the n pages from va, each mapped, as one batch with one
 * shootdown of the space's set, and returns the frames as a chain
 * through frame->vnext, last page first, each in no TLB and no table
 * (space.lean, unmap_clean_c). Thread context: both take the space's
 * lock. */
void space_map(struct space *S, uintptr_t va, struct frame *f);
struct frame *space_unmap_run(struct space *S, uintptr_t va, uint64_t n);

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
