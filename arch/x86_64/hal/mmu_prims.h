/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Trusted primitives for paging: the instructions behind the HAL's
 * TLB contract (arch/INVARIANTS.md, "Translation caches") as
 * vm/tlb.lean specifies it on the generalized TLB. Each is one
 * hardware fact in arch/x86_64/INVARIANTS.md ("hal/mmu_prims.h"):
 *
 *   write_cr3(root)   load a root: every non-global cached pair is
 *                     dropped, and the instruction is serializing, so
 *                     stores before it are visible to every CPU before
 *                     any walk from the new root      tlb.lean: join, load
 *   invlpg(va)        drop the translation of va's page and every
 *                     paging-structure entry on its path, global or
 *                     not                              tlb.lean: ack
 *   mfence()          a store before it is visible before a load
 *                     after it                         tlb.lean: unmap, snapshot
 *   cr4 read/write    CR4.PGE off then on drops every cached pair,
 *                     global ones included
 *
 * This file is the whole trust boundary of the module for the TLB;
 * nothing else in the tree names these instructions. */
#pragma once
#include <stdint.h>

#define CR4_PGE (UINT64_C(1) << 7)

static inline void write_cr3(uint64_t root)
{
    __asm__ volatile ("movq %0, %%cr3" : : "r"(root) : "memory");
}

static inline void invlpg(uintptr_t va)
{
    __asm__ volatile ("invlpg (%0)" : : "r"(va) : "memory");
}

static inline void mfence(void)
{
    __asm__ volatile ("mfence" ::: "memory");
}

static inline uint64_t read_cr4(void)
{
    uint64_t v;
    __asm__ volatile ("movq %%cr4, %0" : "=r"(v));
    return v;
}

static inline void write_cr4(uint64_t v)
{
    __asm__ volatile ("movq %0, %%cr4" : : "r"(v) : "memory");
}
