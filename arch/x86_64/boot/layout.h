/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Kernel address layout. Shared by boot.S, kernel.ld (by hand: the
 * linker script cannot include this file, so the two constants are
 * repeated there and must match), and C that needs physical/virtual
 * conversions.
 *
 * The kernel is linked in the top 2GB of the address space
 * (-mcmodel=kernel) and loaded at 1MB physical. The boot page tables
 * map the first 1GB of physical memory twice: at 0 (identity, for the
 * transition to long mode) and at KERNEL_VMA (the kernel's view).
 */
#pragma once

#define KERNEL_VMA 0xffffffff80000000
#define KERNEL_LMA 0x100000

#ifndef __ASSEMBLER__
#include <stdint.h>
static inline uintptr_t phys_to_virt(uintptr_t p) { return p + KERNEL_VMA; }
static inline uintptr_t virt_to_phys(uintptr_t v) { return v - KERNEL_VMA; }
#endif
