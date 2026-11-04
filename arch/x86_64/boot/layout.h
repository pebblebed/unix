/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Kernel address layout. Shared by boot.S, kernel.ld (by hand: the
 * linker script cannot include this file, so KERNEL_VMA and KERNEL_LMA
 * are repeated there and must match), and C that needs physical/virtual
 * conversions.
 *
 * The kernel is linked in the top 2GB of the address space
 * (-mcmodel=kernel) and loaded at 1MB physical. Three windows of the
 * kernel half, one top-level entry each (hal/mmu.c builds them; the
 * boot tables of boot.S map only the first and an identity copy):
 *
 *   KERNEL_VMA    the image window: physical 0..1GB at KERNEL_VMA, so
 *                 the image, the boot stacks and the VGA buffer keep
 *                 their boot addresses
 *   PHYSMAP_BASE  the direct map: every physical page at
 *                 PHYSMAP_BASE + its address, up to PHYSMAP_MAX
 *   KVA_BASE      the kernel virtual area: 4KB mappings made at run
 *                 time (kernel stacks with guard pages, item 9)
 */
#pragma once

#define KERNEL_VMA   0xffffffff80000000
#define KERNEL_LMA   0x100000
#define PHYSMAP_BASE 0xffff800000000000       /* top-level entry 256 */
#define PHYSMAP_MAX  0x0000008000000000       /* 512 GB: one second-level table */
#define KVA_BASE     0xffff808000000000       /* top-level entry 257 */
#define KVA_SIZE     0x0000008000000000
#define USER_TOP     0x0000800000000000       /* the user half: top-level entries 0..255 */

#ifndef __ASSEMBLER__
#include <stdint.h>
/* The direct map: any physical page, once hal/mmu.c has loaded the
 * kernel tables (mmu_init_boot on the boot CPU, before boot_mem_init). */
static inline uintptr_t phys_to_virt(uintptr_t p) { return p + PHYSMAP_BASE; }
static inline uintptr_t virt_to_phys(uintptr_t v) { return v - PHYSMAP_BASE; }
/* The image window: for linker symbols and static objects only. */
static inline uintptr_t kernel_virt_to_phys(uintptr_t v) { return v - KERNEL_VMA; }
#endif
