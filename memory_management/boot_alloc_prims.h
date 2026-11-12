/* Copyright 2026 Pebblebed Management Company, LLC. */
/* What the generated boot allocator (boot_alloc.c, from
 * boot_alloc.lean) stands on: its words, its constants, the paths
 * that stop the kernel and the hand-over of one page. Trusted;
 * arch/x86_64/INVARIANTS.md. */
#pragma once
#include <stdint.h>
#include "memory_management/page_alloc/frame.h"
#include "arch/x86_64/boot/layout.h"
#include "lib/panic.h"

/* The direct map covers physical memory below PHYSMAP_MAX
 * (arch/x86_64/boot/layout.h); start_kernel extends it to what the map
 * reports before any page above the first GB is touched. */
#define BOOT_MAP_LIMIT   PHYSMAP_MAX
#define BOOT_LOW_MEMORY  (1ul << 20)
#define BOOT_MAX_REGIONS 32
#define BOOT_FRAME_MASK  (FRAME_SIZE - 1)

/* The numbers boot_alloc.lean's proofs are over. */
_Static_assert(FRAME_SIZE == 4096, "boot_alloc.lean: FRAME_SIZE");
_Static_assert(KERNEL_LMA == 1048576, "boot_alloc.lean: KERNEL_LMA");
_Static_assert(BOOT_LOW_MEMORY == 1048576, "boot_alloc.lean: BOOT_LOW_MEMORY");
_Static_assert(BOOT_MAP_LIMIT == 549755813888, "boot_alloc.lean: BOOT_MAP_LIMIT");

struct boot_region { uint64_t start, end; };

/* boot_map.c. */
extern struct boot_region boot_regions[BOOT_MAX_REGIONS];
extern uint64_t boot_nregions;
extern uint64_t boot_module_start, boot_module_end;
extern uint64_t boot_total_bytes, boot_max_end;
extern uint64_t boot_bump_next, boot_bump_limit;

/* boot_alloc.c, for boot_map.c. */
void boot_module_set(uint64_t s, uint64_t e);
void boot_region_put(uint64_t a, uint64_t b);
void boot_region_add(uint64_t st, uint64_t en);
void boot_bump_init(uint64_t ke);
uint64_t boot_bump(uint64_t np);

/* The paths that stop the kernel. To the proof each is a step that
 * changes nothing, on a branch that stores nothing. */
static inline _Noreturn void boot_region_overlap(void)
{
    panic("boot_mem: the boot loader's memory map has overlapping usable regions");
}
static inline _Noreturn void boot_region_full(void)
{
    panic("boot_mem: more than %u usable regions", BOOT_MAX_REGIONS);
}
static inline _Noreturn void boot_no_image_region(void)
{
    panic("boot_mem: the kernel image is not inside a usable region");
}
static inline _Noreturn void boot_out_of_pages(void)
{
    panic("boot_mem: out of pages");
}

/* One usable page to the frame allocator: boot owns it for the
 * instant before the free. To the proof a count of the times `p` is
 * passed, never above one (boot_alloc_inv.lean, freed_once). */
static inline void boot_frame_release(uint64_t p)
{
    struct frame *f = frame_at(p >> FRAME_SHIFT);
    f->owner = FRAME_OWNER_BOOT;
    frame_free(f);
}
