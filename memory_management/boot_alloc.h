/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The boot allocator: a bump allocator over the multiboot memory map,
 * for the few allocations made before the frame allocator exists (the
 * frame table itself), and the hand-over of every other usable page
 * to the frame allocator. The regions, the bump and the hand-over are
 * boot_alloc.c, generated from boot_alloc.lean and proved
 * (boot_alloc_inv.lean); reading the boot loader's structures is
 * boot_map.c, trusted. memory_management/INVARIANTS.md.
 * Single-threaded: the boot CPU, before smp_start. */
#pragma once
#include <stdint.h>

/* Read the memory map: usable regions above 1 MB and below the direct
 * map's limit (PHYSMAP_MAX, arch/x86_64/boot/layout.h), minus the
 * first module. After mmu_init_boot (the map is read through the
 * direct map), before any allocation; needs no lock. */
void boot_mem_init(uint32_t magic, uint32_t info_phys);

/* n zeroed pages from the region the kernel ends in; their virtual
 * address. Panics when the region is exhausted, and for any page
 * asked after boot_mem_release. */
void *boot_alloc_pages(uint64_t n);

/* One more than the highest usable page frame number: the frame table's size. */
uint64_t boot_mem_frames(void);

/* The physical range of the first multiboot module, page-aligned
 * (the initramfs), kept out of the allocator; false if none. */
_Bool boot_module(uint64_t *start, uint64_t *end);
/* RAM bytes within the map limits, including the image, boot
 * allocations and first module. */
uint64_t boot_mem_total(void);

/* Hand every usable page that is not the kernel image or a boot
 * allocation to the frame allocator, marking each owned by boot and
 * freeing it: the list's one population. After frame_init and
 * sched_init (frame_free takes the adaptive lock), before smp_start.
 * Returns the number of frames freed. */
uint64_t boot_mem_release(void);
