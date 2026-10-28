/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Multiboot1 information structure, as handed to start_kernel. Only
 * the fields used so far are named; the rest are reserved space. */
#pragma once
#include <stdint.h>

#define MULTIBOOT_BOOTLOADER_MAGIC 0x2BADB002

#define MB_INFO_MEMORY   (1u << 0)
#define MB_INFO_CMDLINE  (1u << 2)
#define MB_INFO_MEM_MAP  (1u << 6)

struct __attribute__((packed)) multiboot_info {
    uint32_t flags;
    uint32_t mem_lower;         /* KB, if MB_INFO_MEMORY */
    uint32_t mem_upper;
    uint32_t boot_device;
    uint32_t cmdline;           /* physical address, if MB_INFO_CMDLINE */
    uint32_t mods_count;
    uint32_t mods_addr;
    uint32_t syms[4];
    uint32_t mmap_length;       /* if MB_INFO_MEM_MAP */
    uint32_t mmap_addr;
};
