/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The trusted half of the boot allocator; memory_management/boot_alloc.h.
 * The storage, the reading of the boot loader's structures and the
 * zeroing of an allocation. The regions, the bump and the hand-over
 * to the frame allocator are boot_alloc.c, generated from
 * boot_alloc.lean (boot_alloc_inv.lean has the theorems): what this
 * file passes it may be any numbers at all, and no page is freed
 * twice or out of a region for it. What it must get right is what
 * the proof takes as given: that it calls boot_module_set before any
 * boot_region_add, those before boot_bump_init, and that the image's
 * end it passes is page-aligned and at or above KERNEL_LMA. */
#include <stdbool.h>
#include "memory_management/boot_alloc.h"
#include "memory_management/boot_alloc_prims.h"
#include "memory_management/page_alloc/frame.h"
#include "arch/x86_64/boot/layout.h"
#include "arch/x86_64/boot/multiboot.h"
#include "devices/console/console.h"
#include "lib/panic.h"
#include "lib/string.h"

struct mb_mmap_entry {
    uint32_t size;          /* of the rest of the entry */
    uint64_t addr;
    uint64_t len;
    uint32_t type;          /* 1: available */
} __attribute__((packed));

extern char _kernel_end[];

/* The words of boot_alloc.lean. */
struct boot_region boot_regions[BOOT_MAX_REGIONS];   /* page-aligned, [start, end) */
uint64_t boot_nregions;
/* The first multiboot module (the initramfs, files/initramfs.c):
 * its pages are kept out of every region, so they are never handed
 * out or freed. */
uint64_t boot_module_start, boot_module_end;
uint64_t boot_total_bytes, boot_max_end;
/* The bump: pages handed out so far lie in [KERNEL_LMA, boot_bump_next). */
uint64_t boot_bump_next, boot_bump_limit;

void boot_mem_init(uint32_t magic, uint32_t info_phys)
{
    const struct multiboot_info *mb =
        magic == MULTIBOOT_BOOTLOADER_MAGIC
            ? (const struct multiboot_info *)phys_to_virt(info_phys) : 0;
    if (mb && (mb->flags & MB_INFO_MODS) && mb->mods_count > 0) {
        const struct multiboot_mod *mod = (const struct multiboot_mod *)phys_to_virt(mb->mods_addr);
        boot_module_set(mod->mod_start, mod->mod_end);
        printk("mem: module at %lx..%lx (%u bytes)\n", (uint64_t)mod->mod_start, (uint64_t)mod->mod_end,
               mod->mod_end - mod->mod_start);
    }
    if (mb && (mb->flags & MB_INFO_MEM_MAP)) {
        uintptr_t p = phys_to_virt(mb->mmap_addr), end = p + mb->mmap_length;
        while (p < end) {
            const struct mb_mmap_entry *e = (const struct mb_mmap_entry *)p;
            if (e->type == 1)
                boot_region_add(e->addr, e->addr + e->len);
            p += e->size + 4;
        }
    } else if (mb && (mb->flags & MB_INFO_MEMORY)) {
        boot_region_add(BOOT_LOW_MEMORY, BOOT_LOW_MEMORY + (uint64_t)mb->mem_upper * 1024);
    } else {
        panic("boot_mem: no memory map from the boot loader");
    }

    /* The bump starts after the kernel image, in the region holding
     * it; when the loader put the module right after the image (QEMU
     * does), that region was cut at the module and the bump starts
     * past the module instead, in the region that begins there
     * (boot_bump_init). */
    uint64_t kend = (kernel_virt_to_phys((uintptr_t)_kernel_end) + FRAME_SIZE - 1) & ~(FRAME_SIZE - 1);
    boot_bump_init(kend);
    printk("mem: %lu MB usable in %lu regions, kernel ends at %lx\n",
           boot_total_bytes >> 20, boot_nregions, kend);
}

void *boot_alloc_pages(uint64_t n)
{
    void *p = (void *)phys_to_virt(boot_bump(n));
    memset(p, 0, n * FRAME_SIZE);
    return p;
}

uint64_t boot_mem_frames(void) { return boot_max_end >> FRAME_SHIFT; }

bool boot_module(uint64_t *start, uint64_t *end)
{
    if (boot_module_start >= boot_module_end)
        return false;
    *start = boot_module_start;
    *end = boot_module_end;
    return true;
}

/* The loader put the archive in RAM. boot_region_add cut its pages
 * out of every region, so count them once within the same bounds. */
uint64_t boot_mem_total(void)
{
    uint64_t start = boot_module_start, end = boot_module_end;
    if (start < BOOT_LOW_MEMORY)
        start = BOOT_LOW_MEMORY;
    if (end > BOOT_MAP_LIMIT)
        end = BOOT_MAP_LIMIT;
    return boot_total_bytes + (start < end ? end - start : 0);
}
