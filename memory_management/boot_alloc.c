/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The boot allocator; memory_management/boot_alloc.h. */
#include <stdbool.h>
#include "memory_management/boot_alloc.h"
#include "memory_management/page_alloc/frame.h"
#include "arch/x86_64/boot/layout.h"
#include "arch/x86_64/boot/multiboot.h"
#include "devices/console/console.h"
#include "lib/panic.h"
#include "lib/string.h"

/* The direct map covers physical memory below PHYSMAP_MAX
 * (arch/x86_64/boot/layout.h); start_kernel extends it to what the map
 * reports before any page above the first GB is touched. */
#define BOOT_MAP_LIMIT PHYSMAP_MAX
#define LOW_MEMORY     (1ul << 20)
#define MAX_REGIONS    32

struct mb_mmap_entry {
    uint32_t size;          /* of the rest of the entry */
    uint64_t addr;
    uint64_t len;
    uint32_t type;          /* 1: available */
} __attribute__((packed));

struct region { uint64_t start, end; };   /* page-aligned, [start, end) */

extern char _kernel_end[];

static struct region regions[MAX_REGIONS];
static unsigned nregions;
/* The first multiboot module (the initramfs, files/initramfs.c):
 * its pages are kept out of every region, so they are never handed
 * out or freed. */
static uint64_t module_start, module_end;
static uint64_t total_bytes, max_end;
/* The bump: pages handed out so far lie in [kernel_lma, bump_next). */
static uint64_t bump_next, bump_limit;

static void add_region(uint64_t start, uint64_t end)
{
    start = (start + FRAME_SIZE - 1) & ~(FRAME_SIZE - 1);
    end &= ~(FRAME_SIZE - 1);
    if (start < LOW_MEMORY)
        start = LOW_MEMORY;
    if (end > BOOT_MAP_LIMIT)
        end = BOOT_MAP_LIMIT;
    if (end <= start)
        return;
    if (module_start < module_end && start < module_end && module_start < end) {
        /* The module lies inside: keep what is on either side of it. */
        add_region(start, module_start);
        add_region(module_end, end);
        return;
    }
    if (nregions == MAX_REGIONS)
        panic("boot_mem: more than %u usable regions", MAX_REGIONS);
    regions[nregions++] = (struct region){ start, end };
    total_bytes += end - start;
    if (end > max_end)
        max_end = end;
}

void boot_mem_init(uint32_t magic, uint32_t info_phys)
{
    const struct multiboot_info *mb =
        magic == MULTIBOOT_BOOTLOADER_MAGIC
            ? (const struct multiboot_info *)phys_to_virt(info_phys) : 0;
    if (mb && (mb->flags & MB_INFO_MODS) && mb->mods_count > 0) {
        const struct multiboot_mod *mod = (const struct multiboot_mod *)phys_to_virt(mb->mods_addr);
        module_start = mod->mod_start & ~(uint64_t)(FRAME_SIZE - 1);
        module_end = (mod->mod_end + FRAME_SIZE - 1) & ~(uint64_t)(FRAME_SIZE - 1);
        printk("mem: module at %lx..%lx (%u bytes)\n", (uint64_t)mod->mod_start, (uint64_t)mod->mod_end,
               mod->mod_end - mod->mod_start);
    }
    if (mb && (mb->flags & MB_INFO_MEM_MAP)) {
        uintptr_t p = phys_to_virt(mb->mmap_addr), end = p + mb->mmap_length;
        while (p < end) {
            const struct mb_mmap_entry *e = (const struct mb_mmap_entry *)p;
            if (e->type == 1)
                add_region(e->addr, e->addr + e->len);
            p += e->size + 4;
        }
    } else if (mb && (mb->flags & MB_INFO_MEMORY)) {
        add_region(LOW_MEMORY, LOW_MEMORY + (uint64_t)mb->mem_upper * 1024);
    } else {
        panic("boot_mem: no memory map from the boot loader");
    }

    /* The bump starts after the kernel image, in the region holding
     * it; when the loader put the module right after the image (QEMU
     * does), that region was cut at the module and the bump starts
     * past the module instead, in the region that begins there. */
    uint64_t kend = (kernel_virt_to_phys((uintptr_t)_kernel_end) + FRAME_SIZE - 1) & ~(FRAME_SIZE - 1);
    for (unsigned i = 0; i < nregions; i++)
        if (regions[i].start <= KERNEL_LMA && kend <= regions[i].end) {
            bump_next = kend;
            bump_limit = regions[i].end;
        }
    if (module_start < module_end && bump_limit == module_start)
        for (unsigned i = 0; i < nregions; i++)
            if (regions[i].start == module_end) {
                bump_next = module_end;
                bump_limit = regions[i].end;
            }
    if (bump_limit == 0)
        panic("boot_mem: the kernel image is not inside a usable region");
    printk("mem: %lu MB usable in %u regions, kernel ends at %lx\n",
           total_bytes >> 20, nregions, kend);
}

void *boot_alloc_pages(uint64_t n)
{
    if (bump_next + n * FRAME_SIZE > bump_limit)
        panic("boot_mem: out of pages (%lu wanted)", n);
    void *p = (void *)phys_to_virt(bump_next);
    bump_next += n * FRAME_SIZE;
    memset(p, 0, n * FRAME_SIZE);
    return p;
}

uint64_t boot_mem_frames(void) { return max_end >> FRAME_SHIFT; }

bool boot_module(uint64_t *start, uint64_t *end)
{
    if (module_start >= module_end)
        return false;
    *start = module_start;
    *end = module_end;
    return true;
}
uint64_t boot_mem_total(void) { return total_bytes; }

uint64_t boot_mem_release(void)
{
    uint64_t freed = 0;
    for (unsigned i = 0; i < nregions; i++) {
        for (uint64_t p = regions[i].start; p < regions[i].end; p += FRAME_SIZE) {
            if (p >= KERNEL_LMA && p < bump_next && !(p >= module_end && module_start < module_end &&
                                                      p < module_end))
                continue;                    /* the image, the module and the boot allocations */
            struct frame *f = frame_at(p >> FRAME_SHIFT);
            f->owner = FRAME_OWNER_BOOT;     /* boot owns it for the instant before the free */
            frame_free(f);
            freed++;
        }
    }
    bump_limit = bump_next;                  /* no more bump allocations */
    return freed;
}
