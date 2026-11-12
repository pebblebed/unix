/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from memory_management/boot_alloc.lean by `lake build boot_alloc_gen`.
 * Do not edit. The Lean files hold the boot allocator's program, the
 * proofs that the recorded regions are page-aligned, apart from one
 * another and from the module whatever the map said, that the bump
 * stays inside one region at or above KERNEL_LMA, that no page is
 * given to the frame allocator twice, none of the image, the module
 * or a boot allocation, and every other usable page once
 * (boot_alloc_inv.lean), and the printer that produced this text.
 * One CPU, before smp_start, no lock. Reading the boot loader's
 * structures, the storage and boot_alloc_pages' zeroing are
 * boot_map.c; the primitives that do not return and
 * boot_frame_release are boot_alloc_prims.h.
 */
#include <stdint.h>
#include "memory_management/boot_alloc.h"
#include "memory_management/boot_alloc_prims.h"

void boot_module_set(uint64_t s, uint64_t e);
void boot_region_put(uint64_t a, uint64_t b);
void boot_region_add(uint64_t st, uint64_t en);
void boot_bump_init(uint64_t ke);
uint64_t boot_bump(uint64_t np);
uint64_t boot_mem_release(void);

void boot_module_set(uint64_t s, uint64_t e)
{
    uint64_t r;
    r = (s) % (FRAME_SIZE);
    boot_module_start = s - r;
    e = e + BOOT_FRAME_MASK;
    r = (e) % (FRAME_SIZE);
    boot_module_end = e - r;
}

void boot_region_put(uint64_t a, uint64_t b)
{
    uint64_t ov;
    uint64_t i;
    uint64_t n;
    uint64_t s;
    uint64_t e;
    uint64_t d;
    uint64_t tt;
    uint64_t mx;
    if (a < b) {
        ov = 0;
        i = 0;
        n = boot_nregions;
        while (i < n) {
            s = boot_regions[i].start;
            e = boot_regions[i].end;
            if (a < e && s < b) {
                ov = 1;
            }
            i = i + 1;
        }
        if (ov != 0) {
            boot_region_overlap();
        } else {
            if (n == BOOT_MAX_REGIONS) {
                boot_region_full();
            } else {
                boot_regions[n].start = a;
                boot_regions[n].end = b;
                d = b - a;
                tt = boot_total_bytes;
                boot_total_bytes = tt + d;
                mx = boot_max_end;
                if (mx < b) {
                    boot_max_end = b;
                }
                boot_nregions = n + 1;
            }
        }
    }
}

void boot_region_add(uint64_t st, uint64_t en)
{
    uint64_t a;
    uint64_t b;
    uint64_t r;
    uint64_t m0;
    uint64_t m1;
    st = st + BOOT_FRAME_MASK;
    r = (st) % (FRAME_SIZE);
    st = st - r;
    r = (en) % (FRAME_SIZE);
    en = en - r;
    if (st < BOOT_LOW_MEMORY) {
        st = BOOT_LOW_MEMORY;
    }
    if (BOOT_MAP_LIMIT < en) {
        en = BOOT_MAP_LIMIT;
    }
    m0 = boot_module_start;
    m1 = boot_module_end;
    if (m0 < m1 && st < m1 && m0 < en) {
        a = st;
        b = m0;
        boot_region_put(a, b);
        a = m1;
        b = en;
        boot_region_put(a, b);
    } else {
        a = st;
        b = en;
        boot_region_put(a, b);
    }
}

void boot_bump_init(uint64_t ke)
{
    uint64_t i;
    uint64_t n;
    uint64_t s;
    uint64_t e;
    uint64_t m0;
    uint64_t m1;
    uint64_t bl;
    i = 0;
    n = boot_nregions;
    while (i < n) {
        s = boot_regions[i].start;
        e = boot_regions[i].end;
        if ((s < KERNEL_LMA || s == KERNEL_LMA) && (ke < e || ke == e)) {
            boot_bump_next = ke;
            boot_bump_limit = e;
        }
        i = i + 1;
    }
    m0 = boot_module_start;
    m1 = boot_module_end;
    bl = boot_bump_limit;
    if (m0 < m1 && bl == m0) {
        i = 0;
        while (i < n) {
            s = boot_regions[i].start;
            if (s == m1) {
                e = boot_regions[i].end;
                boot_bump_next = m1;
                boot_bump_limit = e;
            }
            i = i + 1;
        }
    }
    bl = boot_bump_limit;
    if (bl == 0) {
        boot_no_image_region();
    }
}

uint64_t boot_bump(uint64_t np)
{
    uint64_t bn;
    uint64_t bl;
    uint64_t p;
    uint64_t w;
    bn = boot_bump_next;
    bl = boot_bump_limit;
    p = 0;
    w = np * FRAME_SIZE;
    if (bl < bn + w) {
        boot_out_of_pages();
    } else {
        boot_bump_next = bn + w;
        p = bn;
    }
    return p;
}

uint64_t boot_mem_release(void)
{
    uint64_t fr;
    uint64_t i;
    uint64_t n;
    uint64_t bn;
    uint64_t p;
    uint64_t e;
    fr = 0;
    i = 0;
    n = boot_nregions;
    bn = boot_bump_next;
    while (i < n) {
        p = boot_regions[i].start;
        e = boot_regions[i].end;
        while (p < e) {
            if (p < KERNEL_LMA || bn < p || bn == p) {
                boot_frame_release(p);
                fr = fr + 1;
            }
            p = p + FRAME_SIZE;
        }
        i = i + 1;
    }
    boot_bump_limit = bn;
    return fr;
}
