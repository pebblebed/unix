/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The kernel GDT: flat 64-bit code and data, at a virtual address so
 * the boot identity map is no longer needed for it. A TSS is added
 * when user mode arrives. Trusted. */
#include <stdint.h>
#include "arch/x86_64/hal/trap.h"
#include "arch/x86_64/hal/cpu_prims.h"

#define GDT_NULL   0
#define GDT_CODE   1
#define GDT_DATA   2
#define GDT_ENTRIES 3

#define SEL(i) ((uint16_t)((i) * 8))

static uint64_t gdt[GDT_ENTRIES] __attribute__((aligned(16))) = {
    [GDT_NULL] = 0,
    [GDT_CODE] = 0x00AF9A000000FFFFull,   /* L=1, P, DPL0, exec/read */
    [GDT_DATA] = 0x00CF92000000FFFFull,   /* P, DPL0, read/write     */
};

void gdt_init(void)
{
    struct desc_ptr p = { .limit = sizeof gdt - 1, .base = (uint64_t)gdt };
    lgdt(&p);
    reload_segments(SEL(GDT_CODE), SEL(GDT_DATA));
}
