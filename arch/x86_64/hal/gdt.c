/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The kernel GDT: flat 64-bit code and data, at a virtual address so
 * the boot identity map is no longer needed for it, and one TSS per
 * CPU whose IST1 is the CPU's double-fault stack: a kernel stack
 * overrun hits the guard page below it (vm/kstack.h), the page fault
 * cannot push its frame there, and the CPU takes a double fault, whose
 * gate (hal/idt.c) switches to this stack so the frame is printed
 * instead of a triple fault (root INVARIANTS.md, "Kernel-mode faults";
 * arch/INVARIANTS.md, "User memory access"). Trusted;
 * arch/x86_64/INVARIANTS.md ("hal/gdt.c"). The ring-0 stack for user
 * entry (rsp0) is item 10's. */
#include <stdint.h>
#include "arch/x86_64/hal/trap.h"
#include "arch/x86_64/hal/cpu_prims.h"
#include "arch/x86_64/hal/page.h"
#include "scheduler/ccb.h"

#define GDT_NULL   0
#define GDT_CODE   1
#define GDT_DATA   2
#define GDT_TSS0   3                               /* two entries per CPU from here */
#define GDT_ENTRIES (GDT_TSS0 + 2 * MAX_CPUS)

#define SEL(i) ((uint16_t)((i) * 8))

static uint64_t gdt[GDT_ENTRIES] __attribute__((aligned(16))) = {
    [GDT_NULL] = 0,
    [GDT_CODE] = 0x00AF9A000000FFFFull,   /* L=1, P, DPL0, exec/read */
    [GDT_DATA] = 0x00CF92000000FFFFull,   /* P, DPL0, read/write     */
};

/* The 64-bit TSS (SDM vol. 3, 8.7). Only IST1 is used. */
struct __attribute__((packed)) tss {
    uint32_t reserved0;
    uint64_t rsp[3];
    uint64_t reserved1;
    uint64_t ist[7];
    uint64_t reserved2;
    uint16_t reserved3;
    uint16_t iopb;
};

#define DF_STACK_SIZE PAGE_SIZE

static struct tss tss[MAX_CPUS] __attribute__((aligned(16)));
static _Alignas(16) uint8_t df_stacks[MAX_CPUS][DF_STACK_SIZE];

void gdt_init(void)
{
    struct desc_ptr p = { .limit = sizeof gdt - 1, .base = (uint64_t)gdt };
    lgdt(&p);
    reload_segments(SEL(GDT_CODE), SEL(GDT_DATA));
}

void tss_init_cpu(uint64_t idx)
{
    struct tss *t = &tss[idx];
    t->ist[0] = (uint64_t)&df_stacks[idx][DF_STACK_SIZE];       /* IST1: grows down from the top */
    t->iopb = sizeof *t;                                        /* no I/O bitmap */
    uint64_t base = (uint64_t)t, limit = sizeof *t - 1;
    /* A 16-byte system descriptor: type 9 (available 64-bit TSS), P, DPL0. */
    gdt[GDT_TSS0 + 2 * idx] = (limit & 0xFFFF) | ((base & 0xFFFFFF) << 16) | (0x89ull << 40) |
                              (((limit >> 16) & 0xF) << 48) | (((base >> 24) & 0xFF) << 56);
    gdt[GDT_TSS0 + 2 * idx + 1] = base >> 32;
    ltr(SEL(GDT_TSS0 + 2 * idx));
}
