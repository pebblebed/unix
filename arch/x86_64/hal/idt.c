/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The IDT: 256 interrupt gates, one per stub in entry.S, all DPL0,
 * all masking interrupts on entry (interrupt gates, not trap gates),
 * so a stub always runs masked as the root INVARIANTS.md requires.
 * Trusted. */
#include <stdint.h>
#include "arch/x86_64/hal/trap.h"
#include "arch/x86_64/hal/cpu_prims.h"

#define KERNEL_CS 0x08
#define GATE_INTERRUPT_DPL0_PRESENT 0x8E

struct __attribute__((packed)) idt_gate {
    uint16_t offset0;
    uint16_t selector;
    uint8_t  ist;
    uint8_t  type_attr;
    uint16_t offset1;
    uint32_t offset2;
    uint32_t reserved;
};

extern const uint64_t intr_stubs[NVECTORS];

static struct idt_gate idt[NVECTORS] __attribute__((aligned(16)));

static void set_gate(unsigned vec, uint64_t handler)
{
    idt[vec] = (struct idt_gate){
        .offset0   = (uint16_t)handler,
        .selector  = KERNEL_CS,
        .ist       = 0,
        .type_attr = GATE_INTERRUPT_DPL0_PRESENT,
        .offset1   = (uint16_t)(handler >> 16),
        .offset2   = (uint32_t)(handler >> 32),
        .reserved  = 0,
    };
}

void idt_load(void)
{
    struct desc_ptr p = { .limit = sizeof idt - 1, .base = (uint64_t)idt };
    lidt(&p);
}

#define VECTOR_DF 8

void idt_init(void)
{
    for (unsigned v = 0; v < NVECTORS; v++)
        set_gate(v, intr_stubs[v]);
    idt[VECTOR_DF].ist = 1;             /* the double fault runs on the CPU's reserved stack (hal/gdt.c) */
    idt_load();
}
