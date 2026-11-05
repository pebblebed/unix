/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The register frame entry.S builds on every interrupt or exception.
 * Field order is the push order in entry.S, reversed; the last five
 * are what the CPU pushed. */
#pragma once
#include <stdint.h>

struct trap_frame {
    uint64_t r15, r14, r13, r12, r11, r10, r9, r8;
    uint64_t rbp, rdi, rsi, rdx, rcx, rbx, rax;
    uint64_t vector;
    uint64_t error;
    uint64_t rip, cs, rflags, rsp, ss;
};

#define NVECTORS        256
#define FIRST_EXTERNAL  32      /* vectors 0..31 are CPU exceptions */

/* Called from entry.S with interrupts masked. */
void intr_dispatch(struct trap_frame *f);

/* A stub for one vector. Runs masked, on the interrupted context. */
typedef void (*intr_handler_fn)(struct trap_frame *f);
void intr_register(unsigned vector, intr_handler_fn fn);

/* Build and load the GDT and IDT on this CPU. */
void gdt_init(void);
/* This CPU's TSS, with its double-fault stack as IST1, loaded by ltr.
 * After gdt_init, once per CPU. */
void tss_init_cpu(uint64_t idx);
void idt_init(void);        /* build and load; boot CPU */
void idt_load(void);        /* load the built table; each CPU */

/* Print a frame, one register per column, via printk. */
void trap_frame_print(const struct trap_frame *f);

/* The name of CPU exception vec, or "reserved". */
const char *trap_exception_name(uint64_t vec);
