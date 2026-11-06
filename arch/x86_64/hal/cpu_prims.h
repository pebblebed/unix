/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Trusted primitives: CPU control, identification, model-specific
 * registers, descriptor tables. Axioms in arch/x86_64/INVARIANTS.md
 * ("hal/cpu_prims.h"). */
#pragma once

/* Halt until the next unmasked interrupt. With interrupts masked, halt
 * forever. */
static inline void hlt(void)
{
    __asm__ volatile ("hlt" : : : "memory");
}

/* Spin-loop hint; no architectural effect. */
static inline void pause(void)
{
    __asm__ volatile ("pause" : : : "memory");
}

#include <stdint.h>

/* Descriptor-table pointer as lgdt/lidt want it. */
struct __attribute__((packed)) desc_ptr {
    uint16_t limit;
    uint64_t base;
};

static inline void lgdt(const struct desc_ptr *p)
{
    __asm__ volatile ("lgdt %0" : : "m"(*p) : "memory");
}

static inline void ltr(uint16_t sel)
{
    __asm__ volatile ("ltr %w0" : : "r"(sel) : "memory");
}

static inline void lidt(const struct desc_ptr *p)
{
    __asm__ volatile ("lidt %0" : : "m"(*p) : "memory");
}

/* Reload CS by a far return, and the data segments by moves. */
static inline void reload_segments(uint16_t code, uint16_t data)
{
    __asm__ volatile (
        "pushq %q0\n\t"
        "leaq 1f(%%rip), %%rax\n\t"
        "pushq %%rax\n\t"
        "lretq\n\t"
        "1:\n\t"
        "movw %w1, %%ds\n\t"
        "movw %w1, %%es\n\t"
        "movw %w1, %%ss\n\t"
        "xorl %%eax, %%eax\n\t"
        "movw %%ax, %%fs\n\t"
        "movw %%ax, %%gs\n\t"
        : : "r"((uint64_t)code), "r"(data) : "rax", "memory");
}

static inline uint64_t read_cr0(void)
{
    uint64_t v;
    __asm__ volatile ("movq %%cr0, %0" : "=r"(v));
    return v;
}

static inline void write_cr0(uint64_t v)
{
    __asm__ volatile ("movq %0, %%cr0" : : "r"(v) : "memory");
}

static inline uint64_t read_cr2(void)
{
    uint64_t v;
    __asm__ volatile ("movq %%cr2, %0" : "=r"(v));
    return v;
}

static inline uint64_t read_cr3(void)
{
    uint64_t v;
    __asm__ volatile ("movq %%cr3, %0" : "=r"(v));
    return v;
}

static inline uint64_t rdmsr(uint32_t msr)
{
    uint32_t lo, hi;
    __asm__ volatile ("rdmsr" : "=a"(lo), "=d"(hi) : "c"(msr));
    return ((uint64_t)hi << 32) | lo;
}

static inline void wrmsr(uint32_t msr, uint64_t v)
{
    __asm__ volatile ("wrmsr" : : "c"(msr), "a"((uint32_t)v),
                      "d"((uint32_t)(v >> 32)) : "memory");
}

static inline uint64_t rdtsc(void)
{
    uint32_t lo, hi;
    __asm__ volatile ("rdtsc" : "=a"(lo), "=d"(hi));
    return ((uint64_t)hi << 32) | lo;
}

struct cpuid_regs { uint32_t eax, ebx, ecx, edx; };

static inline struct cpuid_regs cpuid(uint32_t leaf, uint32_t subleaf)
{
    struct cpuid_regs r;
    __asm__ volatile ("cpuid"
                      : "=a"(r.eax), "=b"(r.ebx), "=c"(r.ecx), "=d"(r.edx)
                      : "a"(leaf), "c"(subleaf));
    return r;
}

#define IA32_EFER           0xC0000080u
#define IA32_STAR           0xC0000081u   /* syscall/sysret segment bases */
#define IA32_LSTAR          0xC0000082u   /* the syscall entry point */
#define IA32_FMASK          0xC0000084u   /* RFLAGS bits syscall clears */
#define IA32_FS_BASE        0xC0000100u   /* the user's TLS base: set by arch_prctl, loaded on return */
#define IA32_GS_BASE        0xC0000101u
#define IA32_KERNEL_GS_BASE 0xC0000102u   /* what swapgs exchanges with GS_BASE */

/* Make `block` this CPU's per-CPU base: %gs:0 reads its first word.
 * Must follow any reload of the GS selector (gdt_init), which clears
 * the base. */
static inline void cpu_set_percpu_base(const void *block)
{
    wrmsr(IA32_GS_BASE, (uint64_t)block);
}
