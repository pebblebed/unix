/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The trusted remainder of the exception and interrupt dispatch, whose
 * function, intr_dispatch, is emitted from hal/trap.lean into
 * hal/trap.c: the exception names, the frame's dump, and the handler
 * table with intr_register (hal/trap_prims.h). Trusted. */
#include <stdint.h>
#include "arch/x86_64/hal/trap.h"
#include "arch/x86_64/hal/trap_prims.h"
#include "arch/x86_64/hal/cpu_prims.h"
#include "devices/console/console.h"

static const char *const exception_name[32] = {
    [0]  = "#DE divide error",
    [1]  = "#DB debug",
    [2]  = "NMI",
    [3]  = "#BP breakpoint",
    [4]  = "#OF overflow",
    [5]  = "#BR bound range",
    [6]  = "#UD invalid opcode",
    [7]  = "#NM device not available",
    [8]  = "#DF double fault",
    [10] = "#TS invalid TSS",
    [11] = "#NP segment not present",
    [12] = "#SS stack fault",
    [13] = "#GP general protection",
    [14] = "#PF page fault",
    [16] = "#MF x87 floating point",
    [17] = "#AC alignment check",
    [18] = "#MC machine check",
    [19] = "#XM SIMD floating point",
    [20] = "#VE virtualization",
    [21] = "#CP control protection",
};

const char *trap_exception_name(uint64_t vec)
{
    const char *name = vec < 32 ? exception_name[vec] : 0;
    return name ? name : "reserved";
}

void trap_frame_print(const struct trap_frame *f)
{
    /* Unlocked: see printk_nolock. */
    printk_nolock("rip=%016lx cs=%04lx rflags=%08lx\n", f->rip, f->cs, f->rflags);
    printk_nolock("rsp=%016lx ss=%04lx error=%lx\n", f->rsp, f->ss, f->error);
    printk_nolock("rax=%016lx rbx=%016lx rcx=%016lx\n", f->rax, f->rbx, f->rcx);
    printk_nolock("rdx=%016lx rsi=%016lx rdi=%016lx\n", f->rdx, f->rsi, f->rdi);
    printk_nolock("rbp=%016lx r8 =%016lx r9 =%016lx\n", f->rbp, f->r8, f->r9);
    printk_nolock("r10=%016lx r11=%016lx r12=%016lx\n", f->r10, f->r11, f->r12);
    printk_nolock("r13=%016lx r14=%016lx r15=%016lx\n", f->r13, f->r14, f->r15);
    printk_nolock("cr2=%016lx cr3=%016lx\n", read_cr2(), read_cr3());
}

intr_handler_fn intr_handlers[NVECTORS];

void intr_register(unsigned vector, intr_handler_fn fn)
{
    intr_handlers[vector] = fn;
}
