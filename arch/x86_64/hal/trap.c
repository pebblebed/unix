/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Exception and interrupt dispatch. A CPU exception taken in ring 3
 * ends the thread (hal/user.c, user_fault); one taken in ring 0 is
 * fatal and prints the frame, except a page fault below USER_TOP at a
 * user-access site, which continues at the site's landing (root
 * INVARIANTS.md, "Kernel-mode faults"; hal/user.c, uaccess_fixup).
 * External vectors go to the registered stub, or are reported if none
 * is registered. Trusted. */
#include <stdint.h>
#include "arch/x86_64/hal/trap.h"
#include "arch/x86_64/hal/user.h"
#include "arch/x86_64/hal/cpu_prims.h"
#include "arch/x86_64/hal/smp.h"
#include "arch/x86_64/hal/fpu.h"
#include "devices/console/console.h"
#include "lib/panic.h"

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

#define VECTOR_PF 14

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

static intr_handler_fn handlers[NVECTORS];

void intr_register(unsigned vector, intr_handler_fn fn)
{
    handlers[vector] = fn;
}

void intr_dispatch(struct trap_frame *f)
{
    if ((f->cs & 3) == 3)
        fpu_user_entered();                      /* before any handler can switch threads */
    intr_handler_fn fn = handlers[f->vector];
    if (fn) {
        fn(f);
        return;
    }
    if (f->vector < FIRST_EXTERNAL) {
        if ((f->cs & 3) == 3) {
            user_fault(f);                       /* the thread's own: ends it, or enters its handler */
            return;
        }
        if (f->vector == VECTOR_PF && uaccess_fixup(f))
            return;                              /* a user-access site: its landing reports it */
        smp_stop_others();                       /* before the dump, so no other CPU prints through it */
        printk_nolock("\npanic: exception %lu (%s)\n", f->vector, trap_exception_name(f->vector));
        trap_frame_print(f);
        panic("unhandled exception");
    }
    printk("unexpected interrupt: vector %lu\n", f->vector);
}
