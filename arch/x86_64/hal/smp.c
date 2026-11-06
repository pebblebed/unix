/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Secondary CPU bring-up. Trusted; axioms in arch/x86_64/INVARIANTS.md.
 *
 * CPU indices are dense and logical: the boot CPU is 0, and each AP
 * takes the next index when it arrives in the trampoline. APIC ids
 * are recorded in the CCB for later IPIs. No ACPI: INIT and start-up
 * IPIs are broadcast to all-but-self, and whoever shows up is online
 * (PLAN.md, "CPU discovery"). */
#include <stdint.h>
#include "arch/x86_64/hal/smp.h"
#include "arch/x86_64/hal/fpu.h"
#include "arch/x86_64/hal/page.h"
#include "arch/x86_64/hal/apic.h"
#include "arch/x86_64/hal/trap.h"
#include "arch/x86_64/hal/user.h"
#include "arch/x86_64/hal/cpu_prims.h"
#include "arch/x86_64/hal/intr.h"
#include "arch/x86_64/hal/mmu.h"
#include "arch/x86_64/boot/layout.h"
#include "scheduler/ccb.h"
#include "scheduler/sched.h"
#include "threads/thread_prims.h"
#include "devices/console/console.h"
#include "lib/string.h"
#include "lib/panic.h"
#include "time/tick.h"

#include "time/callout.h"

#define TRAMPOLINE_BASE 0x7000
#define AP_STACK_SIZE   (1 << 14)      /* AP_STACK_SHIFT in trampoline.S */

extern char trampoline_start[], trampoline_end[];

/* Read by the trampoline: the next index to hand out, and the stacks. */
uint64_t ap_next_index = 1;
_Alignas(16) uint8_t ap_stacks[MAX_CPUS][AP_STACK_SIZE];

static uint64_t online = 1;

uint64_t smp_online(void)
{
    return __atomic_load_n(&online, __ATOMIC_ACQUIRE);
}

void cpu_init_percpu(uint64_t idx)
{
    if (idx >= MAX_CPUS)
        panic("cpu index %lu beyond MAX_CPUS", idx);
    gdt_init();                         /* clears GS; base set after */
    tss_init_cpu(idx);                  /* the double-fault stack */
    cpu_set_percpu_base(&ccb[idx]);
    syscall_init_cpu();                 /* the syscall MSRs; the user GS base */
    fpu_init_cpu();                     /* SSE on; the reset image */
    ccb[idx].id = idx;
    if (idx == 0)
        idt_init();
    else
        idt_load();
    apic_init_cpu();
    ccb[idx].apic_id = apic_id();
}

static void delay_ticks(uint64_t n)
{
    uint64_t t0 = ticks_read();
    while (ticks_read() - t0 < n)
        pause();
}

void smp_start(void)
{
    uint64_t len = (uint64_t)(trampoline_end - trampoline_start);
    if (len > PAGE_SIZE)
        panic("trampoline too large: %lu", len);
    memcpy((void *)phys_to_virt(TRAMPOLINE_BASE), trampoline_start, len);

    apic_ipi_init_all();
    delay_ticks(2);                     /* >= 10ms at any plausible tick */
    apic_ipi_startup_all(TRAMPOLINE_BASE >> 12);
    delay_ticks(1);
    apic_ipi_startup_all(TRAMPOLINE_BASE >> 12);
    delay_ticks(4);                     /* let arrivals settle */
    printk("smp: %lu cpus online\n", smp_online());
}

/* Entered from the trampoline on each AP: interrupts masked, on its
 * own stack, index in hand. Does not return: this context becomes the
 * CPU's idle thread. */
void ap_start(uint64_t idx);
void ap_start(uint64_t idx)
{
    cpu_init_percpu(idx);
    mmu_init_cpu();                     /* off the boot tables; joins kernel_space */
    sched_init();
    callout_init_cpu();
    apic_timer_start(apic_timer_period_count);
    __atomic_fetch_add(&online, 1, __ATOMIC_ACQ_REL);
    printk("cpu %lu: up, apic id %lu\n", idx, ccb[idx].apic_id);
    sched_idle_loop();
}

void smp_send_resched(struct ccb *cpu)
{
    apic_ipi_send((uint32_t)cpu->apic_id, VECTOR_RESCHED);
}

void smp_send_xcall(struct ccb *cpu)
{
    apic_ipi_send((uint32_t)cpu->apic_id, VECTOR_XCALL);
}

void smp_stop_others(void)
{
    /* Only once another CPU is up: before that this CPU's APIC may not
     * be enabled, and a write to the ICR would fault inside a panic. */
    if (smp_online() > 1)
        apic_ipi_send_others(VECTOR_STOP);
}
