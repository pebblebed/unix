/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Secondary CPU bring-up. Trusted; axioms in arch/x86_64/INVARIANTS.md.
 *
 * CPU indices are dense and logical: the boot CPU is 0, and each AP
 * takes the next index when it arrives in the trampoline. APIC ids
 * are recorded in the CCB for later IPIs. No ACPI: INIT and start-up
 * IPIs are broadcast to all-but-self, and whoever shows up is online
 * (PLAN.md, "CPU discovery").
 *
 * Showing up is two events. The claim: the trampoline's one locked
 * increment of ap_next_index, a few dozen instructions after the
 * start-up IPI. The answer: ap_up[index], written by the AP once its
 * records are set (ap_start). smp_start waits a fixed window for
 * claims only, which broadcast discovery cannot avoid (it does not
 * know how many CPUs there are), then closes it and waits for each
 * claimed index's own answer, bounded in polls, not in ticks. */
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

/* The INIT and start-up sequence's own delays, which the manual asks
 * for (Intel SDM vol. 3, "MP Initialization Protocol Algorithm":
 * 10 ms after INIT, 200 us after each start-up IPI), in ticks of the
 * boot CPU's own timer; n ticks are at least n - 1 periods T. */
#define INIT_WAIT_TICKS  2              /* >= T = 10 ms */
#define SIPI_WAIT_TICKS  2              /* >= T, >= 200 us */
/* The claim window: from the second start-up IPI's wait to the close.
 * What it waits for is the trampoline's path to its claim. */
#define AP_CLAIM_TICKS   4
/* The bound on one AP's answer after the close, in polls of its word
 * (a load and a PAUSE each), so a timer calibrated wrongly cannot
 * shorten it. Far above any honest start-up: under QEMU TCG the most
 * measured was 46k with no claim window at all, and 2^26 polls took
 * about half a minute (PLAN.md, b1). */
#define AP_UP_POLLS      (UINT64_C(1) << 28)

/* Read by the trampoline: the next index to hand out, the limit at
 * and past which a claimer parks (before it touches a stack), and the
 * stacks. */
uint64_t ap_next_index = 1;
const uint64_t ap_index_limit = MAX_CPUS;
_Alignas(16) uint8_t ap_stacks[MAX_CPUS][AP_STACK_SIZE];

/* Each AP's answer: 0 until ap_start has set its records, then 1.
 * Written once, by that AP; read by the boot CPU in smp_start. */
static uint64_t ap_up[MAX_CPUS];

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

/* n ticks of the boot CPU's own timer (not ticks_read, which counts
 * every CPU's and so runs faster as APs start theirs). Boot CPU,
 * unmasked. */
static void delay_ticks(uint64_t n)
{
    uint64_t t0 = __atomic_load_n(&ccb[0].ticks, __ATOMIC_RELAXED);
    while (__atomic_load_n(&ccb[0].ticks, __ATOMIC_RELAXED) - t0 < n)
        pause();
}

void smp_start(void)
{
    uint64_t len = (uint64_t)(trampoline_end - trampoline_start);
    if (len > PAGE_SIZE)
        panic("trampoline too large: %lu", len);
    memcpy((void *)phys_to_virt(TRAMPOLINE_BASE), trampoline_start, len);

    apic_ipi_init_all();
    delay_ticks(INIT_WAIT_TICKS);
    apic_ipi_startup_all(TRAMPOLINE_BASE >> 12);
    delay_ticks(SIPI_WAIT_TICKS);
    apic_ipi_startup_all(TRAMPOLINE_BASE >> 12);
    delay_ticks(SIPI_WAIT_TICKS);
    delay_ticks(AP_CLAIM_TICKS);

    /* Close the window: every later claim gets an index at or past
     * the limit and parks. claimed counts the boot CPU's index 0. */
    uint64_t claimed = __atomic_exchange_n(&ap_next_index, ap_index_limit,
                                           __ATOMIC_ACQ_REL);
    uint64_t n = claimed < ap_index_limit ? claimed : ap_index_limit;
    for (uint64_t i = 1; i < n; i++) {
        uint64_t polls = 0;
        while (!__atomic_load_n(&ap_up[i], __ATOMIC_ACQUIRE)) {
            if (++polls == AP_UP_POLLS)
                panic("smp: cpu %lu claimed its index and did not answer "
                      "in %lu polls", i, AP_UP_POLLS);
            pause();
        }
    }
    __atomic_store_n(&online, n, __ATOMIC_RELEASE);
    printk("smp: %lu cpus online\n", n);
    if (claimed > n)
        printk("smp: %lu cpus beyond MAX_CPUS (%lu) parked\n",
               claimed - n, ap_index_limit);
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
    /* The answer: records set, still masked; smp_start counts this
     * CPU online once every claimed index has answered. */
    __atomic_store_n(&ap_up[idx], 1, __ATOMIC_RELEASE);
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
