/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Local APIC in x2APIC mode: everything through MSRs, no MMIO.
 * Trusted; axioms in arch/x86_64/INVARIANTS.md ("hal/apic.c"). */
#include <stdint.h>
#include "arch/x86_64/hal/apic.h"
#include "arch/x86_64/hal/trap.h"
#include "arch/x86_64/hal/cpu_prims.h"
#include "arch/x86_64/hal/portio_prims.h"
#include "lib/panic.h"
#include "time/tick.h"

#define IA32_APIC_BASE        0x1B
#define APIC_BASE_EXTD        (1u << 10)   /* x2APIC mode */
#define APIC_BASE_EN          (1u << 11)   /* APIC globally enabled */

#define CPUID_1_ECX_X2APIC    (1u << 21)

/* x2APIC MSRs: 0x800 + (xAPIC register offset >> 4). */
#define X2APIC_ID             0x802
#define X2APIC_ICR            0x830
#define X2APIC_EOI            0x80B
#define X2APIC_SVR            0x80F
#define X2APIC_LVT_TIMER      0x832
#define X2APIC_TIMER_INIT     0x838
#define X2APIC_TIMER_DIV      0x83E

#define SVR_ENABLE            (1u << 8)
#define ICR_DELIVERY_INIT     (5u << 8)
#define ICR_DELIVERY_STARTUP  (6u << 8)
#define ICR_LEVEL_ASSERT      (1u << 14)
#define ICR_ALL_BUT_SELF      (3u << 18)
#define LVT_TIMER_PERIODIC    (1u << 17)
#define TIMER_DIV_16          0x3

#define PIC1_DATA             0x21
#define PIC2_DATA             0xA1

void legacy_pic_mask_all(void)
{
    outb(PIC1_DATA, 0xFF);
    outb(PIC2_DATA, 0xFF);
}

static void spurious_handler(struct trap_frame *f)
{
    (void)f;                       /* no EOI for a spurious interrupt */
}

/* The timer stub: acknowledge, and tick. Nothing else, per the root
 * INVARIANTS.md definition of a stub. */
static void timer_handler(struct trap_frame *f)
{
    (void)f;
    tick_stub();
    apic_eoi();
}

void apic_init(void)
{
    intr_register(VECTOR_SPURIOUS, spurious_handler);
    intr_register(VECTOR_TIMER, timer_handler);
}

void apic_init_cpu(void)
{
    if (!(cpuid(1, 0).ecx & CPUID_1_ECX_X2APIC))
        panic("no x2APIC (boot QEMU with -cpu max)");
    wrmsr(IA32_APIC_BASE, rdmsr(IA32_APIC_BASE) | APIC_BASE_EN | APIC_BASE_EXTD);
    wrmsr(X2APIC_SVR, SVR_ENABLE | VECTOR_SPURIOUS);
}

void apic_ipi_init_all(void)
{
    wrmsr(X2APIC_ICR, ICR_ALL_BUT_SELF | ICR_LEVEL_ASSERT | ICR_DELIVERY_INIT);
}

void apic_ipi_startup_all(uint8_t vector)
{
    wrmsr(X2APIC_ICR, ICR_ALL_BUT_SELF | ICR_LEVEL_ASSERT | ICR_DELIVERY_STARTUP | vector);
}

void apic_eoi(void)
{
    wrmsr(X2APIC_EOI, 0);
}

void apic_timer_start(uint32_t initial_count)
{
    wrmsr(X2APIC_TIMER_DIV, TIMER_DIV_16);
    wrmsr(X2APIC_LVT_TIMER, LVT_TIMER_PERIODIC | VECTOR_TIMER);
    wrmsr(X2APIC_TIMER_INIT, initial_count);
}

uint32_t apic_id(void)
{
    return (uint32_t)rdmsr(X2APIC_ID);
}
