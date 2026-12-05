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
#include "scheduler/sched.h"
#include "concurrency/xcall.h"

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
#define X2APIC_TIMER_CUR      0x839
#define X2APIC_TIMER_DIV      0x83E

#define SVR_ENABLE            (1u << 8)
#define ICR_DELIVERY_INIT     (5u << 8)
#define ICR_DELIVERY_STARTUP  (6u << 8)
#define ICR_LEVEL_ASSERT      (1u << 14)
#define ICR_ALL_BUT_SELF      (3u << 18)
#define LVT_TIMER_PERIODIC    (1u << 17)
#define LVT_MASKED            (1u << 16)
#define TIMER_DIV_16          0x3

#define PIC1_DATA             0x21
#define PIC2_DATA             0xA1

/* The 8254 PIT: channel 2 is gated and read back through port 0x61. */
#define PIT_CH2               0x42
#define PIT_CMD               0x43
#define PIT_GATE_PORT         0x61
#define PIT_GATE2             0x01       /* bit 0: channel 2 gate */
#define PIT_SPEAKER           0x02       /* bit 1: speaker data; keep off */
#define PIT_OUT2              0x20       /* bit 5: channel 2 output */
#define PIT_CH2_MODE0_LOHI    0xB0       /* channel 2, lo/hi byte, mode 0, binary */
#define PIT_HZ                1193182u

uint32_t apic_timer_period_count;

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

/* The reschedule IPI's stub: the scheduler's need-resched, and ack. */
static void resched_handler(struct trap_frame *f)
{
    (void)f;
    sched_resched_stub();
    apic_eoi();
}

/* The cross-call IPI's stub: drain the mailbox, running each handler
 * (root INVARIANTS.md, the fourth thing a stub may do), and ack. */
static void xcall_handler(struct trap_frame *f)
{
    (void)f;
    xcall_drain();
    apic_eoi();
}

/* The stop IPI's stub: this CPU is done. No EOI: nothing follows. */
static void stop_handler(struct trap_frame *f)
{
    (void)f;
    for (;;)
        hlt();                     /* entry masked interrupts; HLT masked is forever */
}

void apic_init(void)
{
    intr_register(VECTOR_SPURIOUS, spurious_handler);
    intr_register(VECTOR_TIMER, timer_handler);
    intr_register(VECTOR_RESCHED, resched_handler);
    intr_register(VECTOR_XCALL, xcall_handler);
    intr_register(VECTOR_STOP, stop_handler);
}

/* One measurement: the APIC timer's counts across one period of PIT
 * channel 2. The APIC timer, masked and one-shot, is started from its
 * maximum BEFORE the PIT's count is written, and read after OUT2 is
 * seen high. Channel 2 in mode 0 counts down from the write of its
 * count once the gate is high (the 8254), or from the write whatever
 * the gate (QEMU's model of it, seen by a probe: PEB-1175); either
 * way the period lies inside the stretch the APIC timer counted. So a
 * measurement is never below the true count. It is above it by any
 * time this CPU did not execute between the two ends (a
 * system-management interrupt; under an emulator, its thread off the
 * host's CPU), which nothing here sees, and by three port writes. */
static uint32_t calibrate_once(void)
{
    uint16_t pit = (uint16_t)(PIT_HZ * TICK_MS / 1000);
    uint8_t gate = inb(PIT_GATE_PORT) & (uint8_t)~(PIT_GATE2 | PIT_SPEAKER);
    outb(PIT_GATE_PORT, gate);                        /* gate low */
    outb(PIT_CMD, PIT_CH2_MODE0_LOHI);                /* mode 0, no count yet */
    wrmsr(X2APIC_TIMER_DIV, TIMER_DIV_16);
    wrmsr(X2APIC_LVT_TIMER, LVT_MASKED | VECTOR_TIMER);  /* one-shot, no interrupt */
    wrmsr(X2APIC_TIMER_INIT, 0xFFFFFFFFu);            /* the APIC timer counts from here */
    outb(PIT_CH2, (uint8_t)pit);
    outb(PIT_CH2, (uint8_t)(pit >> 8));               /* the period begins here at the earliest */
    outb(PIT_GATE_PORT, gate | PIT_GATE2);            /* and here at the latest */
    while (!(inb(PIT_GATE_PORT) & PIT_OUT2))
        pause();
    uint32_t left = (uint32_t)rdmsr(X2APIC_TIMER_CUR);
    wrmsr(X2APIC_TIMER_INIT, 0);                      /* stop */
    outb(PIT_GATE_PORT, gate);
    return 0xFFFFFFFFu - left;
}

/* A measurement errs upward only, so the smallest is the best; the
 * question is when to stop measuring. That two agree is not enough:
 * under an emulator whose thread loses its host's CPU for about the
 * same stretch each time, lengthened measurements bunch within half a
 * part in 100 of each other, and two of a bunch can come before any
 * clean one (Linear PEB-1189: seven emulators on four cores, 37 boots
 * of 517 took a period not clean under the rule before this one,
 * which stopped at five once two were within 1/64). So:
 *
 *   The first measurement is made and thrown away. Under the emulator
 *   it is never clean (its first pass through calibrate_once is the
 *   longer by more than 1/CALIBRATE_AGREE of the period).
 *   QUIET. If the next CALIBRATE_QUIET all lie within
 *   1/CALIBRATE_AGREE of their smallest, nothing is disturbing the
 *   measurement, and the smallest is taken.
 *   LOUD. Otherwise at least CALIBRATE_LOUD are made, and the
 *   smallest is taken once the next smallest is within
 *   1/CALIBRATE_AGREE of it; more are made until then, to
 *   CALIBRATE_MAX, past which the boot panics rather than run on a
 *   period nothing vouches for.
 *
 * 1/CALIBRATE_AGREE is wider than clean measurements of one boot lie
 * apart and narrower than a bunch was seen to be. Replayed on those
 * 517 boots' recorded measurements and on 120 of a host less loaded:
 * no period not clean was taken; the less loaded host stopped at
 * QUIET in 92 of 120. NOT PROMISED: a host that takes the CPU from
 * this code often enough, by stretches alike enough, can still have
 * a long period taken (arch/x86_64/INVARIANTS.md, hal/apic.c,
 * calibration). The cost is a period T for each measurement: six on
 * a quiet machine, CALIBRATE_LOUD + 1 or more where QUIET fails.
 * (CALIBRATE_MAX was 32 until Linear PEB-1185.) */
#define CALIBRATE_QUIET 5
#define CALIBRATE_LOUD  64
#define CALIBRATE_MAX   256
#define CALIBRATE_AGREE 1024

uint32_t apic_timer_calibrate(unsigned *runs)
{
    uint32_t lo = 0xFFFFFFFFu;
    uint32_t next = 0xFFFFFFFFu;
    uint32_t hi = 0;
    unsigned n = 0;
    (void)calibrate_once();                 /* the first: thrown away */
    while (n < CALIBRATE_MAX) {
        uint32_t c = calibrate_once();
        n++;
        if (c > hi)
            hi = c;
        if (c < lo) {
            next = lo;
            lo = c;
        } else if (c < next) {
            next = c;
        }
        if (n == CALIBRATE_QUIET && hi - lo <= lo / CALIBRATE_AGREE)
            break;                          /* QUIET: all of them agree */
        if (n >= CALIBRATE_LOUD && next - lo <= lo / CALIBRATE_AGREE)
            break;                          /* LOUD: the two smallest agree */
    }
    if (lo < 1000 || lo == 0xFFFFFFFFu || next - lo > lo / CALIBRATE_AGREE)
        panic("timer calibration: %u measurements, the two smallest %u and %u counts in %u ms",
              n, lo, next, TICK_MS);
    apic_timer_period_count = lo;
    *runs = n;
    return lo;
}

void apic_ipi_send(uint32_t apic_id, uint8_t vector)
{
    wrmsr(X2APIC_ICR, ((uint64_t)apic_id << 32) | vector);
}

void apic_ipi_send_others(uint8_t vector)
{
    wrmsr(X2APIC_ICR, ICR_ALL_BUT_SELF | vector);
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
