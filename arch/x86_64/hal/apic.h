/* Copyright 2026 Pebblebed Management Company, LLC. */
#pragma once
#include <stdint.h>

/* Vectors. 32..255 are ours to assign; 0xFF is the spurious vector. */
#define VECTOR_TIMER     32
#define VECTOR_RESCHED   33      /* the reschedule IPI: its stub sets need-resched */
#define VECTOR_SERIAL    34      /* COM1's receive interrupt through the I/O APIC: its stub posts to
                                    the serial thread (hal/serial.c) */
#define VECTOR_KEYBOARD  35      /* the PS/2 keyboard's interrupt through the I/O APIC: its stub posts to
                                    the keyboard thread (hal/keyboard.c) */
#define VECTOR_BLK       37      /* virtio block INTx */
#define VECTOR_NET       36      /* the virtio network device's INTx through the I/O APIC, level: its stub
                                    reads the device's ISR status, posts to the network thread
                                    (devices/virtio/virtio_net.c) */
#define VECTOR_XCALL     0xF0    /* the cross-call IPI: its stub drains the mailbox; priority
                                    class 15, above every device vector (arch/INVARIANTS.md) */
#define VECTOR_STOP      0xF1    /* the stop IPI, for panic: mask and halt, never acknowledged */
#define VECTOR_SPURIOUS  0xFF

/* Mask the legacy 8259 PICs so nothing arrives on vectors 8..15. */
void legacy_pic_mask_all(void);

/* Register the APIC's vectors. Once, on the boot CPU. */
void apic_init(void);

/* Enable this CPU's local APIC in x2APIC mode. Every CPU. Panics if
 * the CPU has no x2APIC. */
void apic_init_cpu(void);

/* INIT, then start-up IPI with the given vector (page number of the
 * trampoline), to every CPU but this one. */
void apic_ipi_init_all(void);
void apic_ipi_startup_all(uint8_t vector);

/* Signal end of interrupt to the local APIC. Called by a stub. */
void apic_eoi(void);

/* Measure the local APIC timer against PIT channel 2: the number of
 * timer counts (at the divider configured in apic.c) in one tick
 * period, TICK_MS. A measurement errs upward only (apic.c,
 * calibrate_once). The first is thrown away; the result is the
 * smallest of the next five when all five are within 1/1024 of it,
 * and otherwise the smallest of 64 or more, taken once the next
 * smallest is within 1/1024 of it; *runs is how many were kept.
 * Panics when no two of CALIBRATE_MAX (apic.c, 256) agree so. Boot
 * CPU, once, before the timer
 * starts; the APICs share a bus clock, so every CPU uses the result.
 * Interrupts masked. */
#define TICK_HZ 100
#define TICK_MS (1000 / TICK_HZ)             /* T = 10 ms; arch/x86_64/INVARIANTS.md */
uint32_t apic_timer_calibrate(unsigned *runs);

/* The calibrated count; set by apic_timer_calibrate, read by every
 * CPU's apic_timer_start caller. */
extern uint32_t apic_timer_period_count;

/* Start the local APIC timer in periodic mode at the given initial
 * count with the divider configured in apic.c, delivering
 * VECTOR_TIMER to this CPU every T = count * divider bus cycles. */
void apic_timer_start(uint32_t initial_count);

/* Send vector to the CPU with the given APIC id (fixed delivery), or
 * to every CPU but this one. */
void apic_ipi_send(uint32_t apic_id, uint8_t vector);
void apic_ipi_send_others(uint8_t vector);

uint32_t apic_id(void);
