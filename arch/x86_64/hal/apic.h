/* Copyright 2026 Pebblebed Management Company, LLC. */
#pragma once
#include <stdint.h>

/* Vectors. 32..255 are ours to assign; 0xFF is the spurious vector. */
#define VECTOR_TIMER     32
#define VECTOR_SPURIOUS  0xFF

/* Mask the legacy 8259 PICs so nothing arrives on vectors 8..15. */
void legacy_pic_mask_all(void);

/* Enable this CPU's local APIC in x2APIC mode. Panics if the CPU has
 * no x2APIC. */
void apic_init(void);

/* Signal end of interrupt to the local APIC. Called by a stub. */
void apic_eoi(void);

/* Start the local APIC timer in periodic mode at the given initial
 * count with the divider configured in apic.c, delivering
 * VECTOR_TIMER to this CPU. The period in seconds is unknown until
 * calibration exists (PLAN.md); T stays symbolic. */
void apic_timer_start(uint32_t initial_count);

uint32_t apic_id(void);
