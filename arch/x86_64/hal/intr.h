/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Interrupt masking. Implemented by intr.c, which is generated from
 * intr.lean; intr.c includes this header so a mismatch is a compile
 * error. The theorems about these functions are in intr.lean. */
#pragma once
#include <stdbool.h>

/* Mask interrupts on this CPU; return whether they were unmasked. */
bool intr_disable(void);

/* Set the mask state exactly: unmask if prev, mask otherwise. */
void intr_set(bool prev);

bool intr_enabled(void);

/* Unmask and halt until an interrupt has been delivered; return
 * unmasked. An interrupt latched while masked wakes it immediately
 * (the STI shadow), so "mask; check; intr_wait()" has no lost-wakeup
 * window. Proved in intr.lean. */
void intr_wait(void);
