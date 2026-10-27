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
