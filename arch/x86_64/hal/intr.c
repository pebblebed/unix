/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from arch/x86_64/hal/intr.lean by `lake build intr_gen`.
 * Do not edit. The Lean file holds the model, the proofs, and the
 * printer that produced this text.
 */
#include "arch/x86_64/hal/intr_prims.h"
#include "arch/x86_64/hal/intr.h"

bool intr_disable(void);
void intr_set(bool prev);
bool intr_enabled(void);
void intr_wait(void);

bool intr_disable(void)
{
    bool was = read_IF();
    cli();
    return was;
}

void intr_set(bool prev)
{
    if (prev) {
        sti();
    } else {
        cli();
    }
}

bool intr_enabled(void)
{
    bool f = read_IF();
    return f;
}

void intr_wait(void)
{
    sti();
    hlt();
}
