/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from arch/x86_64/hal/trap.lean by `lake build trap_gen`.
 * Do not edit. The Lean file holds the dispatch, the proof that with
 * no handler a CPU exception from ring 0 is written to only by
 * uaccess_fixup(f), at a page fault, and returns only when it landed,
 * every other one reaching the panic (kernel_fault, writer_calls,
 * panic_held), and the printer that produced this text. The trusted
 * remainder (the names, the dump, the handler table) is
 * hal/trap_glue.c, declared in hal/trap_prims.h.
 */
#include <stdint.h>
#include "arch/x86_64/hal/trap.h"
#include "arch/x86_64/hal/trap_prims.h"
#include "arch/x86_64/hal/user.h"
#include "arch/x86_64/hal/smp.h"
#include "arch/x86_64/hal/fpu.h"
#include "devices/console/console.h"
#include "lib/panic.h"

void intr_dispatch(struct trap_frame *f);

void intr_dispatch(struct trap_frame *f)
{
    uint64_t ring;
    uint64_t vec;
    intr_handler_fn fn;
    uint64_t fixed;
    ring = f->cs & 3;
    vec = f->vector;
    if (ring == 3) {
        fpu_user_entered();
    }
    fn = intr_handlers[vec];
    if (fn != 0) {
        fn(f);
        return;
    }
    if (vec < FIRST_EXTERNAL) {
        if (ring == 3) {
            user_fault(f);
            return;
        }
        if (vec == VECTOR_PF) {
            fixed = uaccess_fixup(f);
            if (fixed == 1) {
                return;
            }
        }
        smp_stop_others();
        printk_nolock("\npanic: exception %lu (%s)\n", vec, trap_exception_name(vec));
        trap_frame_print(f);
        panic("unhandled exception");
    } else {
        printk("unexpected interrupt: vector %lu\n", vec);
    }
}
