/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from arch/x86_64/hal/uaccess_fixup.lean by `lake build
 * uaccess_fixup_gen`. Do not edit. The Lean file holds the fix-up
 * table's walk, the proof that its answer is the model's fixup over
 * the table (walk_is_fixup: the first entry whose site is the
 * frame's rip, for a fault below USER_TOP, and no other), and the
 * printer that produced this text. The table's declaration is
 * hal/uaccess_fixup_prims.h.
 */
#include <stdbool.h>
#include <stdint.h>
#include "arch/x86_64/hal/uaccess_fixup_prims.h"
#include "arch/x86_64/hal/user.h"
#include "arch/x86_64/hal/trap.h"
#include "arch/x86_64/hal/cpu_prims.h"
#include "arch/x86_64/boot/layout.h"

bool uaccess_fixup(struct trap_frame *f);

bool uaccess_fixup(struct trap_frame *f)
{
    uint64_t cr2;
    uint64_t rip;
    uint64_t n;
    uint64_t ret;
    uint64_t i;
    uint64_t s;
    uint64_t land;
    ret = 0;
    cr2 = read_cr2();
    if (cr2 < USER_TOP) {
        rip = f->rip;
        n = (uint64_t)(uaccess_fixup_end - uaccess_fixup_start);
        i = 0;
        while (i < n && ret == 0) {
            s = uaccess_fixup_start[i].site;
            if (s == rip) {
                land = uaccess_fixup_start[i].landing;
                f->rip = land;
                ret = 1;
            } else {
                i = i + 1;
            }
        }
    }
    return ret == 1;
}
