/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from proc/exitmark.lean by `lake build exitmark_gen`. Do
 * not edit. The Lean file holds the mark a group's last thread sets
 * once the group's mm, descriptors and filesystem context are put,
 * and wait4's test of it, as a program whose exit makes the three
 * puts before it calls proc_released_set and whose wait collects
 * only where proc_collectable answers so; the proofs that a group
 * marked has its puts made and a group collected is marked
 * (released_after, collect_follows_release); and the printer that
 * produced this text. That proc/proc.c's exit and wait4 are that
 * program is trusted. Both are called with proc_lock held. The words
 * are proc/exitmark_prims.h's.
 */
#include <stdint.h>
#include "proc/exitmark_prims.h"

void proc_released_set(struct proc *p);
uint64_t proc_collectable(struct proc *p);

void proc_released_set(struct proc *p)
{
    proc_released_put(p);
}

uint64_t proc_collectable(struct proc *p)
{
    uint64_t cs;
    uint64_t rl;
    uint64_t r;
    cs = proc_state_get(p);
    rl = proc_released_get(p);
    r = 0;
    if (cs == PROC_ZOMBIE && rl != 0) {
        r = 1;
    }
    return r;
}
