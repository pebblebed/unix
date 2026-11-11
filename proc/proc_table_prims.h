/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The group table's trusted parts, for the generated proc_table.c:
 * the storage's names and the bad path
 * (arch/x86_64/INVARIANTS.md, "proc/proc_table_prims.h"). The model
 * (proc_table.lean) names a group by a number and no group by 0; the
 * C names it by its address and no group by NULL. */
#pragma once
#include <stdint.h>
#include "proc/proc.h"
#include "lib/panic.h"

/* The table's head and the counter (proc/proc.c), under proc_lock,
 * zero at boot as the model's memory is. */
extern struct proc *all_procs;
extern uint64_t next_pid;

/* The bad path: a removal of a group that is not on the table. Dead
 * in the model (proc_table_step.lean, remove_dead), whose callers
 * remove only what they entered; it does not return, and the model's
 * falls through writing nothing. */
static inline __attribute__((noreturn)) void proc_table_bad_remove(struct proc *z)
{
    panic("proc: pid %lu is not in the table", z->pid);
}
