/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The table of thread groups (proc/INVARIANTS.md, "Table"): every
 * live and zombie group on one list, each with a pid from the one
 * counter thread ids come from too. Implemented by proc_table.c,
 * generated from proc_table.lean, which proves that the list holds no
 * group twice, that pids are distinct and no id is handed out twice
 * (the counter is assumed not to wrap), that a lookup returns the
 * group with the pid or NULL when none has it, and that no removal is
 * of a group off the table.
 *
 * Every function here is called with proc_lock held (proc/proc.h);
 * the table's words (all_procs, next_pid, a group's pid and next_all)
 * are written here and nowhere else, and read elsewhere only under
 * the same lock. */
#pragma once
#include <stdint.h>

struct proc;

/* The next id from the counter: a thread's. */
uint64_t proc_table_next_id(void);

/* p, which is not on the table, joins it with the next id as its pid;
 * the pid. */
uint64_t proc_table_enter(struct proc *p);

/* z, which is on the table, leaves it. The caller is the one context
 * that may remove z: its own last thread's exit, or the wait4 that
 * reaps it. */
void proc_table_remove(struct proc *z);

/* The group on the table with the pid, live or zombie, or NULL. */
struct proc *proc_table_find(uint64_t want);
