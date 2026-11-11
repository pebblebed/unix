/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from proc/proc_table.lean by `lake build proc_table_gen`.
 * Do not edit. The Lean files hold the table of thread groups as a
 * program (proc_table.lean), the proofs that the table is a list with
 * no group twice, that pids are distinct and an id is handed out
 * once, that a lookup returns the group with the pid or NULL when
 * none has it, that no removal is of a group off the table, and that
 * every section is bounded (proc_table_inv, proc_table_step), and the
 * printer that produced this text. Every function here is called with
 * proc_lock held: the proofs take the lock around each, and that the
 * callers in proc/proc.c do is trusted. The storage and the bad path
 * are proc/proc_table_prims.h's.
 */
#include <stddef.h>
#include <stdint.h>
#include "proc/proc_table.h"
#include "proc/proc_table_prims.h"

uint64_t proc_table_next_id(void);
uint64_t proc_table_enter(struct proc *p);
void proc_table_remove(struct proc *z);
struct proc * proc_table_find(uint64_t want);

uint64_t proc_table_next_id(void)
{
    uint64_t id;
    id = next_pid;
    id = id + 1;
    next_pid = id;
    return id;
}

uint64_t proc_table_enter(struct proc *p)
{
    uint64_t id;
    struct proc *h;
    id = next_pid;
    id = id + 1;
    next_pid = id;
    p->pid = id;
    h = all_procs;
    p->next_all = h;
    all_procs = p;
    return id;
}

void proc_table_remove(struct proc *z)
{
    struct proc *zn;
    struct proc *prev;
    struct proc *q;
    zn = z->next_all;
    prev = NULL;
    q = all_procs;
    while (q != NULL && q != z) {
        prev = q;
        q = q->next_all;
    }
    if (q == NULL) {
        proc_table_bad_remove(z);
    } else {
        if (prev == NULL) {
            all_procs = zn;
        } else {
            prev->next_all = zn;
        }
    }
}

struct proc * proc_table_find(uint64_t want)
{
    struct proc *q;
    uint64_t qp;
    q = all_procs;
    while (q != NULL) {
        qp = q->pid;
        if (qp == want) {
            return q;
        }
        q = q->next_all;
    }
    return q;
}
