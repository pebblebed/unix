/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The tree's trusted parts, for the generated proc_tree.c: the
 * storage's names and the bad paths
 * (arch/x86_64/INVARIANTS.md, "proc/proc_tree_prims.h"). The model
 * (proc_tree.lean) names a group or a thread by a number and none by
 * 0; the C names each by its address and none by NULL or
 * THREAD_NONE. */
#pragma once
#include <stdint.h>
#include "proc/proc.h"
#include "threads/thread.h"
#include "lib/panic.h"

/* pid 1, the group the kernel starts (proc_start_init). */
#define INIT_PID 1

/* pid 1 while it lives (proc/proc.c), under proc_lock, NULL at boot
 * as the model's memory is 0. */
extern struct proc *init_proc;

/* The bad paths: a reap of a group that is not on its parent's list
 * of children, and a thread's leave from a group that does not list
 * it. Their callers reap only what their scan found and leave only
 * their own group, once; they do not return, and in the model
 * (proc_tree.lean) they are primitives that write nothing. */
static inline __attribute__((noreturn)) void proc_tree_bad_child(struct proc *p, struct proc *z)
{
    panic("proc: pid %lu is not a child of pid %lu", z->pid, p->pid);
}

static inline __attribute__((noreturn)) void proc_tree_bad_thread(struct proc *p, struct thread *tj)
{
    panic("proc: thread %lu is not listed in pid %lu", thread_tid(tj), p->pid);
}
