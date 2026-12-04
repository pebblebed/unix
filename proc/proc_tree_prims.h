/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The tree's trusted parts, for the generated proc_tree.c: the
 * storage's names, the exit's two calls and the bad paths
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

/* The exit's two calls out of the model (proc/proc.c), each with
 * proc_lock held; in the model the first is a primitive that writes
 * nothing and the second the allocator's exchange of `used`.
 * proc_tree_orphaned(c, p): c, just given to init by p's exit, is
 * told if its process group is now orphaned with a stopped member
 * (SIGHUP, then SIGCONT, to the group), and init is sent SIGCHLD and
 * woken if c is a zombie already released; it writes none of the
 * tree's words. proc_tree_free(c): c, an orphaned zombie the exit has taken
 * off the table, in no other hand, is freed. */
void proc_tree_orphaned(struct proc *c, struct proc *p);
void proc_tree_free(struct proc *p);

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
