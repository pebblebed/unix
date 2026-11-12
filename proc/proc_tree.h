/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The parentage tree and the groups' threads (proc/INVARIANTS.md,
 * "Parentage is a tree"): every group's parent, its children on one
 * list through `sibling`, and its threads on one list through
 * `group_next` with their number in `nthreads`. Implemented by
 * proc_tree.c, generated from proc_tree.lean, which proves that the
 * parent words make a forest with every child on its parent's list
 * once, that a group's list is its threads and its count their
 * number, that a group is live exactly while the count is not 0, and
 * that a record in hand is off the table and no other CPU's
 * (proc_tree_thm.lean, and proc_tree_tso.lean for x86-TSO).
 *
 * Every function here is called with proc_lock held (proc/proc.h);
 * the tree's words (a group's state, nthreads, threads, parent,
 * children and sibling, a thread's group_next, and init_proc) are
 * written here alone, and read elsewhere only under the same lock. */
#pragma once
#include <stdint.h>

struct proc;
struct thread;

/* p, fresh and zeroed and on no list, joins the table (its pid) and
 * the tree: live with one thread to come, no threads listed yet, no
 * children, parent `parent` (the caller's live group, or NULL for the
 * one the kernel starts) and on its list; init_proc if its pid is
 * INIT_PID. The pid. */
uint64_t proc_tree_enter(struct proc *p, struct proc *parent);

/* One more thread in p, a live group of the caller's: the count goes
 * up and the new thread's id, from the pids' counter. */
uint64_t proc_tree_thread_in(struct proc *p);

/* tj, made by the caller in this section and on no list, goes on p's
 * list of threads. */
void proc_tree_thread_join(struct proc *p, struct thread *tj);

/* tj, the caller itself and on p's list, comes off it, once. */
void proc_tree_thread_leave(struct proc *p, struct thread *tj);

/* One thread fewer in p, the caller's group: the threads left. */
uint64_t proc_tree_thread_out(struct proc *p);

/* p, whose last thread has just been counted out, is a zombie. Its
 * children go to init (each through proc_tree_orphaned, p being the
 * link its group may lose), or, when init is gone or is p, lose
 * their parent, the zombies among them leaving the table and freed
 * (proc_tree_free); init_proc is cleared if p is init; a p with no
 * parent leaves the table, for the caller to free after the release.
 * The parent. */
struct proc *proc_tree_exit(struct proc *p);

/* z, a zombie child of p that the same section's scan found, comes
 * off p's children and off the table; the caller frees it. */
void proc_tree_reap(struct proc *p, struct proc *z);
