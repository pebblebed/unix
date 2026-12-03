/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The trusted side of the emitted proc/exitmark.c (proc/exitmark.lean
 * names each by the text of its call), and the emitted functions'
 * declarations. Called with proc_lock held.
 *
 * p->released is 0 from the group's making (proc_new's memset) until
 * its last thread out has put the group's mm, descriptor table and
 * filesystem context, and 1 from then (proc/proc.c, proc_thread_exit;
 * proc/INVARIANTS.md, "A wait follows the release"). p->state is the
 * tree's word (proc/proc_tree.c), read here. Both are written and
 * read under proc_lock, plain. */
#pragma once
#include <stdint.h>
#include "proc/proc.h"

_Static_assert(PROC_ZOMBIE == 2, "exitmark.lean's PROC_ZOMBIE is 2");

static inline uint64_t proc_state_get(struct proc *p) { return p->state; }
static inline uint64_t proc_released_get(struct proc *p) { return p->released; }
static inline void proc_released_put(struct proc *p) { p->released = 1; }

/* Emitted (exitmark.c). */
void proc_released_set(struct proc *p);
uint64_t proc_collectable(struct proc *p);
