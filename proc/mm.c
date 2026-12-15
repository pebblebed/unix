/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from proc/mm.lean by `lake build mm_gen`. Do not edit.
 * The Lean files hold the mm's four functions, the proofs
 * (proc/mm_thm.lean: count_is_holders, counted_live, freed_clean,
 * get_counts_live, put_counts_live, last_put_alone, fork_free_alone,
 * space_in_hand, space_put_once, exe_count, exe_get_live,
 * exe_put_live, exe_put_once, exe_freed_clean, group_mm_live,
 * one_mm_a_space, call_holds_groups, lock_outlives, lock_mutex,
 * fork_excludes_call, sole_thread; inv_tso and lock_outlives_tso:
 * the same under x86-TSO) and the printer that produced this text.
 * The lock is the adaptive lock through its specification
 * (concurrency/adaptive_spec.lean); a record is made and freed, and
 * the bookkeeping copied, by proc/mm_alloc.c; a space is forked and
 * put by vm/space.h's; an executable vnode is taken and put by
 * files/wcount.h's image wrappers. The callers (proc/proc.c,
 * proc/exec.c, proc/sys.c)
 * are trusted C: what the proofs assume of them is
 * proc/INVARIANTS.md's list.
 */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "proc/mm.h"
#include "proc/mm_prims.h"
#include "vm/space.h"
#include "files/wcount.h"

struct mm * mm_new(struct space *S, struct vnode *E);
struct mm * mm_fork(struct mm *mm);
struct mm * mm_get(struct mm *mm);
void mm_put(struct mm *mm);

struct mm * mm_new(struct space *S, struct vnode *E)
{
    struct mm *n;
    n = mm_alloc();
    if (n != NULL) {
        (void)__atomic_exchange_n(&n->exe, E, __ATOMIC_ACQ_REL);
        (void)__atomic_exchange_n(&n->space, S, __ATOMIC_ACQ_REL);
    }
    return n;
}

struct mm * mm_fork(struct mm *mm)
{
    struct mm *n;
    struct space *ns;
    struct space *sp;
    struct vnode *ex;
    n = mm_alloc();
    if (n == NULL) {
        return n;
    }
    adaptive_acquire(&mm->lock);
    sp = __atomic_load_n(&mm->space, __ATOMIC_ACQUIRE);
    ns = space_fork(sp);
    if (ns != NULL) {
        ex = __atomic_load_n(&mm->exe, __ATOMIC_ACQUIRE);
        if (ex != NULL) {
            vnode_image_get(ex);
            (void)__atomic_exchange_n(&n->exe, ex, __ATOMIC_ACQ_REL);
        }
        (void)__atomic_exchange_n(&n->space, ns, __ATOMIC_ACQ_REL);
        mm_account_copy(n, mm);
    }
    adaptive_release(&mm->lock);
    if (ns == NULL) {
        mm_free(n);
        n = NULL;
    }
    return n;
}

struct mm * mm_get(struct mm *mm)
{
    (void)__atomic_fetch_add(&mm->refs, 1, __ATOMIC_ACQ_REL);
    return mm;
}

void mm_put(struct mm *mm)
{
    uint64_t ov;
    uint64_t sn;
    struct vnode *ex;
    struct space *sp;
    ov = __atomic_load_n(&mm->refs, __ATOMIC_ACQUIRE);
    sn = ov;
    (void)__atomic_compare_exchange_n(&mm->refs, &sn, ov - 1, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
    while (sn != ov) {
        ov = sn;
        sn = ov;
        (void)__atomic_compare_exchange_n(&mm->refs, &sn, ov - 1, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
    }
    if (ov != 1) {
        return;
    }
    ex = __atomic_exchange_n(&mm->exe, NULL, __ATOMIC_ACQ_REL);
    if (ex != NULL) {
        vnode_image_put(ex);
    }
    sp = __atomic_exchange_n(&mm->space, NULL, __ATOMIC_ACQ_REL);
    space_put(sp);
    mm_free(mm);
}
