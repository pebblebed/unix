/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/tmpfs_held.lean by `lake build tmpfs_held_gen`.
 * Do not edit. The Lean files hold the three functions, the proofs
 * (files/tmpfs_held_thm.lean: held_is_uses, vnode_count,
 * storage_count, in_use_live, freed_clean, get_counts_live,
 * leaves_zero, zero_stays, handout_from_zero, unit_beside,
 * release_not_last, handout_put_not_last, busy_exact, quiet,
 * no_handout, teardown_counts, teardown_leaves_none, freed_once,
 * release_reads_zero, name_lock_mutex, name_lock_outlives; inv_tso
 * and quiet_tso: the same under x86-TSO) and the printer that
 * produced this text.
 *
 * A tmpfs node is two: the storage node, the filesystem's own record
 * (n->own, counted by the filesystem's own references), and the
 * vnode (n->v), the one in the rest of the kernel's hands, in use
 * while its count is not zero. tf->held counts the nodes in use.
 * The name lock is the adaptive lock through its specification
 * (concurrency/adaptive_spec.lean); vnode_put is files/vnode.c's.
 * The callers (files/tmpfs.c, files/vfs.c) are trusted C: what the
 * proofs assume of them is files/INVARIANTS.md's list.
 */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "files/vfs.h"
#include "files/tmpfs.h"

void tmpfs_hand_out(struct tmpfs *tf, struct tmpfs_node *n);
void tmpfs_held_release(struct tmpfs *tf, struct tmpfs_node *n);
uint64_t tmpfs_held_busy(struct tmpfs *tf);

void tmpfs_hand_out(struct tmpfs *tf, struct tmpfs_node *n)
{
    uint64_t got;
    uint64_t lk;
    uint64_t c;
    uint64_t sn;
    got = 0;
    lk = 0;
    c = __atomic_load_n(&n->v.refs, __ATOMIC_ACQUIRE);
    while (got == 0 && (c != 0 || lk == 0)) {
        if (c != 0) {
            sn = c;
            (void)__atomic_compare_exchange_n(&n->v.refs, &sn, c + 1, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
            if (sn == c) {
                got = 1;
            } else {
                c = sn;
            }
        } else {
            adaptive_acquire(&tf->lock);
            lk = 1;
            c = __atomic_load_n(&n->v.refs, __ATOMIC_ACQUIRE);
        }
    }
    if (got == 0) {
        (void)__atomic_fetch_add(&tf->held, 1, __ATOMIC_ACQ_REL);
        (void)__atomic_exchange_n(&n->v.refs, 1, __ATOMIC_ACQ_REL);
    }
    if (lk != 0) {
        adaptive_release(&tf->lock);
    }
    if (got != 0) {
        vnode_put(&n->own);
    }
}

void tmpfs_held_release(struct tmpfs *tf, struct tmpfs_node *n)
{
    uint64_t oh;
    uint64_t sh;
    vnode_put(&n->own);
    oh = __atomic_load_n(&tf->held, __ATOMIC_ACQUIRE);
    sh = oh;
    (void)__atomic_compare_exchange_n(&tf->held, &sh, oh - 1, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
    while (sh != oh) {
        oh = sh;
        sh = oh;
        (void)__atomic_compare_exchange_n(&tf->held, &sh, oh - 1, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
    }
}

uint64_t tmpfs_held_busy(struct tmpfs *tf)
{
    uint64_t h;
    uint64_t r;
    uint64_t bz;
    adaptive_acquire(&tf->lock);
    h = __atomic_load_n(&tf->held, __ATOMIC_ACQUIRE);
    r = __atomic_load_n(&tf->rootn->v.refs, __ATOMIC_ACQUIRE);
    adaptive_release(&tf->lock);
    if (h != 1 || r != 2) {
        bz = 1;
    } else {
        bz = 0;
    }
    return bz;
}
