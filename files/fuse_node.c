/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/fuse_node.lean by `lake build fuse_node_gen`.
 * Do not edit. The Lean files hold a FUSE mount's node table: a
 * LOOKUP answer's vnode found or put in, and a vnode nothing holds
 * taken out for its FORGET; the proofs (fuse_node_inv,
 * fuse_node_step, fuse_node_thm: node_mutex, a node id and a vnode
 * each in at most one slot at every instant, vnode_count,
 * table_live, held_live, get_live, count_owed, evict_count,
 * evict_idle, and fuse_node_tso, the same under x86-TSO: the program
 * has no plain store) and the printer that produced this text. The
 * lock is the adaptive lock through its specification
 * (concurrency/adaptive_spec.lean); vnode_get is files/vnode.c's.
 */
#include <stddef.h>
#include <stdint.h>
#include "files/vfs.h"
#include "files/fuse_fs.h"

_Static_assert(FUSE_NODES_MAX == 1024, "fuse_node.lean: NT");

struct vnode * fnode_get(struct fuse_nodes *t, uint64_t nodeid, struct vnode *nv);
struct vnode * fnode_evict(struct fuse_nodes *t, struct fuse_evicted *o);

struct vnode * fnode_get(struct fuse_nodes *t, uint64_t nodeid, struct vnode *nv)
{
    uint64_t i;
    uint64_t hit;
    uint64_t fr;
    uint64_t k;
    struct vnode *q;
    struct vnode *r;
    adaptive_acquire(&t->lock);
    i = 0;
    hit = FUSE_NODES_MAX;
    fr = FUSE_NODES_MAX;
    while (i < FUSE_NODES_MAX) {
        k = __atomic_load_n(&fnode_slot(t, i)->nid, __ATOMIC_ACQUIRE);
        if (k == nodeid) {
            hit = i;
        }
        q = __atomic_load_n(&fnode_slot(t, i)->nvn, __ATOMIC_ACQUIRE);
        if (q == NULL) {
            fr = i;
        }
        i = i + 1;
    }
    if (hit != FUSE_NODES_MAX) {
        r = __atomic_load_n(&fnode_slot(t, hit)->nvn, __ATOMIC_ACQUIRE);
        vnode_get(r);
        (void)__atomic_fetch_add(&fnode_slot(t, hit)->cnt, 1, __ATOMIC_ACQ_REL);
    } else {
        if (fr != FUSE_NODES_MAX) {
            vnode_get(nv);
            (void)__atomic_exchange_n(&fnode_slot(t, fr)->nvn, nv, __ATOMIC_ACQ_REL);
            (void)__atomic_exchange_n(&fnode_slot(t, fr)->cnt, 1, __ATOMIC_ACQ_REL);
            (void)__atomic_exchange_n(&fnode_slot(t, fr)->nid, nodeid, __ATOMIC_ACQ_REL);
            r = nv;
        } else {
            r = NULL;
        }
    }
    adaptive_release(&t->lock);
    return r;
}

struct vnode * fnode_evict(struct fuse_nodes *t, struct fuse_evicted *o)
{
    uint64_t i;
    struct vnode *r;
    uint64_t en;
    uint64_t ec;
    struct vnode *x;
    uint64_t rc;
    adaptive_acquire(&t->lock);
    i = 0;
    r = NULL;
    en = 0;
    ec = 0;
    while (i < FUSE_NODES_MAX) {
        if (r == NULL) {
            x = __atomic_load_n(&fnode_slot(t, i)->nvn, __ATOMIC_ACQUIRE);
            if (x != NULL) {
                rc = __atomic_load_n(&x->refs, __ATOMIC_ACQUIRE);
                if (rc == 1) {
                    en = __atomic_exchange_n(&fnode_slot(t, i)->nid, 0, __ATOMIC_ACQ_REL);
                    ec = __atomic_exchange_n(&fnode_slot(t, i)->cnt, 0, __ATOMIC_ACQ_REL);
                    (void)__atomic_exchange_n(&fnode_slot(t, i)->nvn, NULL, __ATOMIC_ACQ_REL);
                    r = x;
                }
            }
        }
        i = i + 1;
    }
    adaptive_release(&t->lock);
    (void)__atomic_exchange_n(&o->nodeid, en, __ATOMIC_ACQ_REL);
    (void)__atomic_exchange_n(&o->count, ec, __ATOMIC_ACQ_REL);
    return r;
}
