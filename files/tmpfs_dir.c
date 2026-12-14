/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/tmpfs_dir.lean by `lake build tmpfs_dir_gen`.
 * Do not edit. The Lean files hold a tmpfs directory's eight
 * operations, each one section of the tmpfs's name lock: a name
 * looked up, with the reference taken inside the section; a record
 * put at the list's head under a name no record has, with the name's
 * reference to its node; a name's record taken out of the list and
 * its reference put through tmpfs_unlinked after the release (the
 * wrapper sets the exact removed node's ctime, outside the model);
 * the record of the greatest cookie below a position; the root,
 * parent and orphan; rename (tmpfs_dir_rename.lean, locked_safe
 * in tmpfs_dir_rename_check); the proofs (tmpfs_dir_inv, tmpfs_dir_step,
 * tmpfs_dir_thm: name_mutex, dir_list, vnode_count, named_live,
 * get_live, lookup_sees, insert_sees, link_unnamed, remove_sees,
 * link_count, record_once, freed_unnamed, and tmpfs_dir_tso, the same under
 * x86-TSO: the program has no plain store) and the printer that
 * produced this text. The lock is the adaptive lock through its
 * specification (concurrency/adaptive_spec.lean); a name's bytes,
 * a record's report and the records' storage are files/tmpfs.c's
 * (files/tmpfs_prims.h), trusted.
 */
#include <stddef.h>
#include <stdint.h>
#include "files/vfs.h"
#include "files/tmpfs.h"
#include "files/tmpfs_prims.h"

struct vnode * tmpfs_dir_lookup(struct tmpfs *tf, struct vnode *d, const char *name, uint64_t len);
struct vnode * tmpfs_dir_insert(struct tmpfs *tf, struct vnode *d, struct tmpfs_ent *e, struct vnode *x, uint64_t kd, uint64_t nw, const char *name, uint64_t len, uint64_t *err);
struct tmpfs_ent * tmpfs_dir_remove(struct tmpfs *tf, struct vnode *d, uint64_t wd, const char *name, uint64_t len, uint64_t *err);
uint64_t tmpfs_dir_next(struct tmpfs *tf, struct vnode *d, uint64_t pos, struct kdirent *out);
void tmpfs_dir_root(struct tmpfs *tf, struct vnode *x);
struct vnode * tmpfs_dir_parent(struct tmpfs *tf, struct vnode *x);
struct vnode * tmpfs_dir_orphan(struct tmpfs *tf, struct vnode *x);
uint64_t tmpfs_dir_rename(struct tmpfs *tf, struct vnode *sd, const char *sn, uint64_t sl, struct vnode *dd, const char *dn, uint64_t dl, uint64_t noreplace, uint64_t slash);

struct vnode * tmpfs_dir_lookup(struct tmpfs *tf, struct vnode *d, const char *name, uint64_t len)
{
    uint64_t ok;
    struct vnode *x;
    struct tmpfs_ent *cur;
    adaptive_acquire(&tf->lock);
    x = NULL;
    cur = __atomic_load_n(&tmpfs_nd(d)->dir.head, __ATOMIC_ACQUIRE);
    while (cur != NULL && x == NULL) {
        ok = tmpfs_name_eq(cur, name, len);
        if (ok != 0) {
            x = __atomic_load_n(&cur->node, __ATOMIC_ACQUIRE);
            vnode_get(x);
        } else {
            cur = __atomic_load_n(&cur->next, __ATOMIC_ACQUIRE);
        }
    }
    adaptive_release(&tf->lock);
    return x;
}

struct vnode * tmpfs_dir_insert(struct tmpfs *tf, struct vnode *d, struct tmpfs_ent *e, struct vnode *x, uint64_t kd, uint64_t nw, const char *name, uint64_t len, uint64_t *err)
{
    uint64_t ok;
    uint64_t er;
    struct vnode *x2;
    struct tmpfs_ent *cur;
    uint64_t ds;
    uint64_t nl;
    uint64_t c;
    struct tmpfs_ent *nx;
    er = 0;
    adaptive_acquire(&tf->lock);
    x2 = NULL;
    cur = __atomic_load_n(&tmpfs_nd(d)->dir.head, __ATOMIC_ACQUIRE);
    while (cur != NULL && x2 == NULL) {
        ok = tmpfs_name_eq(cur, name, len);
        if (ok != 0) {
            x2 = __atomic_load_n(&cur->node, __ATOMIC_ACQUIRE);
            vnode_get(x2);
        } else {
            cur = __atomic_load_n(&cur->next, __ATOMIC_ACQUIRE);
        }
    }
    if (x2 == NULL) {
        ds = __atomic_load_n(&tmpfs_nd(d)->state, __ATOMIC_ACQUIRE);
        if (ds == TMPFS_LIVE) {
            nl = __atomic_load_n(&x->nlink, __ATOMIC_ACQUIRE);
            if (nw != 0 || nl != 0) {
                tmpfs_ent_name(e, name, len);
                c = __atomic_load_n(&tmpfs_nd(d)->dir.nextc, __ATOMIC_ACQUIRE);
                (void)__atomic_exchange_n(&tmpfs_nd(d)->dir.nextc, c + 1, __ATOMIC_ACQ_REL);
                (void)__atomic_exchange_n(&e->cookie, c, __ATOMIC_ACQ_REL);
                vnode_get(x);
                (void)__atomic_exchange_n(&x->nlink, nl + 1, __ATOMIC_ACQ_REL);
                (void)__atomic_exchange_n(&e->node, x, __ATOMIC_ACQ_REL);
                nx = __atomic_load_n(&tmpfs_nd(d)->dir.head, __ATOMIC_ACQUIRE);
                (void)__atomic_exchange_n(&e->next, nx, __ATOMIC_ACQ_REL);
                (void)__atomic_exchange_n(&tmpfs_nd(d)->dir.head, e, __ATOMIC_ACQ_REL);
                if (kd != 0) {
                    ds = __atomic_load_n(&tmpfs_nd(x)->state, __ATOMIC_ACQUIRE);
                    if (ds == 0) {
                        c = __atomic_load_n(&x->nlink, __ATOMIC_ACQUIRE);
                        (void)__atomic_exchange_n(&x->nlink, c + 1, __ATOMIC_ACQ_REL);
                        (void)__atomic_exchange_n(&tmpfs_nd(x)->state, TMPFS_LIVE, __ATOMIC_ACQ_REL);
                        vnode_get(d);
                        c = __atomic_load_n(&d->nlink, __ATOMIC_ACQUIRE);
                        (void)__atomic_exchange_n(&d->nlink, c + 1, __ATOMIC_ACQ_REL);
                        (void)__atomic_exchange_n(&tmpfs_nd(x)->parent, d, __ATOMIC_ACQ_REL);
                    }
                }
            } else {
                er = ERR(ENOENT);
            }
        } else {
            er = ERR(ENOENT);
        }
    }
    adaptive_release(&tf->lock);
    *err = er;
    return x2;
}

struct tmpfs_ent * tmpfs_dir_remove(struct tmpfs *tf, struct vnode *d, uint64_t wd, const char *name, uint64_t len, uint64_t *err)
{
    uint64_t ok;
    uint64_t er;
    struct vnode *nd;
    struct tmpfs_ent *prev;
    struct tmpfs_ent *cur;
    struct vnode *vx;
    uint64_t ds;
    struct tmpfs_ent *nx;
    uint64_t c;
    struct vnode *p;
    er = 0;
    adaptive_acquire(&tf->lock);
    nd = NULL;
    prev = NULL;
    cur = __atomic_load_n(&tmpfs_nd(d)->dir.head, __ATOMIC_ACQUIRE);
    while (cur != NULL && nd == NULL && er == 0) {
        ok = tmpfs_name_eq(cur, name, len);
        if (ok != 0) {
            vx = __atomic_load_n(&cur->node, __ATOMIC_ACQUIRE);
            ds = __atomic_load_n(&tmpfs_nd(vx)->state, __ATOMIC_ACQUIRE);
            if (wd == 0) {
                if (ds != 0) {
                    er = ERR(EISDIR);
                }
            } else {
                if (ds != TMPFS_LIVE) {
                    er = ERR(ENOTDIR);
                } else {
                    nx = __atomic_load_n(&tmpfs_nd(vx)->dir.head, __ATOMIC_ACQUIRE);
                    if (nx != NULL) {
                        er = ERR(ENOTEMPTY);
                    }
                }
            }
            if (er == 0) {
                nx = __atomic_load_n(&cur->next, __ATOMIC_ACQUIRE);
                if (prev == NULL) {
                    (void)__atomic_exchange_n(&tmpfs_nd(d)->dir.head, nx, __ATOMIC_ACQ_REL);
                } else {
                    (void)__atomic_exchange_n(&prev->next, nx, __ATOMIC_ACQ_REL);
                }
                nd = __atomic_exchange_n(&cur->node, NULL, __ATOMIC_ACQ_REL);
                c = __atomic_load_n(&nd->nlink, __ATOMIC_ACQUIRE);
                (void)__atomic_exchange_n(&nd->nlink, c - 1, __ATOMIC_ACQ_REL);
                if (wd != 0) {
                    p = __atomic_load_n(&tmpfs_nd(nd)->parent, __ATOMIC_ACQUIRE);
                    (void)__atomic_exchange_n(&tmpfs_nd(nd)->state, TMPFS_DEAD, __ATOMIC_ACQ_REL);
                    c = __atomic_load_n(&nd->nlink, __ATOMIC_ACQUIRE);
                    (void)__atomic_exchange_n(&nd->nlink, c - 1, __ATOMIC_ACQ_REL);
                    if (p != NULL) {
                        c = __atomic_load_n(&p->nlink, __ATOMIC_ACQUIRE);
                        (void)__atomic_exchange_n(&p->nlink, c - 1, __ATOMIC_ACQ_REL);
                    }
                }
            }
        } else {
            prev = cur;
            cur = __atomic_load_n(&cur->next, __ATOMIC_ACQUIRE);
        }
    }
    adaptive_release(&tf->lock);
    if (nd != NULL) {
        tmpfs_unlinked(nd);
    } else {
        cur = NULL;
    }
    *err = er;
    return cur;
}

uint64_t tmpfs_dir_next(struct tmpfs *tf, struct vnode *d, uint64_t pos, struct kdirent *out)
{
    struct tmpfs_ent *best;
    uint64_t bc;
    struct tmpfs_ent *cur;
    uint64_t c;
    adaptive_acquire(&tf->lock);
    best = NULL;
    bc = 0;
    cur = __atomic_load_n(&tmpfs_nd(d)->dir.head, __ATOMIC_ACQUIRE);
    while (cur != NULL) {
        c = __atomic_load_n(&cur->cookie, __ATOMIC_ACQUIRE);
        if (c < pos && bc < c) {
            best = cur;
            bc = c;
        }
        cur = __atomic_load_n(&cur->next, __ATOMIC_ACQUIRE);
    }
    if (best != NULL) {
        tmpfs_ent_out(best, out);
    }
    adaptive_release(&tf->lock);
    return bc;
}

void tmpfs_dir_root(struct tmpfs *tf, struct vnode *x)
{
    uint64_t ds;
    uint64_t c;
    adaptive_acquire(&tf->lock);
    ds = __atomic_load_n(&tmpfs_nd(x)->state, __ATOMIC_ACQUIRE);
    if (ds == 0) {
        c = __atomic_load_n(&x->nlink, __ATOMIC_ACQUIRE);
        (void)__atomic_exchange_n(&x->nlink, c + 1, __ATOMIC_ACQ_REL);
        (void)__atomic_exchange_n(&tmpfs_nd(x)->state, TMPFS_LIVE, __ATOMIC_ACQ_REL);
        vnode_get(x);
        c = __atomic_load_n(&x->nlink, __ATOMIC_ACQUIRE);
        (void)__atomic_exchange_n(&x->nlink, c + 1, __ATOMIC_ACQ_REL);
        (void)__atomic_exchange_n(&tmpfs_nd(x)->parent, x, __ATOMIC_ACQ_REL);
    }
    adaptive_release(&tf->lock);
}

struct vnode * tmpfs_dir_parent(struct tmpfs *tf, struct vnode *x)
{
    struct vnode *p;
    adaptive_acquire(&tf->lock);
    p = __atomic_load_n(&tmpfs_nd(x)->parent, __ATOMIC_ACQUIRE);
    if (p != NULL) {
        vnode_get(p);
    }
    adaptive_release(&tf->lock);
    return p;
}

struct vnode * tmpfs_dir_orphan(struct tmpfs *tf, struct vnode *x)
{
    struct vnode *p;
    uint64_t ds;
    uint64_t k;
    adaptive_acquire(&tf->lock);
    p = NULL;
    ds = __atomic_load_n(&tmpfs_nd(x)->state, __ATOMIC_ACQUIRE);
    k = __atomic_load_n(&x->refs, __ATOMIC_ACQUIRE);
    if (ds == TMPFS_DEAD && k == 0) {
        p = __atomic_exchange_n(&tmpfs_nd(x)->parent, NULL, __ATOMIC_ACQ_REL);
        (void)__atomic_exchange_n(&tmpfs_nd(x)->state, 0, __ATOMIC_ACQ_REL);
    }
    adaptive_release(&tf->lock);
    return p;
}

uint64_t tmpfs_dir_rename(struct tmpfs *tf, struct vnode *sd, const char *sn, uint64_t sl, struct vnode *dd, const char *dn, uint64_t dl, uint64_t noreplace, uint64_t slash)
{
    uint64_t er;
    struct vnode *nd;
    struct vnode *moved;
    struct vnode *drop;
    struct tmpfs_ent *removed;
    struct tmpfs_ent *prev;
    uint64_t ok;
    struct tmpfs_ent *cur;
    struct vnode *x;
    uint64_t ds;
    uint64_t state;
    struct vnode *p;
    struct vnode *stop;
    struct vnode *q;
    uint64_t busy;
    uint64_t covered;
    struct tmpfs_ent *nx;
    struct vnode *d;
    uint64_t c;
    er = 0;
    nd = NULL;
    moved = NULL;
    drop = NULL;
    removed = NULL;
    adaptive_acquire(&tf->lock);
    prev = NULL;
    ok = 0;
    cur = __atomic_load_n(&tmpfs_nd(sd)->dir.head, __ATOMIC_ACQUIRE);
    while (cur != NULL && ok == 0) {
        ok = tmpfs_name_eq(cur, sn, sl);
        if (ok == 0) {
            prev = cur;
            cur = __atomic_load_n(&cur->next, __ATOMIC_ACQUIRE);
        }
    }
    if (cur == NULL) {
        er = ERR(ENOENT);
    } else {
        x = __atomic_load_n(&cur->node, __ATOMIC_ACQUIRE);
        ds = __atomic_load_n(&tmpfs_nd(x)->state, __ATOMIC_ACQUIRE);
        state = __atomic_load_n(&tmpfs_nd(dd)->state, __ATOMIC_ACQUIRE);
        if (state != TMPFS_LIVE) {
            er = ERR(ENOENT);
        } else {
            prev = NULL;
            ok = 0;
            cur = __atomic_load_n(&tmpfs_nd(dd)->dir.head, __ATOMIC_ACQUIRE);
            while (cur != NULL && ok == 0) {
                ok = tmpfs_name_eq(cur, dn, dl);
                if (ok == 0) {
                    prev = cur;
                    cur = __atomic_load_n(&cur->next, __ATOMIC_ACQUIRE);
                }
            }
            if (cur != NULL) {
                nd = __atomic_load_n(&cur->node, __ATOMIC_ACQUIRE);
            }
            if (cur != NULL && noreplace != 0) {
                er = ERR(EEXIST);
            } else {
                if (ds == 0 && slash != 0) {
                    er = ERR(ENOTDIR);
                } else {
                    if (x != nd) {
                        if (ds == TMPFS_LIVE) {
                            p = dd;
                            stop = x;
                            while (p != NULL && p != stop) {
                                q = __atomic_load_n(&tmpfs_nd(p)->parent, __ATOMIC_ACQUIRE);
                                if (q == p) {
                                    p = NULL;
                                } else {
                                    p = q;
                                }
                            }
                            if (p != NULL) {
                                er = ERR(EINVAL);
                            }
                        }
                        if (er == 0) {
                            busy = __atomic_load_n(&tmpfs_nd(x)->v.mounted, __ATOMIC_ACQUIRE);
                            state = 0;
                            covered = 0;
                            nx = NULL;
                            if (nd != NULL) {
                                state = __atomic_load_n(&tmpfs_nd(nd)->state, __ATOMIC_ACQUIRE);
                                covered = __atomic_load_n(&tmpfs_nd(nd)->v.mounted, __ATOMIC_ACQUIRE);
                                nx = __atomic_load_n(&tmpfs_nd(nd)->dir.head, __ATOMIC_ACQUIRE);
                            }
                            if (state == TMPFS_LIVE) {
                                p = sd;
                                stop = nd;
                                while (p != NULL && p != stop) {
                                    q = __atomic_load_n(&tmpfs_nd(p)->parent, __ATOMIC_ACQUIRE);
                                    if (q == p) {
                                        p = NULL;
                                    } else {
                                        p = q;
                                    }
                                }
                                if (p != NULL) {
                                    er = ERR(ENOTEMPTY);
                                }
                            }
                            if (er == 0) {
                                if (nd != NULL && ds < state) {
                                    er = ERR(EISDIR);
                                } else {
                                    if (nd != NULL && state < ds) {
                                        er = ERR(ENOTDIR);
                                    } else {
                                        if (busy != 0 || covered != 0) {
                                            er = ERR(EBUSY);
                                        } else {
                                            if (nx != NULL) {
                                                er = ERR(ENOTEMPTY);
                                            } else {
                                                removed = cur;
                                                if (cur != NULL) {
                                                    d = dd;
                                                    nx = __atomic_load_n(&cur->next, __ATOMIC_ACQUIRE);
                                                    if (prev == NULL) {
                                                        (void)__atomic_exchange_n(&tmpfs_nd(d)->dir.head, nx, __ATOMIC_ACQ_REL);
                                                    } else {
                                                        (void)__atomic_exchange_n(&prev->next, nx, __ATOMIC_ACQ_REL);
                                                    }
                                                }
                                                d = sd;
                                                prev = NULL;
                                                ok = 0;
                                                cur = __atomic_load_n(&tmpfs_nd(sd)->dir.head, __ATOMIC_ACQUIRE);
                                                while (cur != NULL && ok == 0) {
                                                    ok = tmpfs_name_eq(cur, sn, sl);
                                                    if (ok == 0) {
                                                        prev = cur;
                                                        cur = __atomic_load_n(&cur->next, __ATOMIC_ACQUIRE);
                                                    }
                                                }
                                                nx = __atomic_load_n(&cur->next, __ATOMIC_ACQUIRE);
                                                if (prev == NULL) {
                                                    (void)__atomic_exchange_n(&tmpfs_nd(d)->dir.head, nx, __ATOMIC_ACQ_REL);
                                                } else {
                                                    (void)__atomic_exchange_n(&prev->next, nx, __ATOMIC_ACQ_REL);
                                                }
                                                tmpfs_ent_name(cur, dn, dl);
                                                c = __atomic_load_n(&tmpfs_nd(dd)->dir.nextc, __ATOMIC_ACQUIRE);
                                                (void)__atomic_exchange_n(&tmpfs_nd(dd)->dir.nextc, c + 1, __ATOMIC_ACQ_REL);
                                                (void)__atomic_exchange_n(&cur->cookie, c, __ATOMIC_ACQ_REL);
                                                nx = __atomic_load_n(&tmpfs_nd(dd)->dir.head, __ATOMIC_ACQUIRE);
                                                (void)__atomic_exchange_n(&cur->next, nx, __ATOMIC_ACQ_REL);
                                                (void)__atomic_exchange_n(&tmpfs_nd(dd)->dir.head, cur, __ATOMIC_ACQ_REL);
                                                if (removed != NULL) {
                                                    (void)__atomic_exchange_n(&removed->node, NULL, __ATOMIC_ACQ_REL);
                                                    c = __atomic_load_n(&nd->nlink, __ATOMIC_ACQUIRE);
                                                    (void)__atomic_exchange_n(&nd->nlink, c - 1, __ATOMIC_ACQ_REL);
                                                    if (ds == TMPFS_LIVE) {
                                                        (void)__atomic_exchange_n(&tmpfs_nd(nd)->state, TMPFS_DEAD, __ATOMIC_ACQ_REL);
                                                        c = __atomic_load_n(&nd->nlink, __ATOMIC_ACQUIRE);
                                                        (void)__atomic_exchange_n(&nd->nlink, c - 1, __ATOMIC_ACQ_REL);
                                                        c = __atomic_load_n(&dd->nlink, __ATOMIC_ACQUIRE);
                                                        (void)__atomic_exchange_n(&dd->nlink, c - 1, __ATOMIC_ACQ_REL);
                                                    }
                                                }
                                                if (ds == TMPFS_LIVE && sd != dd) {
                                                    vnode_get(dd);
                                                    c = __atomic_load_n(&dd->nlink, __ATOMIC_ACQUIRE);
                                                    (void)__atomic_exchange_n(&dd->nlink, c + 1, __ATOMIC_ACQ_REL);
                                                    (void)__atomic_exchange_n(&tmpfs_nd(x)->parent, dd, __ATOMIC_ACQ_REL);
                                                    c = __atomic_load_n(&sd->nlink, __ATOMIC_ACQUIRE);
                                                    (void)__atomic_exchange_n(&sd->nlink, c - 1, __ATOMIC_ACQ_REL);
                                                    drop = sd;
                                                }
                                                vnode_get(x);
                                                moved = x;
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    adaptive_release(&tf->lock);
    if (drop != NULL) {
        vnode_put(drop);
    }
    if (moved != NULL) {
        tmpfs_renamed(sd, dd, moved, removed, nd);
    }
    return er;
}
