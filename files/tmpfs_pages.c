/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/tmpfs_pages.lean by `lake build
 * tmpfs_pages_gen`. Do not edit. The Lean files hold a tmpfs file's
 * index of frames, two levels of TMPFS_SLOTS slots: a page found; a
 * page made, with the root and the leaf on the way, the mount
 * charged for the page below its limit and the charge given back
 * where no frame is to be had; the whole index taken out of a node;
 * a detached index freed, each slot cleared before the frame it
 * named is freed; a page's tail zeroed; every page at or past one
 * cut out of the index, in a section as long as the index's shape;
 * the proofs (tmpfs_pages_inv, tmpfs_pages_step, tmpfs_pages_thm:
 * node_mutex, frame_once, slot_frame_once, index_kinds, charge_is,
 * charge_le, find_in_index, detach_empty, free_clean, zero_past,
 * cut_clean, and tmpfs_pages_tso, the same under x86-TSO: the
 * program has no plain store) and the printer that produced this
 * text. The caller holds the node's data lock around all but the
 * free (files/tmpfs.c, trusted); the frames are tmpfs_frame_new's
 * and tmpfs_frame_free's, the zeroing tmpfs_frame_zero's
 * (files/tmpfs_prims.h).
 */
#include <stddef.h>
#include <stdint.h>
#include "files/vfs.h"
#include "files/tmpfs.h"
#include "files/tmpfs_prims.h"

struct frame * tmpfs_page_find(struct tmpfs_node *n, uint64_t hi, uint64_t lo);
uint64_t tmpfs_page_make(struct tmpfs *tf, struct tmpfs_node *n, uint64_t hi, uint64_t lo);
struct frame * tmpfs_index_detach(struct tmpfs_node *n);
void tmpfs_tree_free(struct tmpfs *tf, struct frame *rt);
void tmpfs_page_zero(struct tmpfs_node *n, uint64_t hi, uint64_t lo, uint64_t z);
struct frame * tmpfs_index_cut(struct tmpfs *tf, struct tmpfs_node *n, uint64_t hi, uint64_t lo);

struct frame * tmpfs_page_find(struct tmpfs_node *n, uint64_t hi, uint64_t lo)
{
    struct frame *f;
    struct frame *rt;
    struct frame *lf;
    f = NULL;
    if (hi < TMPFS_SLOTS && lo < TMPFS_SLOTS) {
        rt = __atomic_load_n(&n->root, __ATOMIC_ACQUIRE);
        if (rt != NULL) {
            lf = __atomic_load_n(&tmpfs_slots(rt)[hi], __ATOMIC_ACQUIRE);
            if (lf != NULL) {
                f = __atomic_load_n(&tmpfs_slots(lf)[lo], __ATOMIC_ACQUIRE);
            }
        }
    }
    return f;
}

uint64_t tmpfs_page_make(struct tmpfs *tf, struct tmpfs_node *n, uint64_t hi, uint64_t lo)
{
    uint64_t r;
    struct frame *rt;
    struct frame *lf;
    struct frame *f;
    uint64_t u;
    uint64_t lim;
    uint64_t ok;
    uint64_t c;
    if (hi < TMPFS_SLOTS && lo < TMPFS_SLOTS) {
        r = 0;
        rt = __atomic_load_n(&n->root, __ATOMIC_ACQUIRE);
        if (rt == NULL) {
            rt = tmpfs_frame_new(FRAME_OWNER_TMPFS_INDEX);
            if (rt == NULL) {
                r = ERR(ENOMEM);
            } else {
                (void)__atomic_exchange_n(&n->root, rt, __ATOMIC_ACQ_REL);
            }
        }
        if (r == 0) {
            lf = __atomic_load_n(&tmpfs_slots(rt)[hi], __ATOMIC_ACQUIRE);
            if (lf == NULL) {
                lf = tmpfs_frame_new(FRAME_OWNER_TMPFS_INDEX);
                if (lf == NULL) {
                    r = ERR(ENOMEM);
                } else {
                    (void)__atomic_exchange_n(&tmpfs_slots(rt)[hi], lf, __ATOMIC_ACQ_REL);
                }
            }
            if (r == 0) {
                f = __atomic_load_n(&tmpfs_slots(lf)[lo], __ATOMIC_ACQUIRE);
                if (f == NULL) {
                    u = __atomic_load_n(&tf->used, __ATOMIC_ACQUIRE);
                    lim = __atomic_load_n(&tf->limit, __ATOMIC_ACQUIRE);
                    ok = 0;
                    while (ok == 0 && r == 0) {
                        if (u < lim) {
                            c = u;
                            (void)__atomic_compare_exchange_n(&tf->used, &c, u + 1, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
                            if (c == u) {
                                ok = 1;
                            } else {
                                u = c;
                            }
                        } else {
                            r = ERR(ENOSPC);
                        }
                    }
                    if (r == 0) {
                        f = tmpfs_frame_new(FRAME_OWNER_TMPFS);
                        if (f == NULL) {
                            u = __atomic_load_n(&tf->used, __ATOMIC_ACQUIRE);
                            c = u;
                            (void)__atomic_compare_exchange_n(&tf->used, &c, u - 1, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
                            while (c != u) {
                                u = c;
                                c = u;
                                (void)__atomic_compare_exchange_n(&tf->used, &c, u - 1, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
                            }
                            r = ERR(ENOMEM);
                        } else {
                            (void)__atomic_exchange_n(&tmpfs_slots(lf)[lo], f, __ATOMIC_ACQ_REL);
                        }
                    }
                }
            }
        }
    } else {
        r = ERR(EFBIG);
    }
    return r;
}

struct frame * tmpfs_index_detach(struct tmpfs_node *n)
{
    struct frame *rt;
    rt = __atomic_exchange_n(&n->root, NULL, __ATOMIC_ACQ_REL);
    return rt;
}

void tmpfs_tree_free(struct tmpfs *tf, struct frame *rt)
{
    uint64_t hi;
    struct frame *lf;
    uint64_t lo;
    struct frame *f;
    uint64_t u;
    uint64_t c;
    if (rt != NULL) {
        hi = 0;
        while (hi < TMPFS_SLOTS) {
            lf = __atomic_exchange_n(&tmpfs_slots(rt)[hi], NULL, __ATOMIC_ACQ_REL);
            if (lf != NULL) {
                lo = 0;
                while (lo < TMPFS_SLOTS) {
                    f = __atomic_exchange_n(&tmpfs_slots(lf)[lo], NULL, __ATOMIC_ACQ_REL);
                    if (f != NULL) {
                        tmpfs_frame_free(f);
                        u = __atomic_load_n(&tf->used, __ATOMIC_ACQUIRE);
                        c = u;
                        (void)__atomic_compare_exchange_n(&tf->used, &c, u - 1, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
                        while (c != u) {
                            u = c;
                            c = u;
                            (void)__atomic_compare_exchange_n(&tf->used, &c, u - 1, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
                        }
                    }
                    lo = lo + 1;
                }
                tmpfs_frame_free(lf);
            }
            hi = hi + 1;
        }
        tmpfs_frame_free(rt);
    }
}

void tmpfs_page_zero(struct tmpfs_node *n, uint64_t hi, uint64_t lo, uint64_t z)
{
    struct frame *rt;
    struct frame *lf;
    struct frame *f;
    if (hi < TMPFS_SLOTS && lo < TMPFS_SLOTS) {
        rt = __atomic_load_n(&n->root, __ATOMIC_ACQUIRE);
        if (rt != NULL) {
            lf = __atomic_load_n(&tmpfs_slots(rt)[hi], __ATOMIC_ACQUIRE);
            if (lf != NULL) {
                f = __atomic_load_n(&tmpfs_slots(lf)[lo], __ATOMIC_ACQUIRE);
                if (f != NULL) {
                    tmpfs_frame_zero(f, z);
                }
            }
        }
    }
}

struct frame * tmpfs_index_cut(struct tmpfs *tf, struct tmpfs_node *n, uint64_t hi, uint64_t lo)
{
    struct frame *w;
    struct frame *rt;
    uint64_t h;
    struct frame *lf;
    uint64_t j;
    struct frame *f;
    uint64_t u;
    uint64_t c;
    w = NULL;
    if (hi < TMPFS_SLOTS && lo < TMPFS_SLOTS) {
        rt = __atomic_load_n(&n->root, __ATOMIC_ACQUIRE);
        if (rt != NULL) {
            h = hi;
            if (lo != 0) {
                lf = __atomic_load_n(&tmpfs_slots(rt)[hi], __ATOMIC_ACQUIRE);
                if (lf != NULL) {
                    j = lo;
                    while (j < TMPFS_SLOTS) {
                        f = __atomic_exchange_n(&tmpfs_slots(lf)[j], NULL, __ATOMIC_ACQ_REL);
                        if (f != NULL) {
                            tmpfs_frame_free(f);
                            u = __atomic_load_n(&tf->used, __ATOMIC_ACQUIRE);
                            c = u;
                            (void)__atomic_compare_exchange_n(&tf->used, &c, u - 1, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
                            while (c != u) {
                                u = c;
                                c = u;
                                (void)__atomic_compare_exchange_n(&tf->used, &c, u - 1, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
                            }
                        }
                        j = j + 1;
                    }
                }
                h = hi + 1;
            }
            while (h < TMPFS_SLOTS) {
                lf = __atomic_exchange_n(&tmpfs_slots(rt)[h], NULL, __ATOMIC_ACQ_REL);
                if (lf != NULL) {
                    if (w == NULL) {
                        j = 0;
                        while (j < TMPFS_SLOTS) {
                            f = __atomic_exchange_n(&tmpfs_slots(lf)[j], NULL, __ATOMIC_ACQ_REL);
                            if (f != NULL) {
                                tmpfs_frame_free(f);
                                u = __atomic_load_n(&tf->used, __ATOMIC_ACQUIRE);
                                c = u;
                                (void)__atomic_compare_exchange_n(&tf->used, &c, u - 1, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
                                while (c != u) {
                                    u = c;
                                    c = u;
                                    (void)__atomic_compare_exchange_n(&tf->used, &c, u - 1, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
                                }
                            }
                            j = j + 1;
                        }
                        w = lf;
                    } else {
                        (void)__atomic_exchange_n(&tmpfs_slots(w)[h], lf, __ATOMIC_ACQ_REL);
                    }
                }
                h = h + 1;
            }
        }
    }
    return w;
}
