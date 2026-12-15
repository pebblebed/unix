/* Copyright 2026 Pebblebed Management Company, LLC. */
/* One signed word per vnode. Every unit is backed by a live vnode
 * reference. The machine cannot house INT64_MAX files, threads or
 * mms. See wcount.lean for the transitions at the atomic updates. */
#pragma once
#include "files/vfs.h"
#include "lib/panic.h"

/* A writer takes +1, an image -1. A failed CAS supplies the next
 * value to test, including a possible change of sign. */
static inline bool vnode_access_try(struct vnode *v, bool writer)
{
    int64_t c = __atomic_load_n(&v->writecount, __ATOMIC_ACQUIRE);
    while (writer ? c >= 0 : c <= 0) {
        if (__atomic_compare_exchange_n(&v->writecount, &c, c + (writer ? 1 : -1),
                                        false, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE))
            return true;
    }
    return false;
}

static inline void vnode_access_put(struct vnode *v, bool writer)
{
    int64_t c = __atomic_fetch_add(&v->writecount, writer ? -1 : 1, __ATOMIC_ACQ_REL);
    if (writer ? c <= 0 : c >= 0)
        panic("vfs: unbalanced vnode access");
}

/* The caller already holds the parent's image across a fork. */
static inline void vnode_image_get(struct vnode *v)
{
    vnode_get(v);
    if (!vnode_access_try(v, false))
        panic("vfs: writer on a held image");
}

static inline void vnode_image_put(struct vnode *v)
{
    vnode_access_put(v, false);
    vnode_put(v);
}
