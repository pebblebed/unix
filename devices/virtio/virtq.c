/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from devices/virtio/virtq.lean by `lake build virtq_gen`.
 * Do not edit. The driver's side of a virtio split virtqueue; the
 * Lean files hold the functions below and their proofs: the driver's
 * own accounting and every index inside its array against any device
 * that cannot write the driver's words (virtq_inv.lean: `pinv_reachH`,
 * `index_safe`), and against a device within its contract
 * (virtq_thm.lean: `inv_greach`) a descriptor in one place, a buffer
 * not offered never written by the device, the rings' indexes
 * wrapping correctly, a reaped entry always one that was offered.
 * devices/virtio/virtq_gen.lean is the printer that produced this
 * text. The caller holds the queue's lock (devices/virtio/virtq.h).
 */
#include <stdint.h>
#include "devices/virtio/virtq.h"

_Static_assert(VIRTQ_N == 64, "the queue size the theorems were stated for");

uint64_t virtq_alloc(struct virtq *q);
void virtq_free(struct virtq *q, uint64_t d);
uint64_t virtq_offer(struct virtq *q, uint64_t d, uint64_t len, uint64_t fl);
uint64_t virtq_reap(struct virtq *q);

uint64_t virtq_alloc(struct virtq *q)
{
    uint64_t nf;
    uint64_t d;
    nf = q->nfree;
    if (nf == 0) {
        d = VIRTQ_NONE;
    } else {
        nf = nf - 1;
        d = q->free[nf];
        q->st[d] = VIRTQ_HELD;
        q->nfree = nf;
    }
    return d;
}

void virtq_free(struct virtq *q, uint64_t d)
{
    uint64_t s;
    uint64_t nf;
    if (d < VIRTQ_N) {
        s = q->st[d];
        if (s == VIRTQ_HELD) {
            nf = q->nfree;
            q->free[nf] = d;
            q->st[d] = VIRTQ_FREE;
            q->nfree = nf + 1;
        } else {
            virtq_misuse(q, d);
        }
    } else {
        virtq_misuse(q, d);
    }
}

uint64_t virtq_offer(struct virtq *q, uint64_t d, uint64_t len, uint64_t fl)
{
    uint64_t kick;
    uint64_t s;
    uint64_t ad;
    uint64_t a;
    uint64_t uf;
    kick = 0;
    if (d < VIRTQ_N) {
        s = q->st[d];
        if (s == VIRTQ_HELD) {
            q->st[d] = VIRTQ_OFFERED;
            ad = q->baddr[d];
            __atomic_store_n(&q->desc[d].addr, ad, __ATOMIC_RELEASE);
            __atomic_store_n(&q->desc[d].len, len, __ATOMIC_RELEASE);
            __atomic_store_n(&q->desc[d].flags, fl, __ATOMIC_RELEASE);
            a = q->a_sh;
            __atomic_store_n(&q->avail->ring[(a) % (VIRTQ_N)], d, __ATOMIC_RELEASE);
            a = (a + 1) % (VIRTQ_WRAP);
            q->a_sh = a;
            __atomic_store_n(&q->avail->idx, a, __ATOMIC_RELEASE);
            __atomic_thread_fence(__ATOMIC_SEQ_CST);
            uf = __atomic_load_n(&q->used->flags, __ATOMIC_ACQUIRE);
            kick = 1 - (uf) % (2);
        } else {
            virtq_misuse(q, d);
        }
    } else {
        virtq_misuse(q, d);
    }
    return kick;
}

uint64_t virtq_reap(struct virtq *q)
{
    uint64_t u;
    uint64_t l;
    uint64_t d;
    uint64_t ln;
    uint64_t s;
    u = __atomic_load_n(&q->used->idx, __ATOMIC_ACQUIRE);
    l = q->l_used;
    if (u == l) {
        d = VIRTQ_NONE;
    } else {
        d = __atomic_load_n(&q->used->ring[(l) % (VIRTQ_N)].id, __ATOMIC_ACQUIRE);
        ln = __atomic_load_n(&q->used->ring[(l) % (VIRTQ_N)].len, __ATOMIC_ACQUIRE);
        l = (l + 1) % (VIRTQ_WRAP);
        q->l_used = l;
        if (d < VIRTQ_N) {
            s = q->st[d];
            if (s == VIRTQ_OFFERED) {
                q->st[d] = VIRTQ_HELD;
                q->r_len = ln;
            } else {
                d = VIRTQ_BAD;
            }
        } else {
            d = VIRTQ_BAD;
        }
    }
    return d;
}
