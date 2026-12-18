/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from memory_management/slab_alloc/slab.lean by `lake build slab_gen`.
 * Do not edit. The Lean files hold the lists' protocol, the proofs
 * that no two objects in hands overlap, that a pointer that is not
 * the caller's own object (a second free, an interior pointer, a
 * pointer into a frame that is not the slab's) reaches
 * slab_bad_free with no word written, that a frame goes back to the
 * frame allocator only with no object of it in a hand, and that the
 * section is bounded (slab_thm.lean; slab_tso.lean under x86-TSO),
 * and the printer that produced this text. An object is its address,
 * a uint64_t here; kmalloc and kfree are slab.h's casts around these
 * two. The lock is the adaptive lock through its specification
 * (concurrency/adaptive_spec.lean); the frame allocator is called
 * under it (frame_alloc, to the proof a frame whose owner word turns
 * from 0 to the slab's in one step; frame_free, the word back to 0).
 * The lock, the class lists and the per-frame table are
 * slab_table.c; the conversions between a frame and its address, a
 * frame's entry in the table and the bad path are slab_prims.h.
 */
#include <stdint.h>
#include "memory_management/slab_alloc/slab.h"
#include "memory_management/slab_alloc/slab_prims.h"
#include "memory_management/page_alloc/frame.h"
#include "concurrency/adaptive.h"

uint64_t slab_alloc(uint64_t size);
void slab_free(uint64_t p);

uint64_t slab_alloc(uint64_t size)
{
    struct frame *f;
    uint64_t base;
    uint64_t o;
    uint64_t c;
    uint64_t sz;
    struct adaptive *l;
    uint64_t off;
    uint64_t h;
    uint64_t n;
    struct frame *nx;
    o = 0;
    if (size == 0 || KMALLOC_MAX < size) {
        return o;
    }
    c = 0;
    sz = SLAB_MIN;
    while (sz < size) {
        c = c + 1;
        sz = sz + sz;
    }
    l = &slab_lock;
    adaptive_acquire(l);
    f = slab_partial[c];
    if (f == FRAME_NONE) {
        f = frame_alloc(FRAME_OWNER_SLAB);
        if (f == FRAME_NONE) {
            adaptive_release(l);
            return o;
        }
        f->aux = c;
        base = slab_frame_base(f);
        slab_meta_of(f)->head = 0;
        slab_poison_carve(base, sz);
        off = 0;
        while (off + sz < FRAME_SIZE + 1) {
            o = base + off;
            h = slab_meta_of(f)->head;
            ((struct slab_object *)o)->next = h;
            slab_meta_of(f)->head = o;
            off = off + sz;
        }
        slab_meta_of(f)->inuse = 0;
        slab_meta_of(f)->prev = FRAME_NONE;
        slab_meta_of(f)->next = FRAME_NONE;
        slab_partial[c] = f;
    }
    o = slab_meta_of(f)->head;
    h = ((struct slab_object *)o)->next;
    slab_meta_of(f)->head = h;
    n = slab_meta_of(f)->inuse;
    slab_meta_of(f)->inuse = n + 1;
    if (h == 0) {
        nx = slab_meta_of(f)->next;
        slab_partial[c] = nx;
        if (nx != FRAME_NONE) {
            slab_meta_of(nx)->prev = FRAME_NONE;
        }
        slab_meta_of(f)->next = FRAME_NONE;
    }
    adaptive_release(l);
    slab_poison_alloc(o, sz);
    return o;
}

void slab_free(uint64_t p)
{
    struct frame *f;
    uint64_t base;
    uint64_t off;
    struct adaptive *l;
    uint64_t ow;
    uint64_t c;
    uint64_t sz;
    uint64_t i;
    uint64_t r;
    uint64_t x;
    uint64_t h;
    uint64_t n;
    struct frame *nx;
    struct frame *pv;
    if (p != 0) {
        f = slab_frame_of(p);
        base = slab_frame_base(f);
        off = p - base;
        l = &slab_lock;
        adaptive_acquire(l);
        ow = __atomic_load_n(&f->owner, __ATOMIC_ACQUIRE);
        if (ow != FRAME_OWNER_SLAB) {
            slab_bad_free();
        } else {
            c = f->aux;
            sz = SLAB_MIN;
            i = 0;
            while (i < c) {
                sz = sz + sz;
                i = i + 1;
            }
            r = (off) % (sz);
            if (r != 0) {
                slab_bad_free();
            } else {
                x = slab_meta_of(f)->head;
                while (x != 0 && x != p) {
                    x = ((struct slab_object *)x)->next;
                }
                if (x != 0) {
                    slab_bad_free();
                } else {
                    slab_poison_free(p, sz);
                    h = slab_meta_of(f)->head;
                    ((struct slab_object *)p)->next = h;
                    slab_meta_of(f)->head = p;
                    n = slab_meta_of(f)->inuse;
                    n = n - 1;
                    slab_meta_of(f)->inuse = n;
                    if (h == 0) {
                        nx = slab_partial[c];
                        slab_meta_of(f)->next = nx;
                        slab_meta_of(f)->prev = FRAME_NONE;
                        if (nx != FRAME_NONE) {
                            slab_meta_of(nx)->prev = f;
                        }
                        slab_partial[c] = f;
                    } else {
                        if (n == 0) {
                            pv = slab_meta_of(f)->prev;
                            nx = slab_meta_of(f)->next;
                            if (pv != FRAME_NONE || nx != FRAME_NONE) {
                                if (pv != FRAME_NONE) {
                                    slab_meta_of(pv)->next = nx;
                                } else {
                                    slab_partial[c] = nx;
                                }
                                if (nx != FRAME_NONE) {
                                    slab_meta_of(nx)->prev = pv;
                                }
                                frame_free(f);
                            }
                        }
                    }
                }
            }
        }
        adaptive_release(l);
    }
}
