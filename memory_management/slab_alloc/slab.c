/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from memory_management/slab_alloc/slab.lean by `lake build slab_gen`.
 * Do not edit. The Lean files hold the lists' protocol, the proofs
 * that no two outstanding objects overlap, that none overlaps a free
 * object's link, that a freed object returns to its class and that
 * the section is bounded (slab_thm.lean), and the printer that
 * produced this text. An object is its address, a uint64_t here;
 * kmalloc and kfree are slab.h's casts around these two. The lock is
 * the adaptive lock through its specification
 * (concurrency/adaptive_spec.lean); the frame allocator is called
 * under it (frame_alloc, to the proof a frame whose owner word turns
 * from 0 to the slab's in one step). The lock, the lists and the
 * counters are slab_table.c; the conversions between a frame and its
 * address and the bad path are slab_prims.h.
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
    uint64_t nt;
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
    o = slab_free_list[c];
    if (o == 0) {
        f = frame_alloc(FRAME_OWNER_SLAB);
        if (f == FRAME_NONE) {
            adaptive_release(l);
            return o;
        }
        f->aux = c;
        base = slab_frame_base(f);
        off = 0;
        while (off + sz < FRAME_SIZE + 1) {
            o = base + off;
            h = slab_free_list[c];
            ((struct slab_object *)o)->next = h;
            slab_free_list[c] = o;
            off = off + sz;
        }
        nt = slab_frames_taken[c];
        slab_frames_taken[c] = nt + 1;
        o = slab_free_list[c];
    }
    h = ((struct slab_object *)o)->next;
    slab_free_list[c] = h;
    adaptive_release(l);
    return o;
}

void slab_free(uint64_t p)
{
    struct frame *f;
    struct adaptive *l;
    uint64_t ow;
    uint64_t c;
    uint64_t h;
    if (p == 0) {
        return;
    }
    f = slab_frame_of(p);
    l = &slab_lock;
    adaptive_acquire(l);
    ow = __atomic_load_n(&f->owner, __ATOMIC_ACQUIRE);
    if (ow != FRAME_OWNER_SLAB) {
        slab_bad_free();
    }
    c = f->aux;
    h = slab_free_list[c];
    ((struct slab_object *)p)->next = h;
    slab_free_list[c] = p;
    adaptive_release(l);
}
