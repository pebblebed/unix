/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from memory_management/page_alloc/frame.lean by `lake build frame_gen`.
 * Do not edit. The Lean file holds the free list's protocol, the
 * proofs that a frame has one owner and is freed once, and the
 * printer that produced this text. The lock is the adaptive lock
 * through its specification (concurrency/adaptive_spec.lean). The
 * table, the lock and the counters are frame_table.c; the boot
 * allocator populates the list (memory_management/boot_alloc.c).
 */
#include <stdint.h>
#include "memory_management/page_alloc/frame.h"
#include "memory_management/page_alloc/frame_prims.h"
#include "concurrency/adaptive.h"

struct frame * frame_alloc(uint64_t owner);
void frame_free(struct frame *f);

struct frame * frame_alloc(uint64_t owner)
{
    struct adaptive *l;
    struct frame *f;
    struct frame *n;
    uint64_t c;
    l = &frame_lock;
    adaptive_acquire(l);
    f = __atomic_load_n(&frame_head, __ATOMIC_ACQUIRE);
    if (f == FRAME_NONE) {
        adaptive_release(l);
        return f;
    }
    n = __atomic_load_n(&f->fnext, __ATOMIC_ACQUIRE);
    __atomic_store_n(&frame_head, n, __ATOMIC_RELEASE);
    c = __atomic_load_n(&frame_nfree, __ATOMIC_ACQUIRE);
    __atomic_store_n(&frame_nfree, c - 1, __ATOMIC_RELEASE);
    __atomic_store_n(&f->owner, owner, __ATOMIC_RELEASE);
    adaptive_release(l);
    frame_poison_alloc(f);
    return f;
}

void frame_free(struct frame *f)
{
    struct adaptive *l;
    uint64_t o;
    struct frame *h;
    uint64_t c;
    l = &frame_lock;
    adaptive_acquire(l);
    o = __atomic_load_n(&f->owner, __ATOMIC_ACQUIRE);
    if (o == 0) {
        frame_bad_free();
    } else {
        frame_poison_free(f);
        __atomic_store_n(&f->owner, 0, __ATOMIC_RELEASE);
        h = __atomic_load_n(&frame_head, __ATOMIC_ACQUIRE);
        __atomic_store_n(&f->fnext, h, __ATOMIC_RELEASE);
        __atomic_store_n(&frame_head, f, __ATOMIC_RELEASE);
        c = __atomic_load_n(&frame_nfree, __ATOMIC_ACQUIRE);
        __atomic_store_n(&frame_nfree, c + 1, __ATOMIC_RELEASE);
    }
    adaptive_release(l);
}
