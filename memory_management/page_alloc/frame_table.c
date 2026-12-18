/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Storage for the frame allocator: the lock, the list head, the counts
 * and the table pointer. Trusted; the protocol over them is frame.c. */
#include "memory_management/page_alloc/frame.h"
#include "memory_management/boot_alloc.h"
#include "concurrency/adaptive.h"
#include "concurrency/lockorder.h"
#include "files/reclaim.h"
#include "vm/space.h"

struct adaptive frame_lock = ADAPTIVE_INIT(ADAPTIVE_FRAME);
struct frame *frame_table;
uint64_t frame_count;
uint64_t frame_total;
struct frame *frame_head = FRAME_NONE;
uint64_t frame_nfree;

void frame_init(struct frame *table, uint64_t count)
{
    frame_table = table;
    frame_count = count;
    frame_total = boot_mem_total() >> FRAME_SHIFT;
    frame_head = FRAME_NONE;
    frame_nfree = 0;
}

#include "lib/panic.h"

uint64_t frame_count_inc(uint64_t *p)
{
    uint64_t old = __atomic_load_n(p, __ATOMIC_ACQUIRE);
    for (;;) {
        if (old == UINT64_MAX)
            panic("frame reference overflow");
        if (__atomic_compare_exchange_n(p, &old, old + 1, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE))
            return old;
    }
}

/* A single bounded batch leaves room for the faulting instruction's
 * own refault. Never call from frame_alloc or a locked allocation. */
bool frame_reclaim(void)
{
    lockorder_pager();
    /* A pager can return ENOMEM for reasons unrelated to pressure
     * (including an error supplied by a userspace filesystem). */
    if (__atomic_load_n(&frame_nfree, __ATOMIC_RELAXED) > USER_FRAME_RESERVE)
        return false;
    bool freed = false;
    for (uint64_t used = 0; reclaim_scan(used); used++) {
        enum reclaim_result r = used % 2 ? initramfs_reclaim_one() : fuse_reclaim_one();
        if (r == RECLAIM_EMPTY)
            r = used % 2 ? fuse_reclaim_one() : initramfs_reclaim_one();
        if (r == RECLAIM_EMPTY)
            break;
        freed |= r == RECLAIM_FREED;
    }
    return freed || __atomic_load_n(&frame_nfree, __ATOMIC_RELAXED) > USER_FRAME_RESERVE;
}
