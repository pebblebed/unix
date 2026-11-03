/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The kernel virtual area's region allocator; vm/kva_region.h.
 *
 * The free extents are a singly linked list in address order, no two
 * adjacent or overlapping: a free merges with its neighbours, so the
 * list is the coarsest partition of the free part of the area. An
 * allocation takes the first extent that fits, from its low end, and
 * drops the extent when it is used up. Records come from a static pool
 * through their own free list. The list, the pool and the count are
 * under kva_region_lock (class kvaregion, concurrency/LOCKORDER). */
#include <stdbool.h>
#include <stddef.h>
#include "vm/kva_region.h"
#include "arch/x86_64/boot/layout.h"
#include "arch/x86_64/hal/page.h"
#include "concurrency/corelock.h"
#include "lib/panic.h"

struct extent {
    struct extent *next;           /* the next free extent by address */
    uintptr_t base;
    uint64_t npages;
};

static struct corelock kva_region_lock = CORELOCK_INIT;
static struct extent pool[KVA_EXTENTS];
static struct extent *pool_free;   /* unused records, through next */
static struct extent *free_head;   /* the free extents, lowest first */
uint64_t kva_region_free_pages;

static struct extent *record_take(void)
{
    struct extent *e = pool_free;
    if (e == NULL)
        panic("kva_region: out of extent records (KVA_EXTENTS)");
    pool_free = e->next;
    return e;
}

static void record_put(struct extent *e)
{
    e->next = pool_free;
    pool_free = e;
}

void kva_region_init(void)
{
    for (uint64_t i = 0; i < KVA_EXTENTS; i++)
        record_put(&pool[i]);
    struct extent *all = record_take();
    all->base = KVA_BASE;
    all->npages = KVA_SIZE >> PAGE_SHIFT;
    all->next = NULL;
    free_head = all;
    kva_region_free_pages = all->npages;
}

uintptr_t kva_alloc(uint64_t npages)
{
    if (npages == 0)
        panic("kva_alloc: zero pages");
    uintptr_t va = 0;
    corelock_acquire(&kva_region_lock);
    struct extent **link = &free_head;
    for (struct extent *e = free_head; e != NULL; link = &e->next, e = e->next) {
        if (e->npages < npages)
            continue;
        va = e->base;
        e->base += npages << PAGE_SHIFT;
        e->npages -= npages;
        if (e->npages == 0) {
            *link = e->next;
            record_put(e);
        }
        kva_region_free_pages -= npages;
        break;
    }
    corelock_release(&kva_region_lock);
    return va;
}

void kva_free(uintptr_t va, uint64_t npages)
{
    uintptr_t end = va + (npages << PAGE_SHIFT);
    if (npages == 0 || (va & (PAGE_SIZE - 1)) != 0 || va < KVA_BASE || end > KVA_BASE + KVA_SIZE || end < va)
        panic("kva_free: %lx + %lu pages is not a run of the area", va, npages);
    corelock_acquire(&kva_region_lock);
    /* Find the neighbours: prev is the last free extent below va. */
    struct extent *prev = NULL, *next = free_head;
    while (next != NULL && next->base < va) {
        prev = next;
        next = next->next;
    }
    if ((prev != NULL && prev->base + (prev->npages << PAGE_SHIFT) > va) ||
        (next != NULL && next->base < end))
        panic("kva_free: %lx + %lu pages overlaps a free extent", va, npages);
    bool join_prev = prev != NULL && prev->base + (prev->npages << PAGE_SHIFT) == va;
    bool join_next = next != NULL && next->base == end;
    if (join_prev && join_next) {
        prev->npages += npages + next->npages;
        prev->next = next->next;
        record_put(next);
    } else if (join_prev) {
        prev->npages += npages;
    } else if (join_next) {
        next->base = va;
        next->npages += npages;
    } else {
        struct extent *e = record_take();
        e->base = va;
        e->npages = npages;
        e->next = next;
        if (prev != NULL)
            prev->next = e;
        else
            free_head = e;
    }
    kva_region_free_pages += npages;
    corelock_release(&kva_region_lock);
}
