/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from vm/kva_region.lean by `lake build kva_region_gen`.
 * Do not edit. The Lean files hold the region allocator's program
 * (kva_region.lean), the proofs that no two outstanding runs overlap,
 * that the free extents stay sorted with no two adjacent, that a
 * freed run ends inside one of them, that every lock section is
 * bounded (kva_region_list, _inv, _step; under x86-TSO, _tso) and
 * that a free never finds the record pool empty while at most
 * KVA_EXTENTS runs are out (kva_region_pool), and the printer that
 * produced this text. The lock calls are
 * concurrency/corelock.c inlined in the proofs; see `call` in
 * model/Lang.lean. The storage, kva_region_init and the bad paths
 * are trusted: kva_region_table.c, kva_region_prims.h.
 */
#include <stdint.h>
#include "vm/kva_region.h"
#include "vm/kva_region_prims.h"
#include "concurrency/corelock.h"

uintptr_t kva_alloc(uint64_t npages);
void kva_free(uintptr_t va, uint64_t npages);
void kva_region_donate(struct extent *e);

uintptr_t kva_alloc(uint64_t npages)
{
    uintptr_t va;
    struct extent *prev;
    struct extent *hit;
    struct extent *e;
    uint64_t en;
    struct extent *nx;
    struct extent *pf;
    uint64_t fp;
    if (npages == 0) {
        kva_alloc_bad();
    }
    corelock_acquire(&kva_region_lock);
    va = 0;
    prev = EXTENT_NONE;
    hit = EXTENT_NONE;
    e = kva_region_head;
    while (e != EXTENT_NONE) {
        en = e->npages;
        if (en < npages) {
            prev = e;
            e = e->next;
        } else {
            hit = e;
            e = EXTENT_NONE;
        }
    }
    if (hit != EXTENT_NONE) {
        va = hit->base;
        if (en == npages) {
            nx = hit->next;
            if (prev == EXTENT_NONE) {
                kva_region_head = nx;
            } else {
                prev->next = nx;
            }
            pf = kva_region_pool;
            hit->next = pf;
            kva_region_pool = hit;
        } else {
            hit->base = va + npages * PAGE_SIZE;
            hit->npages = en - npages;
        }
        fp = kva_region_free_pages;
        kva_region_free_pages = fp - npages;
    }
    corelock_release(&kva_region_lock);
    return va;
}

void kva_free(uintptr_t va, uint64_t npages)
{
    uint64_t len;
    uint64_t off;
    uint64_t room;
    uintptr_t end;
    struct extent *prev;
    struct extent *nx;
    struct extent *e;
    uintptr_t eb;
    uintptr_t pe;
    uintptr_t pb;
    uint64_t pn;
    uintptr_t nb;
    uint64_t nn;
    struct extent *nxn;
    struct extent *pf;
    uint64_t fp;
    if (npages == 0 || KVA_PAGES < npages || va < KVA_BASE || (va) % (PAGE_SIZE) != 0) {
        kva_free_bad_run(va, npages);
    }
    len = npages * PAGE_SIZE;
    off = va - KVA_BASE;
    room = KVA_SIZE - len;
    if (room < off) {
        kva_free_bad_run(va, npages);
    }
    end = va + len;
    corelock_acquire(&kva_region_lock);
    prev = EXTENT_NONE;
    nx = EXTENT_NONE;
    e = kva_region_head;
    while (e != EXTENT_NONE) {
        eb = e->base;
        if (eb < va) {
            prev = e;
            e = e->next;
        } else {
            nx = e;
            e = EXTENT_NONE;
        }
    }
    pe = 0;
    if (prev != EXTENT_NONE) {
        pb = prev->base;
        pn = prev->npages;
        pe = pb + pn * PAGE_SIZE;
        if (va < pe) {
            kva_free_bad_below(va, npages);
        }
    }
    nb = 0;
    if (nx != EXTENT_NONE) {
        nb = nx->base;
        if (nb < end) {
            kva_free_bad_above(va, npages);
        }
    }
    if (prev != EXTENT_NONE && pe == va) {
        if (nx != EXTENT_NONE && nb == end) {
            nn = nx->npages;
            nxn = nx->next;
            prev->npages = pn + npages + nn;
            prev->next = nxn;
            pf = kva_region_pool;
            nx->next = pf;
            kva_region_pool = nx;
        } else {
            prev->npages = pn + npages;
        }
    } else {
        if (nx != EXTENT_NONE && nb == end) {
            nn = nx->npages;
            nx->base = va;
            nx->npages = nn + npages;
        } else {
            e = kva_region_pool;
            if (e == EXTENT_NONE) {
                kva_region_bad_pool();
            } else {
                pf = e->next;
                kva_region_pool = pf;
                e->base = va;
                e->npages = npages;
                e->next = nx;
                if (prev == EXTENT_NONE) {
                    kva_region_head = e;
                } else {
                    prev->next = e;
                }
            }
        }
    }
    fp = kva_region_free_pages;
    kva_region_free_pages = fp + npages;
    corelock_release(&kva_region_lock);
}

void kva_region_donate(struct extent *e)
{
    struct extent *pf;
    corelock_acquire(&kva_region_lock);
    pf = kva_region_pool;
    e->next = pf;
    kva_region_pool = e;
    corelock_release(&kva_region_lock);
}
