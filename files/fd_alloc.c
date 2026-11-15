/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The descriptor table's storage: made zeroed with its lock free and
 * one share, and freed. Trusted; the operations on a table are fd.c,
 * generated from files/fd.lean, whose model takes this allocator as
 * handing out a table no one names, every slot, flag and reserved mark
 * zero and the lock free, and fdtable_free as returning one whose
 * slots are empty and whose last share is gone (fdtable_put's
 * teardown).
 *
 * A table is one object of FDT_PAGES pages, larger than the slab's
 * largest (KMALLOC_MAX) and than a frame, so its storage is a run of
 * the kernel virtual area (vm/kva_region.h) mapped from frames of its
 * own (vm/kva.h; owner FRAME_OWNER_FDT), as a kernel stack's is
 * (vm/kstack.c) with no guard page and no cache: fd.c's indices are
 * proved below FD_MAX. Both functions take the area's and the frame
 * allocator's adaptive locks and the region allocator's core lock,
 * one after another, and are called by a thread holding no lock
 * (clone, exit, init, the boot thread; fd.c's fdtable_copy before it
 * takes the source's lock, its fdtable_put after the teardown).
 * fdtable_free's first act is kva_unmap_run, which takes kva_lock
 * before any page leaves the table: a locked instruction, so the
 * closer's stores to the slots are in memory before the frames can be
 * handed to anyone (files/fd_tso.lean relies on that drain). */
#include <stddef.h>
#include <stdint.h>
#include "files/fd.h"
#include "vm/kva.h"
#include "vm/kva_region.h"
#include "arch/x86_64/hal/page.h"
#include "memory_management/page_alloc/frame.h"
#include "lib/string.h"

#define FDT_PAGES ((sizeof(struct fdtable) + PAGE_SIZE - 1) / PAGE_SIZE)

_Static_assert(FDT_PAGES <= KVA_RUN_MAX, "a table is unmapped as one batch");

/* Unmap the pages [base, base + n pages) as one batch and return their
 * frames, zeroed (vm/INVARIANTS.md, "Unmap"). */
static void unmap_pages(uintptr_t base, uint64_t n)
{
    if (n == 0)
        return;
    struct frame *f = kva_unmap_run(base, n);           /* each in no TLB and no table on return */
    while (f != FRAME_NONE) {
        struct frame *next = f->vnext;
        memset(frame_virt(f), 0, PAGE_SIZE);
        frame_free(f);
        f = next;
    }
}

struct fdtable *fdtable_new(void)
{
    uintptr_t run = kva_alloc(FDT_PAGES);
    if (run == 0)
        return NULL;
    for (uint64_t i = 0; i < FDT_PAGES; i++) {
        struct frame *f = frame_alloc(FRAME_OWNER_FDT);
        if (f == FRAME_NONE) {
            unmap_pages(run, i);
            kva_free(run, FDT_PAGES);
            return NULL;
        }
        kva_map(run + i * PAGE_SIZE, f);
    }
    struct fdtable *t = (struct fdtable *)run;
    memset(t, 0, FDT_PAGES * PAGE_SIZE);
    t->lock = (struct adaptive)ADAPTIVE_INIT(ADAPTIVE_FD);
    t->refs = 1;
    return t;
}

void fdtable_free(struct fdtable *t)
{
    unmap_pages((uintptr_t)t, FDT_PAGES);
    kva_free((uintptr_t)t, FDT_PAGES);
}
