/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The mm's storage and the copy of its bookkeeping: proc/mm_prims.h.
 * Trusted C (arch/x86_64/INVARIANTS.md, "proc/mm_alloc.c"); the
 * count's four functions are proc/mm.c, generated from proc/mm.lean,
 * whose model takes mm_alloc as handing out a record nobody names,
 * with no space, its lock free and one reference, and mm_free as
 * taking back a record nobody else can reach. */
#include <stddef.h>
#include <stdint.h>
#include "proc/mm_prims.h"
#include "memory_management/slab_alloc/slab.h"
#include "lib/string.h"

struct mm *mm_alloc(void)
{
    struct mm *m = kmalloc(sizeof *m);
    if (m == NULL)
        return NULL;
    memset(m, 0, sizeof *m);
    m->reserve = kmalloc(USER_RESERVE_MAX * sizeof *m->reserve);
    if (m->reserve == NULL) {
        kfree(m);
        return NULL;
    }
    m->lock = (struct adaptive)ADAPTIVE_INIT(ADAPTIVE_MM);
    /* The count last, and not a plain store: the model's is an
     * exchange, so nothing of the record waits in a store buffer
     * when the caller goes on (proc/mm_thm.lean, prog_storeFree). */
    __atomic_store_n(&m->refs, 1, __ATOMIC_SEQ_CST);
    return m;
}

void mm_free(struct mm *mm)
{
    kfree(mm->reserve);
    kfree(mm);
}

void mm_account_copy(struct mm *n, const struct mm *mm)
{
    n->brk_start = mm->brk_start;
    n->brk = mm->brk;
    n->mmap_next = mm->mmap_next;
    n->mmap_pages = mm->mmap_pages;
    n->nreserve = mm->nreserve;
    memcpy(n->reserve, mm->reserve, mm->nreserve * sizeof mm->reserve[0]);
}
