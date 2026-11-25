/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The mm: proc/mm.h. Trusted C (arch/x86_64/INVARIANTS.md,
 * "proc/mm.c"). */
#include <stddef.h>
#include <stdint.h>
#include "proc/mm.h"
#include "vm/space.h"
#include "memory_management/slab_alloc/slab.h"
#include "lib/string.h"

/* The record and its table of reservations, empty, over no space
 * yet; NULL with nothing kept when memory is short. */
static struct mm *mm_alloc(void)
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
    m->refs = 1;
    m->lock = (struct adaptive)ADAPTIVE_INIT(ADAPTIVE_MM);
    return m;
}

static void mm_free(struct mm *m)
{
    kfree(m->reserve);
    kfree(m);
}

struct mm *mm_new(struct space *S)
{
    struct mm *m = mm_alloc();
    if (m != NULL)
        m->space = S;
    return m;
}

struct mm *mm_fork(struct mm *m)
{
    struct mm *n = mm_alloc();                       /* before the lock: nothing to undo under it */
    if (n == NULL)
        return NULL;
    adaptive_acquire(&m->lock);                      /* no mapper of the space while it is shared out */
    n->space = space_fork(m->space);                 /* copy-on-write (vm/space.h) */
    if (n->space != NULL) {                          /* the bookkeeping goes with the pages */
        n->brk_start = m->brk_start;
        n->brk = m->brk;
        n->mmap_next = m->mmap_next;
        n->mmap_pages = m->mmap_pages;
        n->nreserve = m->nreserve;
        memcpy(n->reserve, m->reserve, m->nreserve * sizeof m->reserve[0]);
    }
    adaptive_release(&m->lock);
    if (n->space == NULL) {
        mm_free(n);
        return NULL;
    }
    return n;
}

struct mm *mm_get(struct mm *m)
{
    __atomic_fetch_add(&m->refs, 1, __ATOMIC_ACQ_REL);
    return m;
}

void mm_put(struct mm *m)
{
    if (__atomic_sub_fetch(&m->refs, 1, __ATOMIC_ACQ_REL) != 0)
        return;
    space_put(m->space);                             /* evicts this CPU's lazy root; we stay in the kernel */
    mm_free(m);
}
