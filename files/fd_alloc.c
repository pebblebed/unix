/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The descriptor table's storage: made zeroed with its lock free and
 * one share, and freed. Trusted; the operations on a table are fd.c,
 * generated from files/fd.lean, whose model takes this allocator as
 * handing out a table no one names, every slot, flag and reserved mark
 * zero and the lock free, and fdtable_free as returning one whose
 * slots are empty and whose last share is gone (fdtable_put's
 * teardown). */
#include <stddef.h>
#include "files/fd.h"
#include "memory_management/slab_alloc/slab.h"
#include "lib/string.h"

struct fdtable *fdtable_new(void)
{
    struct fdtable *t = kmalloc(sizeof *t);
    if (t == NULL)
        return NULL;
    memset(t, 0, sizeof *t);
    t->lock = (struct adaptive)ADAPTIVE_INIT(ADAPTIVE_FD);
    t->refs = 1;
    return t;
}

void fdtable_free(struct fdtable *t)
{
    kfree(t);
}
