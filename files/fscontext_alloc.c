/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The filesystem context's storage: made zeroed with its lock free
 * and one share, and freed. Trusted; the operations on a context are
 * fscontext.c, generated from files/fscontext.lean, whose model takes
 * this allocator as handing out a context no one names, its root and
 * current directory NULL and the lock free, and fscontext_free as
 * returning one whose two vnode words are NULL and whose last share
 * is gone (fscontext_put's teardown), kfree taking the slab's lock
 * before the memory can be handed out again. */
#include <stddef.h>
#include "files/fd.h"
#include "memory_management/slab_alloc/slab.h"
#include "lib/string.h"

struct fscontext *fscontext_alloc(void)
{
    struct fscontext *c = kmalloc(sizeof *c);
    if (c == NULL)
        return NULL;
    memset(c, 0, sizeof *c);
    c->lock = (struct adaptive)ADAPTIVE_INIT(ADAPTIVE_FS);
    c->refs = 1;
    return c;
}

void fscontext_free(struct fscontext *c)
{
    kfree(c);
}
