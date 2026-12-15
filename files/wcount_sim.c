/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Host check of the kernel helpers against wcount.lean. Explore
 * every legal next event, merging histories at equal holder counts. */
#include <assert.h>
#include <stdlib.h>
#include "files/wcount.h"

void panic(const char *fmt, ...)
{
    (void)fmt;
    abort();
}

struct vnode *vnode_get(struct vnode *v)
{
    v->refs++;
    return v;
}

void vnode_put(struct vnode *v)
{
    assert(v->refs > 0);
    v->refs--;
}

#define LIMIT 12
static bool seen[LIMIT + 1][LIMIT + 1][LIMIT + 1];

static void check(struct vnode v, int writers, int loading, int mms)
{
    assert(!writers || !(loading + mms));
    assert(v.writecount == writers - loading - mms);
    assert(v.refs == (uint64_t)(writers + loading + mms));
    if (writers + loading + mms > LIMIT || seen[writers][loading][mms])
        return;
    seen[writers][loading][mms] = true;

    struct vnode next = v;
    vnode_get(&next);
    bool ok = vnode_access_try(&next, true);
    assert(ok == (loading + mms == 0));
    if (!ok)
        vnode_put(&next);
    check(next, writers + ok, loading, mms);
    if (writers) {
        next = v;
        vnode_access_put(&next, true);
        vnode_put(&next);
        check(next, writers - 1, loading, mms);
    }

    next = v;
    vnode_get(&next);
    ok = vnode_access_try(&next, false);
    assert(ok == (writers == 0));
    if (!ok)
        vnode_put(&next);
    check(next, writers, loading + ok, mms);
    if (loading) {
        next = v;
        vnode_image_put(&next);
        check(next, writers, loading - 1, mms);
        check(v, writers, loading - 1, mms + 1);
    }
    if (mms) {
        next = v;
        vnode_image_get(&next);
        check(next, writers, loading, mms + 1);
        next = v;
        vnode_image_put(&next);
        check(next, writers, loading, mms - 1);
    }
}

int main(void)
{
    check((struct vnode){0}, 0, 0, 0);
    return 0;
}
