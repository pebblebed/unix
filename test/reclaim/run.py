# Copyright 2026 Pebblebed Management Company, LLC.
"""Run the real scanner and share operations across a held fault pin."""
import os
from pathlib import Path
import shlex
import subprocess
import tempfile

root = Path(__file__).resolve().parents[2]
source = (root / "files/initramfs.c").read_text()
scanner = source[source.index("struct clean_page {"):source.index("static uint64_t ifs_page_get")]
host = r"""
#include <assert.h>
#include <stddef.h>
#include "files/ifs_prims.h"
#include "files/reclaim.h"
#include "memory_management/page_alloc/frame.h"

static const struct vnode_ops initramfs_vops;
struct adaptive frame_lock;
static struct inode node;
static struct frame page;
static unsigned depth, frees, slots, wakes;
static struct adaptive *held[2];

void adaptive_acquire(struct adaptive *l)
{
    assert(depth == 0 || (depth == 1 && held[0] == node.cache.lock && l == &frame_lock));
    held[depth++] = l;
}
void adaptive_release(struct adaptive *l) { assert(depth && held[--depth] == l); }
struct vnode *vnode_get(struct vnode *v) { v->refs++; return v; }
void vnode_put(struct vnode *v) { v->refs--; }
uint64_t frame_count_inc(uint64_t *p) { return (*p)++; }
void frame_free(struct frame *f) { assert(f == &page && !depth); frees++; }
void kfree(void *p) { assert(p && !depth); slots++; }
void cache_changed(struct page_cache *c)
{
    assert(depth == 1 && held[0] == c->lock && !c->intent && !c->invalidating);
    c->seq++;
}
void cache_wake(struct page_cache *c) { assert(!depth && c->seq == ++wakes); }
void cache_sweep(struct page_cache *c, uint64_t off, bool shrink, struct frame *f)
{
    assert(!depth && !off && !shrink && f == &page);
    assert(c->intent && c->invalidating && node.v.refs == 2 && !frame_sole(f));
}
"""
test = r"""
int main(void)
{
    struct page_cache *c = &node.cache;
    c->lock = &node.page_lock;
    node.canonical = &node;
    node.v.ops = &initramfs_vops;
    node.v.mode = S_IFREG;
    node.v.refs = 1;
    page.owner = FRAME_OWNER_USER;
    struct clean_page p = { .frame = &page, .prev = node.pages, .node = &node };
    node.pages[0] = &p;
    enqueue(&p);
    c->builders = 1;
    assert(initramfs_reclaim_one() == RECLAIM_SKIP && !c->epoch);
    c->builders = 0;
    frame_share(&page);  /* page_get pin, no PTE yet */
    for (unsigned i = 0; reclaim_scan(i); i++) {
        assert(i < 8 && initramfs_reclaim_one() == RECLAIM_SKIP);
        assert(!depth && !frees && !slots && node.v.refs == 1);
        assert(!c->intent && !c->invalidating && c->epoch == i + 1);
        assert(node.pages[0] == &p && page.shared == page.dropped + 1);
    }
    frame_drop(&page);
    assert(frame_sole(&page));
    assert(initramfs_reclaim_one() == RECLAIM_FREED);
    assert(!node.pages[0] && frees == 1 && slots == 1 && node.v.refs == 1);
    assert(!c->intent && !c->invalidating && wakes == c->epoch && wakes == 9);
    assert(initramfs_reclaim_one() == RECLAIM_EMPTY && !depth);
}
"""
with tempfile.TemporaryDirectory() as tmp:
    exe = Path(tmp) / "reclaim"
    cc = shlex.split(os.environ.get("CC_FOR_BUILD", "cc"))
    subprocess.run([*cc, "-I.", "-std=c11", "-Wall", "-Werror", "-x", "c", "-",
                    "files/reclaim.c", "memory_management/page_alloc/share.c", "-o", exe],
                   input=host + scanner + test, text=True, cwd=root, check=True)
    subprocess.run([exe], check=True)
print("reclaim: fork reservation, pinned skip, reopen and last drop passed")
