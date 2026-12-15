/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/fscontext.lean by `lake build fscontext_gen`.
 * Do not edit. The Lean files hold the filesystem contexts'
 * operations, the proofs (files/fscontext_inv.lean: vnode_count,
 * freed_unnamed, named_live, get_live, never_null, context_count,
 * teardown_alone; files/fscontext_tso.lean: the same under x86-TSO;
 * files/fscontext_umask.lean: the umask's exchange keeps the invariant)
 * and the printer that produced this text. The lock is the adaptive
 * lock through its specification (concurrency/adaptive_spec.lean); a
 * vnode's count moves by vfs.c's vnode_get and vnode_put; a context
 * is made and freed by files/fscontext_alloc.c.
 */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "files/fd.h"
#include "files/vfs.h"
#include "concurrency/adaptive.h"

struct fscontext * fscontext_new(struct vnode *root);
struct fscontext * fscontext_copy(struct fscontext *src);
struct fscontext * fscontext_get(struct fscontext *fc);
void fscontext_put(struct fscontext *fc);
struct vnode * fscontext_cwd(struct fscontext *fc);
struct vnode * fscontext_root(struct fscontext *fc);
void fscontext_set_root(struct fscontext *fc, struct vnode *nv);
void fscontext_set_cwd(struct fscontext *fc, struct vnode *nv);
uint64_t fscontext_umask(struct fscontext *fc, uint64_t mask);

struct fscontext * fscontext_new(struct vnode *root)
{
    struct fscontext *nt;
    nt = fscontext_alloc();
    if (nt == NULL) {
        return nt;
    }
    vnode_get(root);
    __atomic_store_n(&nt->root, root, __ATOMIC_RELEASE);
    vnode_get(root);
    __atomic_store_n(&nt->cwd, root, __ATOMIC_RELEASE);
    __atomic_store_n(&nt->umask, 022, __ATOMIC_RELEASE);
    return nt;
}

struct fscontext * fscontext_copy(struct fscontext *src)
{
    struct fscontext *nt;
    struct vnode *f;
    uint64_t e;
    nt = fscontext_alloc();
    if (nt == NULL) {
        return nt;
    }
    adaptive_acquire(&src->lock);
    f = __atomic_load_n(&src->root, __ATOMIC_ACQUIRE);
    vnode_get(f);
    __atomic_store_n(&nt->root, f, __ATOMIC_RELEASE);
    f = __atomic_load_n(&src->cwd, __ATOMIC_ACQUIRE);
    vnode_get(f);
    __atomic_store_n(&nt->cwd, f, __ATOMIC_RELEASE);
    e = __atomic_load_n(&src->umask, __ATOMIC_ACQUIRE);
    __atomic_store_n(&nt->umask, e, __ATOMIC_RELEASE);
    adaptive_release(&src->lock);
    return nt;
}

struct fscontext * fscontext_get(struct fscontext *fc)
{
    (void)__atomic_fetch_add(&fc->refs, 1, __ATOMIC_ACQ_REL);
    return fc;
}

void fscontext_put(struct fscontext *fc)
{
    uint64_t ov;
    uint64_t sn;
    struct vnode *f;
    ov = __atomic_load_n(&fc->refs, __ATOMIC_ACQUIRE);
    sn = ov;
    (void)__atomic_compare_exchange_n(&fc->refs, &sn, ov - 1, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
    while (sn != ov) {
        ov = sn;
        sn = ov;
        (void)__atomic_compare_exchange_n(&fc->refs, &sn, ov - 1, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
    }
    if (ov != 1) {
        return;
    }
    f = __atomic_load_n(&fc->root, __ATOMIC_ACQUIRE);
    __atomic_store_n(&fc->root, NULL, __ATOMIC_RELEASE);
    vnode_put(f);
    f = __atomic_load_n(&fc->cwd, __ATOMIC_ACQUIRE);
    __atomic_store_n(&fc->cwd, NULL, __ATOMIC_RELEASE);
    vnode_put(f);
    fscontext_free(fc);
}

struct vnode * fscontext_cwd(struct fscontext *fc)
{
    struct vnode *f;
    adaptive_acquire(&fc->lock);
    f = __atomic_load_n(&fc->cwd, __ATOMIC_ACQUIRE);
    vnode_get(f);
    adaptive_release(&fc->lock);
    return f;
}

struct vnode * fscontext_root(struct fscontext *fc)
{
    struct vnode *f;
    adaptive_acquire(&fc->lock);
    f = __atomic_load_n(&fc->root, __ATOMIC_ACQUIRE);
    vnode_get(f);
    adaptive_release(&fc->lock);
    return f;
}

void fscontext_set_root(struct fscontext *fc, struct vnode *nv)
{
    struct vnode *f;
    adaptive_acquire(&fc->lock);
    f = __atomic_load_n(&fc->root, __ATOMIC_ACQUIRE);
    __atomic_store_n(&fc->root, nv, __ATOMIC_RELEASE);
    adaptive_release(&fc->lock);
    vnode_put(f);
}

void fscontext_set_cwd(struct fscontext *fc, struct vnode *nv)
{
    struct vnode *f;
    adaptive_acquire(&fc->lock);
    f = __atomic_load_n(&fc->cwd, __ATOMIC_ACQUIRE);
    __atomic_store_n(&fc->cwd, nv, __ATOMIC_RELEASE);
    adaptive_release(&fc->lock);
    vnode_put(f);
}

uint64_t fscontext_umask(struct fscontext *fc, uint64_t mask)
{
    uint64_t e;
    e = __atomic_exchange_n(&fc->umask, mask, __ATOMIC_ACQ_REL);
    return e;
}
