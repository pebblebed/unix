/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/vnode.lean by `lake build vnode_gen`. Do not
 * edit. The Lean files hold the references to vnodes and to open
 * files: the get and the put of each, an open file's hold on its
 * vnode from the open to the last put, and a mount's hold on its
 * root and on the vnode it covers; the proofs (files/vnode_inv.lean:
 * vnode_count, freed_unnamed, named_live, mount_live, get_live,
 * put_live, file_count, teardown_alone, fv_by_stake, mroot_for_good,
 * and the same under x86-TSO: every write here is a read-modify-write);
 * and the printer that produced this text. A file and a mount are
 * made and freed by files/vfs.c, a vnode by its filesystem; the
 * calls through the tables of operations are files/vnode_prims.h's.
 */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "files/vfs.h"
#include "files/vnode_prims.h"

struct vnode * vnode_get(struct vnode *v);
void vnode_put(struct vnode *v);
struct file * file_get(struct file *f);
void file_put(struct file *f);
uint64_t file_open_vnode(struct vnode *v, uint64_t flags, struct file **out);
struct vnode * file_vnode_get(struct file *f);
struct mount * mount_make(const struct fs_type *fs, const void *source, uint64_t source_len, struct vnode *at, uint64_t *err);
struct vnode * mount_root_get(struct mount *m);
struct vnode * mount_covered_get(struct mount *m);

struct vnode * vnode_get(struct vnode *v)
{
    (void)__atomic_fetch_add(&v->refs, 1, __ATOMIC_ACQ_REL);
    return v;
}

void vnode_put(struct vnode *v)
{
    uint64_t ov;
    uint64_t sn;
    ov = __atomic_load_n(&v->refs, __ATOMIC_ACQUIRE);
    sn = ov;
    (void)__atomic_compare_exchange_n(&v->refs, &sn, ov - 1, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
    while (sn != ov) {
        ov = sn;
        sn = ov;
        (void)__atomic_compare_exchange_n(&v->refs, &sn, ov - 1, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
    }
    if (ov == 1) {
        vnode_release(v);
    }
}

struct file * file_get(struct file *f)
{
    (void)__atomic_fetch_add(&f->refs, 1, __ATOMIC_ACQ_REL);
    return f;
}

void file_put(struct file *f)
{
    uint64_t ov;
    uint64_t sn;
    struct vnode *x;
    ov = __atomic_load_n(&f->refs, __ATOMIC_ACQUIRE);
    sn = ov;
    (void)__atomic_compare_exchange_n(&f->refs, &sn, ov - 1, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
    while (sn != ov) {
        ov = sn;
        sn = ov;
        (void)__atomic_compare_exchange_n(&f->refs, &sn, ov - 1, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
    }
    if (ov != 1) {
        return;
    }
    file_release(f);
    x = __atomic_exchange_n(&f->v, NULL, __ATOMIC_ACQ_REL);
    if (x != NULL) {
        vnode_put(x);
    }
    file_free(f);
}

uint64_t file_open_vnode(struct vnode *v, uint64_t flags, struct file **out)
{
    struct file *nf;
    uint64_t r;
    nf = file_for_vnode(v, flags, &r);
    if (nf == NULL) {
        return r;
    }
    vnode_get(v);
    (void)__atomic_exchange_n(&nf->v, v, __ATOMIC_ACQ_REL);
    r = file_ops_open(nf);
    if (r != 0) {
        file_put(nf);
        return r;
    }
    *out = nf;
    return r;
}

struct vnode * file_vnode_get(struct file *f)
{
    struct vnode *x;
    x = __atomic_load_n(&f->v, __ATOMIC_ACQUIRE);
    if (x != NULL) {
        vnode_get(x);
    }
    return x;
}

struct mount * mount_make(const struct fs_type *fs, const void *source, uint64_t source_len, struct vnode *at, uint64_t *err)
{
    struct mount *nm;
    struct vnode *root;
    uint64_t r;
    nm = mount_alloc(fs, err);
    if (nm == NULL) {
        return nm;
    }
    if (at != NULL) {
        vnode_get(at);
    }
    r = mount_fs(nm, source, source_len, &root);
    *err = r;
    if (r != 0) {
        if (at != NULL) {
            vnode_put(at);
        }
        mount_free(nm);
        nm = NULL;
        return nm;
    }
    (void)__atomic_exchange_n(&nm->covered, at, __ATOMIC_ACQ_REL);
    (void)__atomic_exchange_n(&nm->root, root, __ATOMIC_ACQ_REL);
    return nm;
}

struct vnode * mount_root_get(struct mount *m)
{
    struct vnode *x;
    x = __atomic_load_n(&m->root, __ATOMIC_ACQUIRE);
    if (x != NULL) {
        vnode_get(x);
    }
    return x;
}

struct vnode * mount_covered_get(struct mount *m)
{
    struct vnode *x;
    x = __atomic_load_n(&m->covered, __ATOMIC_ACQUIRE);
    if (x != NULL) {
        vnode_get(x);
    }
    return x;
}
