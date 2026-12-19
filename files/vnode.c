/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/vnode.lean by `lake build vnode_gen`. Do not
 * edit. The Lean files hold the references to vnodes and to open
 * files: the get and the put of each, an open file's hold on its
 * vnode from the open to the last put, a mount's hold on its root
 * and on the vnode it covers, the reverse step's (vfs_step), and
 * the path walk's (vfs_walk_step, vfs_walk and its loop,
 * vfs_walk_run, which follows symbolic
 * links); the proofs (files/vnode_inv.lean: vnode_count,
 * freed_unnamed, named_live, mount_live, get_live, put_live,
 * lookup_holds, step_result, walk_result, frames_held,
 * frames_unwound, file_count, teardown_alone, fv_by_stake,
 * mroot_for_good, and the same under x86-TSO: every write here is a
 * read-modify-write); and the printer that produced this text. A
 * file and a mount are made and freed by files/vfs.c, a vnode by its
 * filesystem; the calls through the tables of operations, what a
 * path's text says, and the walk's frames (the stack of texts being
 * read, each with its link) are files/vnode_prims.h's.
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
uint64_t vfs_walk_step(struct vnode *dir, const char *name, uint64_t len, struct vnode *root, struct vnode **out);
uint64_t vfs_step(struct vnode *dir, const char *name, uint64_t len, struct vnode *root, struct vnode **out);
uint64_t vfs_walk_run(struct vnode *start, struct vnode *root, const char *path, bool want_last, bool follow, struct walk_frames *wf, struct vnode **out, const char **name, uint64_t *namelen);
uint64_t vfs_walk(struct vnode *start, struct vnode *root, const char *path, bool want_last, bool follow, struct vnode **out, const char **name, uint64_t *namelen, bool umount);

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

uint64_t vfs_walk_step(struct vnode *dir, const char *name, uint64_t len, struct vnode *root, struct vnode **out)
{
    uint64_t sk;
    struct mount *m;
    struct vnode *c;
    struct vnode *w;
    uint64_t r;
    sk = step_kind(dir, name, len, root);
    if (sk == STEP_NOTDIR) {
        vnode_put(dir);
        r = ERR(ENOTDIR);
        return r;
    }
    if (sk == STEP_SELF) {
        walk_step_out(out, dir);
        r = 0;
        return r;
    }
    if (sk == STEP_UP) {
        m = mount_rooted_at(dir);
        while (m != NULL) {
            c = mount_up(m, dir);
            if (c != NULL) {
                vnode_put(dir);
                dir = c;
                m = mount_rooted_at(dir);
            } else {
                m = NULL;
            }
        }
    }
    r = vnode_lookup(dir, name, len, &w);
    vnode_put(dir);
    if (r != 0) {
        return r;
    }
    m = mount_covering(w);
    if (m != NULL) {
        c = mount_down(m, w);
        if (c != NULL) {
            vnode_put(w);
            w = c;
        }
    }
    walk_step_out(out, w);
    return r;
}

uint64_t vfs_step(struct vnode *dir, const char *name, uint64_t len, struct vnode *root, struct vnode **out)
{
    uint64_t sk;
    struct mount *m;
    struct vnode *c;
    struct vnode *w;
    uint64_t r;
    sk = step_kind(dir, name, len, root);
    if (sk == STEP_NOTDIR) {
        vnode_put(dir);
        r = ERR(ENOTDIR);
        return r;
    }
    if (sk == STEP_SELF) {
        *out = dir;
        r = 0;
        return r;
    }
    if (sk == STEP_UP) {
        m = mount_rooted_at(dir);
        while (m != NULL) {
            c = mount_up(m, dir);
            if (c != NULL) {
                vnode_put(dir);
                dir = c;
                m = mount_rooted_at(dir);
            } else {
                m = NULL;
            }
        }
    }
    r = vnode_lookup(dir, name, len, &w);
    vnode_put(dir);
    if (r != 0) {
        return r;
    }
    m = NULL;
    if (m != NULL) {
        c = mount_down(m, w);
        if (c != NULL) {
            vnode_put(w);
            w = c;
        }
    }
    *out = w;
    return r;
}

uint64_t vfs_walk_run(struct vnode *start, struct vnode *root, const char *path, bool want_last, bool follow, struct walk_frames *wf, struct vnode **out, const char **name, uint64_t *namelen)
{
    uint64_t wk;
    struct path_walk ws;
    struct vnode *dir;
    struct vnode *w;
    uint64_t r;
    uint64_t fol;
    struct vnode *lnk;
    uint64_t nd;
    struct vnode *cur;
    uint64_t nl;
    cur = start;
    nl = 0;
    wk = path_begin(&ws, path);
    if (wk != 0) {
        vnode_put(cur);
        vnode_get(root);
        cur = root;
    }
    while (1) {
        wk = path_component(&ws, cur, walk_last(wf, want_last), name, namelen);
        if (wk == PATH_END) {
            lnk = walk_pop(wf, &ws);
            if (lnk == NULL) {
                nd = walk_wants_dir(wf, cur);
                if (nd != 0) {
                    vnode_put(cur);
                    r = ERR(ENOTDIR);
                    return r;
                } else {
                    *out = cur;
                    r = 0;
                    return r;
                }
            } else {
                vnode_put(lnk);
            }
        } else {
            if (wk == PATH_TOOLONG) {
                vnode_put(cur);
                r = ERR(ENAMETOOLONG);
                return r;
            }
            if (wk == PATH_NOTDIR) {
                vnode_put(cur);
                r = ERR(ENOTDIR);
                return r;
            }
            dir = vnode_get(cur);
            r = vfs_search_step(dir, ws.comp, ws.len, root, &w);
            if (r != 0) {
                vnode_put(cur);
                return r;
            }
            fol = walk_link(wf, &ws, w, wk, follow);
            if (fol != 0) {
                nl = nl + 1;
                if (SYMLINK_MAX < nl) {
                    vnode_put(w);
                    vnode_put(cur);
                    r = ERR(ELOOP);
                    return r;
                }
                wk = walk_push(wf, &ws, w);
                if (wk != 0) {
                    vnode_put(cur);
                    vnode_get(root);
                    cur = root;
                }
            } else {
                vnode_put(cur);
                cur = w;
            }
        }
    }
    return r;
}

uint64_t vfs_walk(struct vnode *start, struct vnode *root, const char *path, bool want_last, bool follow, struct vnode **out, const char **name, uint64_t *namelen, bool umount)
{
    struct walk_frames wf;
    uint64_t r;
    struct vnode *lnk;
    walk_init(&wf, umount);
    r = vfs_walk_run(start, root, path, want_last, follow, &wf, out, name, namelen);
    while (1) {
        lnk = walk_drop(&wf);
        if (lnk == NULL) {
            return r;
        }
        vnode_put(lnk);
    }
    return r;
}
