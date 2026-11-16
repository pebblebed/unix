/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/mtabd.lean by `lake build mtabd_gen`. Do not
 * edit. The Lean files hold the mount table's four operations after
 * boot: a walk's crossing of a mount down and up, each taking its
 * reference under the mount lock; a claimed record's publication and
 * a mount's unpublication; the proofs (mtabd_inv, mtabd_step,
 * mtabd_thm: mount_mutex, the table's structure at every instant,
 * vnode_count, root_live, covered_live, get_live, down_sees, up_sees,
 * no_leak, and mtabd_tso, the same under x86-TSO: the program has no
 * plain store) and the printer that produced this text. The lock is
 * the adaptive lock through its specification
 * (concurrency/adaptive_spec.lean); mount_busy, the lock and the
 * records' storage are files/vfs.c's (files/mtab_prims.h), trusted.
 */
#include <stddef.h>
#include <stdint.h>
#include "files/vfs.h"
#include "files/vnode_prims.h"
#include "files/mtab_prims.h"
#include "syscall/syscall.h"

struct vnode * mount_down(struct mount *m, struct vnode *w);
struct vnode * mount_up(struct mount *m, struct vnode *dir);
uint64_t mount_add(struct mount *m, struct vnode *at, struct vnode *root);
uint64_t mount_remove(struct mount *m, struct vnode *root);

struct vnode * mount_down(struct mount *m, struct vnode *w)
{
    struct vnode *x;
    struct vnode *c0;
    adaptive_acquire(&mount_lock);
    x = NULL;
    c0 = __atomic_load_n(&m->covered, __ATOMIC_ACQUIRE);
    if (c0 == w) {
        x = __atomic_load_n(&m->root, __ATOMIC_ACQUIRE);
        if (x != NULL) {
            vnode_get(x);
        }
    }
    adaptive_release(&mount_lock);
    return x;
}

struct vnode * mount_up(struct mount *m, struct vnode *dir)
{
    struct vnode *x;
    struct vnode *r0;
    adaptive_acquire(&mount_lock);
    x = NULL;
    r0 = __atomic_load_n(&m->root, __ATOMIC_ACQUIRE);
    if (r0 == dir) {
        x = __atomic_load_n(&m->covered, __ATOMIC_ACQUIRE);
        if (x != NULL) {
            vnode_get(x);
        }
    }
    adaptive_release(&mount_lock);
    return x;
}

uint64_t mount_add(struct mount *m, struct vnode *at, struct vnode *root)
{
    struct mount *mm;
    struct vnode *r0;
    uint64_t r;
    uint64_t f;
    adaptive_acquire(&mount_lock);
    mm = at->mnt;
    r0 = NULL;
    if (mm != NULL) {
        r0 = __atomic_load_n(&mm->root, __ATOMIC_ACQUIRE);
    }
    if (r0 == at) {
        r = ERR(EBUSY);
    } else {
        mm = root->mnt;
        if (mm != m || at == root) {
            r = ERR(EINVAL);
        } else {
            f = __atomic_load_n(&root->mounted, __ATOMIC_ACQUIRE);
            if (f != 0) {
                r = ERR(EBUSY);
            } else {
                f = __atomic_exchange_n(&at->mounted, 1, __ATOMIC_ACQ_REL);
                if (f != 0) {
                    r = ERR(EBUSY);
                } else {
                    vnode_get(at);
                    (void)__atomic_exchange_n(&m->root, root, __ATOMIC_ACQ_REL);
                    (void)__atomic_exchange_n(&m->covered, at, __ATOMIC_ACQ_REL);
                    r = 0;
                }
            }
        }
    }
    adaptive_release(&mount_lock);
    return r;
}

uint64_t mount_remove(struct mount *m, struct vnode *root)
{
    uint64_t b;
    struct vnode *c;
    struct vnode *r0;
    uint64_t r;
    adaptive_acquire(&mount_lock);
    c = __atomic_load_n(&m->covered, __ATOMIC_ACQUIRE);
    r0 = __atomic_load_n(&m->root, __ATOMIC_ACQUIRE);
    if (r0 != root) {
        r = ERR(EINVAL);
    } else {
        if (c == NULL) {
            r = ERR(EINVAL);
        } else {
            b = mount_busy(m);
            if (b != 0) {
                r = ERR(EBUSY);
            } else {
                (void)__atomic_exchange_n(&m->covered, NULL, __ATOMIC_ACQ_REL);
                (void)__atomic_exchange_n(&c->mounted, 0, __ATOMIC_ACQ_REL);
                (void)__atomic_exchange_n(&m->root, NULL, __ATOMIC_ACQ_REL);
                r = 0;
            }
        }
    }
    adaptive_release(&mount_lock);
    if (r == 0) {
        vnode_put(c);
        vnode_put(root);
    }
    return r;
}
