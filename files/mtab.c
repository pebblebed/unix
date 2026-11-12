/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/mtab.lean by `lake build mtab_gen`. Do not
 * edit. The Lean file holds the two readers of the mount table the
 * path walk asks: which mount a vnode is the root of, and which
 * covers it; the proofs that each answers a function of the table;
 * the table's writer, mount_link, which files/vfs.c's vfs_mount calls,
 * and the proof that it links a record at the head of the list; and
 * the printer that produced this text.
 */
#include <stddef.h>
#include <stdint.h>
#include "files/vfs.h"
#include "files/vnode_prims.h"
#include "files/mtab_prims.h"

struct mount * mount_rooted_at(struct vnode *dir);
struct mount * mount_covering(struct vnode *v);
void mount_link(struct mount *m);

struct mount * mount_rooted_at(struct vnode *dir)
{
    struct mount *m;
    struct vnode *x;
    m = dir->mnt;
    if (m != NULL) {
        x = __atomic_load_n(&m->root, __ATOMIC_ACQUIRE);
        if (x != dir) {
            m = NULL;
        }
    }
    return m;
}

struct mount * mount_covering(struct vnode *v)
{
    struct vnode *c;
    struct mount *m;
    c = NULL;
    m = mounts;
    if (m != NULL) {
        c = __atomic_load_n(&m->covered, __ATOMIC_ACQUIRE);
    }
    while (m != NULL && c != v) {
        m = m->next;
        if (m != NULL) {
            c = __atomic_load_n(&m->covered, __ATOMIC_ACQUIRE);
        }
    }
    return m;
}

void mount_link(struct mount *m)
{
    struct mount *h;
    h = mounts;
    m->next = h;
    mounts = m;
}
