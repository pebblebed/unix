/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/ifs.lean by `lake build ifs_gen`. Do not
 * edit. The Lean file holds the initramfs's lookup of a name in a
 * directory: its parent for "..", or the first child of that name;
 * the proof that it answers a function of the tree; and the printer
 * that produced this text. files/initramfs.c's ifs_lookup calls it
 * and takes the reference.
 */
#include <stddef.h>
#include <stdint.h>
#include "files/vfs.h"
#include "files/ifs_prims.h"

struct vnode * ifs_find(struct vnode *dir, const char *name, uint64_t len);

struct vnode * ifs_find(struct vnode *dir, const char *name, uint64_t len)
{
    uint64_t ok;
    uint64_t a;
    uint64_t b;
    struct vnode *w;
    uint64_t nl;
    uint64_t i;
    ok = 0;
    if (len == 2) {
        a = *(const uint8_t *)(name);
        b = *(const uint8_t *)(name + 1);
        if (a == '.' && b == '.') {
            ok = 1;
        }
    }
    if (ok != 0) {
        w = ((struct vnode *)((struct inode *)dir)->parent);
        if (w == NULL) {
            w = dir;
        }
    } else {
        w = ((struct vnode *)((struct inode *)dir)->children);
        while (w != NULL && ok == 0) {
            nl = ((struct inode *)w)->namelen;
            if (nl == len) {
                i = 0;
                ok = 1;
                while (i < len && ok != 0) {
                    a = (uint8_t)((struct inode *)w)->name[i];
                    b = *(const uint8_t *)(name + i);
                    if (a != b) {
                        ok = 0;
                    } else {
                        i = i + 1;
                    }
                }
            }
            if (ok == 0) {
                w = ((struct vnode *)((struct inode *)w)->next);
            }
        }
    }
    return w;
}
