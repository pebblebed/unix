/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/resolve.lean by `lake build resolve_gen`. Do not
 * edit. The Lean file holds the path calls' get (start_dir: the
 * directory a dirfd names; resolve: the path buffer against it), the
 * proof of each one's result and of its references (the file got put
 * once; the start vnode handed out or put, one of the two), and the
 * printer that produced this text. The primitives are
 * files/resolve_prims.h (files/calls.c, files/vfs.c) and files/vfs.h's
 * file_put and vnode_put (the emitted files/vnode.c); calls.c calls
 * resolve (files/resolve_prims.h).
 */
#include <stddef.h>
#include <stdint.h>
#include "files/vfs.h"
#include "files/resolve_prims.h"
#include "syscall/syscall.h"

uint64_t start_dir(uint64_t dirfd, struct vnode **start);
uint64_t resolve(uint64_t dirfd, uint64_t atflags, struct vnode **out);

uint64_t start_dir(uint64_t dirfd, struct vnode **start)
{
    struct file *f;
    struct vnode *v;
    uint64_t d;
    uint64_t r;
    *start = NULL;
    if (dirfd == AT_FDCWD) {
        r = 0;
    } else {
        f = fd_file(dirfd);
        if (f == NULL) {
            r = ERR(EBADF);
        } else {
            r = 0;
            v = file_vnode_get(f);
            if (v == NULL) {
                r = ERR(ENOTDIR);
            } else {
                d = cwd_is_dir(v);
                if (d == 0) {
                    vnode_put(v);
                    r = ERR(ENOTDIR);
                } else {
                    *start = v;
                }
            }
            file_put(f);
        }
    }
    return r;
}

uint64_t resolve(uint64_t dirfd, uint64_t atflags, struct vnode **out)
{
    struct vnode *start;
    uint64_t e;
    uint64_t a;
    uint64_t b;
    struct file *f;
    struct vnode *v;
    uint64_t r;
    e = resolve_path_empty();
    if (e != 0) {
        a = resolve_at_empty(atflags);
        if (a == 0) {
            r = ERR(ENOENT);
        } else {
            if (dirfd == AT_FDCWD) {
                r = vfs_lookup(NULL, resolve_path(), resolve_follows(atflags), out);
            } else {
                f = fd_file(dirfd);
                if (f == NULL) {
                    r = ERR(EBADF);
                } else {
                    v = file_vnode_get(f);
                    if (v == NULL) {
                        r = ERR(ENOTDIR);
                    } else {
                        r = 0;
                        *out = v;
                    }
                    file_put(f);
                }
            }
        }
    } else {
        b = resolve_path_absolute();
        if (b != 0) {
            r = vfs_lookup(NULL, resolve_path(), resolve_follows(atflags), out);
        } else {
            r = start_dir(dirfd, &start);
            if (r == 0) {
                r = vfs_lookup(start, resolve_path(), resolve_follows(atflags), out);
                if (start != NULL) {
                    vnode_put(start);
                }
            }
        }
    }
    return r;
}
