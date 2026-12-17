/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/opencall.lean by `lake build opencall_gen`. Do
 * not edit. The Lean file holds sys_openat (resolve the path to a
 * vnode, or have its directory's filesystem make the file; refuse a
 * create on a filesystem that makes nothing, an exclusive create of
 * a name that was there, a directory that is not one and a truncate
 * of a read-only file or of a directory; open a file over the vnode,
 * put the vnode, install the file or put it), the proof of its
 * result, of the vnode's one put and of the file's one end, the slot
 * or the put, and the printer that produced this text. The
 * primitives are files/fdtab_prims.h's fd_table
 * and files/opencall_prims.h's (files/calls.c), files/vfs.h's (emitted,
 * files/vnode.c) and files/fd.h's fd_install (emitted, files/fd.c);
 * the dispatcher calls sys_openat by name (syscall/dispatch_prims.h).
 */
#include <stddef.h>
#include <stdint.h>
#include "files/vfs.h"
#include "files/fd.h"
#include "files/fdtab_prims.h"
#include "files/vncall_prims.h"
#include "files/opencall_prims.h"
#include "syscall/syscall.h"
#include "syscall/dispatch_prims.h"

uint64_t sys_openat(uint64_t dirfd, uint64_t flags, uint64_t mode);

uint64_t sys_openat(uint64_t dirfd, uint64_t flags, uint64_t mode)
{
    struct fdtable *t;
    struct vnode *v;
    uint64_t r;
    uint64_t ok;
    struct file *f;
    (void)mode;
    t = fd_table();
    if (t == NULL) {
        r = ERR(EPERM);
    } else {
        v = open_resolve(dirfd, flags, mode, &r);
        if (v != NULL) {
            ok = open_excl(flags, r);
            if (ok != 0) {
                vnode_put(v);
                r = ERR(EEXIST);
            } else {
                ok = open_not_dir(flags, v);
                if (ok != 0) {
                    vnode_put(v);
                    r = ERR(ENOTDIR);
                } else {
                    ok = open_truncates(flags, v);
                    if (ok != 0) {
                        vnode_put(v);
                        r = ERR(EROFS);
                    } else {
                        ok = open_truncates_dir(flags, v);
                        if (ok != 0) {
                            vnode_put(v);
                            r = ERR(EISDIR);
                        } else {
                            f = NULL;
                            r = file_open_vnode(v, flags & (O_ACCMODE | O_APPEND | O_NONBLOCK | O_NOATIME | O_PATH | O_NOCTTY | O_TRUNC), &f);
                            vnode_put(v);
                            if (r < ERR_FIRST) {
                                r = fd_install(t, f, (flags & O_CLOEXEC) != 0, 0);
                                if (ERR_FIRST - 1 < r) {
                                    file_put(f);
                                }
                            }
                        }
                    }
                }
            }
        } else {
            if (r == ERR(ENOENT)) {
                ok = open_creates(flags);
                if (ok != 0) {
                    r = ERR(EROFS);
                }
            }
        }
    }
    return r;
}
