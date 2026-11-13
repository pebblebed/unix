/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/vncall.lean by `lake build vncall_gen`. Do not
 * edit. The Lean file holds the vnode calls' shape (a check of the
 * arguments if any, get the vnode a path names, use it, put it), the
 * proof of each instance's result and its one put, and the printer
 * that produced this text. The primitives are files/vncall_prims.h
 * (files/calls.c) and files/vfs.h's vnode_put (the emitted
 * files/vnode.c); the dispatcher calls these three by name
 * (syscall/dispatch_prims.h).
 */
#include <stddef.h>
#include <stdint.h>
#include "files/vfs.h"
#include "files/vncall_prims.h"
#include "syscall/syscall.h"
#include "syscall/dispatch_prims.h"

uint64_t sys_stat(uint64_t dirfd, uint64_t atflags);
uint64_t sys_faccessat(uint64_t dirfd, uint64_t mode, uint64_t atflags);
uint64_t sys_readlinkat(uint64_t dirfd);

uint64_t sys_stat(uint64_t dirfd, uint64_t atflags)
{
    struct vnode *v;
    uint64_t r;
    v = vn_resolve(dirfd, atflags, &r);
    if (v != NULL) {
        r = vn_stat(v);
        vnode_put(v);
    }
    return r;
}

uint64_t sys_faccessat(uint64_t dirfd, uint64_t mode, uint64_t atflags)
{
    uint64_t ok;
    struct vnode *v;
    uint64_t r;
    ok = vn_access_mode_ok(mode);
    if (ok == 0) {
        r = ERR(EINVAL);
    } else {
        v = vn_resolve(dirfd, atflags, &r);
        if (v != NULL) {
            r = vn_access(v, mode);
            vnode_put(v);
        }
    }
    return r;
}

uint64_t sys_readlinkat(uint64_t dirfd)
{
    struct vnode *v;
    uint64_t r;
    v = vn_resolve(dirfd, 0, &r);
    if (v != NULL) {
        r = vn_readlink(v);
        vnode_put(v);
    }
    return r;
}
