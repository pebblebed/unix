/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/cwdcall.lean by `lake build cwdcall_gen`. Do not
 * edit. The Lean file holds the directory calls
 * (getcwd: get the cwd, take its path, put it; chdir: look the path
 * up, then hand the vnode to the context or put it), the proof of
 * each one's result, its words and its references, and the printer
 * that produced this text. The primitives are files/cwdcall_prims.h
 * (files/calls.c), files/vfs.h, files/fd.h and files/pack_prims.h;
 * the dispatcher calls these by name (syscall/dispatch_prims.h).
 */
#include <stddef.h>
#include <stdint.h>
#include "files/vfs.h"
#include "files/fd.h"
#include "files/pack_prims.h"
#include "files/cwdcall_prims.h"
#include "syscall/syscall.h"
#include "syscall/dispatch_prims.h"

uint64_t sys_getcwd(uint64_t n, uint64_t *len);
uint64_t sys_chdir(void);
uint64_t sys_fchdir(uint32_t fd);
uint64_t sys_chroot(void);

uint64_t sys_getcwd(uint64_t n, uint64_t *len)
{
    struct fscontext *fs;
    struct vnode *cwd;
    uint64_t r;
    *len = 0;
    fs = cwd_fs();
    if (fs == NULL) {
        r = ERR(EPERM);
    } else {
        n = clamp_len(n, SCRATCH_LEN);
        cwd = fscontext_cwd(fs);
        r = vfs_path_of(cwd, cwd_scratch(), n);
        vnode_put(cwd);
        if (r < ERR_FIRST) {
            *len = r;
            r = 0;
        }
    }
    return r;
}

uint64_t sys_chdir(void)
{
    struct fscontext *fs;
    struct vnode *v;
    uint64_t ok;
    uint64_t r;
    fs = cwd_fs();
    if (fs == NULL) {
        r = ERR(EPERM);
    } else {
        r = vfs_lookup(NULL, cwd_path(), true, &v);
        if (r < ERR_FIRST) {
            ok = cwd_is_dir(v);
            if (ok == 0) {
                vnode_put(v);
                r = ERR(ENOTDIR);
            } else {
                fscontext_set_cwd(fs, v);
                r = 0;
            }
        }
    }
    return r;
}

uint64_t sys_fchdir(uint32_t fd)
{
    struct fscontext *fs;
    struct vnode *v;
    uint64_t ok;
    uint64_t r;
    fs = cwd_fs();
    if (fs == NULL) {
        r = ERR(EPERM);
    } else {
        r = cwd_fd(fd, &v);
        if (r < ERR_FIRST) {
            ok = cwd_is_dir(v);
            if (ok == 0) {
                vnode_put(v);
                r = ERR(ENOTDIR);
            } else {
                fscontext_set_cwd(fs, v);
                r = 0;
            }
        }
    }
    return r;
}

uint64_t sys_chroot(void)
{
    struct fscontext *fs;
    struct vnode *v;
    uint64_t ok;
    uint64_t r;
    fs = cwd_fs();
    if (fs == NULL) {
        r = ERR(EPERM);
    } else {
        r = vfs_lookup(NULL, cwd_path(), true, &v);
        if (r < ERR_FIRST) {
            ok = cwd_is_dir(v);
            if (ok == 0) {
                vnode_put(v);
                r = ERR(ENOTDIR);
            } else {
                fscontext_set_root(fs, v);
                r = 0;
            }
        }
    }
    return r;
}
