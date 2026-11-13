/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/fdtab.lean by `lake build fdtab_gen`. Do not
 * edit. The Lean file holds the calls on the descriptor table (close,
 * dup, dup2, dup3), the proof of each one's result and of the
 * references it gets, puts and hands to a slot, and the printer that
 * produced this text. The primitives are files/fdtab_prims.h
 * (files/calls.c), files/fd.h (the emitted files/fd.c) and
 * files/vfs.h's file_put; the dispatcher calls these four by name
 * (syscall/dispatch_prims.h).
 */
#include <stddef.h>
#include <stdint.h>
#include "files/vfs.h"
#include "files/fd.h"
#include "files/fdtab_prims.h"
#include "syscall/syscall.h"
#include "syscall/dispatch_prims.h"

uint64_t sys_close(uint64_t fd);
uint64_t sys_dup(uint64_t fd);
uint64_t sys_dup2(uint64_t oldfd, uint64_t newfd);
uint64_t sys_dup3(uint64_t oldfd, uint64_t newfd, uint64_t flags);

uint64_t sys_close(uint64_t fd)
{
    struct fdtable *t;
    uint64_t r;
    t = fd_table();
    if (t == NULL) {
        r = ERR(EBADF);
    } else {
        r = fd_close(t, fd);
    }
    return r;
}

uint64_t sys_dup(uint64_t fd)
{
    struct fdtable *t;
    struct file *f;
    uint64_t r;
    t = fd_table();
    if (t == NULL) {
        r = ERR(EBADF);
    } else {
        f = fd_lookup(t, fd);
        if (f == NULL) {
            r = ERR(EBADF);
        } else {
            r = fd_install(t, f, false, 0);
            if (ERR_FIRST - 1 < r) {
                file_put(f);
            }
        }
    }
    return r;
}

uint64_t sys_dup2(uint64_t oldfd, uint64_t newfd)
{
    struct fdtable *t;
    struct file *f;
    uint64_t r;
    t = fd_table();
    if (t == NULL) {
        r = ERR(EBADF);
    } else {
        if (oldfd == newfd) {
            f = fd_lookup(t, oldfd);
            if (f == NULL) {
                r = ERR(EBADF);
            } else {
                file_put(f);
                r = newfd;
            }
        } else {
            r = fd_dup2(t, oldfd, newfd, false);
        }
    }
    return r;
}

uint64_t sys_dup3(uint64_t oldfd, uint64_t newfd, uint64_t flags)
{
    struct fdtable *t;
    uint64_t r;
    t = fd_table();
    if (t == NULL) {
        r = ERR(EBADF);
    } else {
        if (oldfd == newfd) {
            r = ERR(EINVAL);
        } else {
            if (flags != 0 && flags != O_CLOEXEC) {
                r = ERR(EINVAL);
            } else {
                r = fd_dup2(t, oldfd, newfd, (flags & O_CLOEXEC) != 0);
            }
        }
    }
    return r;
}
