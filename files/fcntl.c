/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/fcntl.lean by `lake build fcntl_gen`. Do not
 * edit. The Lean file holds sys_fcntl (a dispatch on the request into
 * six arms: the two dups, the close-on-exec flag's read and store,
 * the status flags' read and store), the proof of each arm's result
 * and of the references it gets, puts and hands to a slot, and the
 * separate record lock entry after copy-in (lock_tr).
 * The primitives are
 * files/fcntl_prims.h and files/fdtab_prims.h (files/calls.c),
 * files/fd.h (the emitted files/fd.c) and files/vfs.h's file_put; the
 * dispatcher calls sys_fcntl by name (syscall/dispatch_prims.h).
 */
#include <stddef.h>
#include <stdint.h>
#include "files/vfs.h"
#include "files/fd.h"
#include "files/fdtab_prims.h"
#include "files/fdcall_prims.h"
#include "files/fcntl_prims.h"
#include "syscall/syscall.h"
#include "syscall/dispatch_prims.h"

uint64_t sys_fcntl(uint64_t fd, uint64_t cmd, uint64_t arg);
uint64_t sys_fcntl_lock(uint64_t fd, uint64_t cmd);

uint64_t sys_fcntl(uint64_t fd, uint64_t cmd, uint64_t arg)
{
    struct fdtable *t;
    struct file *f;
    uint64_t pa;
    uint64_t r;
    t = fd_table();
    if (t == NULL) {
        r = ERR(EBADF);
    } else {
        f = fd_lookup(t, fd);
        if (f == NULL) {
            r = ERR(EBADF);
        } else {
            pa = file_is_path(f);
            if (pa != 0 && cmd != F_DUPFD && cmd != F_DUPFD_CLOEXEC && cmd != F_GETFD && cmd != F_SETFD && cmd != F_GETFL) {
                r = ERR(EBADF);
                file_put(f);
            } else {
                if (cmd == F_DUPFD || cmd == F_DUPFD_CLOEXEC) {
                    r = fd_install(t, f, cmd == F_DUPFD_CLOEXEC, (uint32_t)arg);
                    if (ERR_FIRST - 1 < r) {
                        file_put(f);
                    }
                } else {
                    if (cmd == F_GETFD) {
                        r = fd_get_cloexec(t, fd);
                    } else {
                        if (cmd == F_SETFD) {
                            r = fd_set_cloexec(t, fd, (arg & FD_CLOEXEC) != 0);
                        } else {
                            if (cmd == F_GETFL) {
                                r = file_status_flags(f);
                            } else {
                                if (cmd == F_SETFL) {
                                    file_set_status_flags(f, arg);
                                    r = 0;
                                } else {
                                    r = ERR(EINVAL);
                                }
                            }
                        }
                    }
                    file_put(f);
                }
            }
        }
    }
    return r;
}

uint64_t sys_fcntl_lock(uint64_t fd, uint64_t cmd)
{
    struct fdtable *t;
    struct file *f;
    uint64_t pa;
    uint64_t r;
    t = fd_table();
    if (t == NULL) {
        r = ERR(EBADF);
    } else {
        f = fd_lookup(t, fd);
        if (f == NULL) {
            r = ERR(EBADF);
        } else {
            pa = file_is_path(f);
            if (pa != 0) {
                r = ERR(EBADF);
            } else {
                r = posix_lock(t, fd, f, cmd);
            }
            file_put(f);
        }
    }
    return r;
}
