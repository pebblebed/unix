/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/fdcall.lean by `lake build fdcall_gen`. Do not
 * edit. The Lean file holds the descriptor calls' shape (get the
 * file, check its mode, use it under its position lock, put it), the
 * proof of each instance's result, its one put and its lock, and the
 * printer that produced this text. The primitives are
 * files/fdcall_prims.h (files/calls.c) and files/rw_prims.h (the
 * emitted files/rw.c); the dispatcher calls these three by name
 * (syscall/dispatch_prims.h).
 */
#include <stddef.h>
#include <stdint.h>
#include "files/vfs.h"
#include "files/fdcall_prims.h"
#include "files/rw_prims.h"
#include "syscall/syscall.h"
#include "syscall/dispatch_prims.h"

uint64_t sys_read(uint64_t fd, uint64_t p, uint64_t n);
uint64_t sys_write(uint64_t fd, uint64_t p, uint64_t n);
uint64_t sys_getdents64(uint64_t fd, uint64_t p, uint64_t n);

uint64_t sys_read(uint64_t fd, uint64_t p, uint64_t n)
{
    struct file *f;
    uint64_t ok;
    uint64_t r;
    f = fd_file(fd);
    if (f == NULL) {
        r = ERR(EBADF);
    } else {
        ok = file_readable(f);
        if (ok == 0) {
            r = ERR(EBADF);
        } else {
            file_pos_lock(f);
            r = vfs_read_user(f, p, n);
            file_pos_unlock(f);
        }
        file_put(f);
    }
    return r;
}

uint64_t sys_write(uint64_t fd, uint64_t p, uint64_t n)
{
    struct file *f;
    uint64_t ok;
    uint64_t r;
    f = fd_file(fd);
    if (f == NULL) {
        r = ERR(EBADF);
    } else {
        ok = file_writable(f);
        if (ok == 0) {
            r = ERR(EBADF);
        } else {
            file_pos_lock(f);
            r = vfs_write_user(f, p, n);
            file_pos_unlock(f);
        }
        file_put(f);
    }
    return r;
}

uint64_t sys_getdents64(uint64_t fd, uint64_t p, uint64_t n)
{
    struct file *f;
    uint64_t ok;
    uint64_t r;
    f = fd_file(fd);
    if (f == NULL) {
        r = ERR(EBADF);
    } else {
        ok = file_has_readdir(f);
        if (ok == 0) {
            r = ERR(ENOTDIR);
        } else {
            file_pos_lock(f);
            r = vfs_getdents_user(f, p, n);
            file_pos_unlock(f);
        }
        file_put(f);
    }
    return r;
}
