/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/fdcall.lean by `lake build fdcall_gen`. Do not
 * edit. The Lean file holds the descriptor calls' two shapes (get the
 * file, check it, use it under its position lock, put it; and get,
 * use, put), the proof of each instance's result, its one put and its
 * lock, and the printer that produced this text. The primitives are
 * files/fdcall_prims.h (files/calls.c) and files/rw_prims.h (the
 * emitted files/rw.c); the dispatcher calls these six by name
 * (syscall/dispatch_prims.h).
 */
#include <stddef.h>
#include <stdint.h>
#include "files/vfs.h"
#include "files/fdcall_prims.h"
#include "files/rw_prims.h"
#include "syscall/syscall.h"
#include "syscall/dispatch_prims.h"

uint64_t sys_read(uint64_t fd, uint64_t p, uint64_t n, bool vector);
uint64_t sys_write(uint64_t fd, uint64_t p, uint64_t n);
uint64_t sys_getdents64(uint64_t fd, uint64_t p, uint64_t n);
uint64_t sys_lseek(uint64_t fd, uint64_t off, uint64_t whence);
uint64_t sys_fstat(uint64_t fd);
uint64_t sys_ioctl(uint64_t fd, uint32_t req, uint64_t arg);
uint64_t sys_fstatfs(uint64_t fd);

uint64_t sys_read(uint64_t fd, uint64_t p, uint64_t n, bool vector)
{
    struct file *f;
    uint64_t pa;
    uint64_t ok;
    uint64_t r;
    f = fd_file(fd);
    if (f == NULL) {
        r = ERR(EBADF);
    } else {
        pa = file_is_path(f);
        if (pa != 0) {
            r = ERR(EBADF);
        } else {
            ok = file_readable(f);
            if (ok == 0) {
                r = ERR(EBADF);
            } else {
                file_prepare_lock(f, p, n, false);
                r = file_transfer(f, p, n, vector ? 3 : 0);
                file_pos_unlock(f);
            }
        }
        file_put(f);
    }
    return r;
}

uint64_t sys_write(uint64_t fd, uint64_t p, uint64_t n)
{
    struct file *f;
    uint64_t pa;
    uint64_t ok;
    uint64_t r;
    f = fd_file(fd);
    if (f == NULL) {
        r = ERR(EBADF);
    } else {
        pa = file_is_path(f);
        if (pa != 0) {
            r = ERR(EBADF);
        } else {
            ok = file_writable(f);
            if (ok == 0) {
                r = ERR(EBADF);
            } else {
                file_prepare_lock(f, p, n, true);
                r = file_transfer(f, p, n, 1);
                file_pos_unlock(f);
            }
        }
        file_put(f);
    }
    return r;
}

uint64_t sys_getdents64(uint64_t fd, uint64_t p, uint64_t n)
{
    struct file *f;
    uint64_t pa;
    uint64_t ok;
    uint64_t r;
    f = fd_file(fd);
    if (f == NULL) {
        r = ERR(EBADF);
    } else {
        pa = file_is_path(f);
        if (pa != 0) {
            r = ERR(EBADF);
        } else {
            ok = file_has_readdir(f);
            if (ok == 0) {
                r = ERR(ENOTDIR);
            } else {
                file_prepare_lock(f, p, n, false);
                r = file_transfer(f, p, n, 2);
                file_pos_unlock(f);
            }
        }
        file_put(f);
    }
    return r;
}

uint64_t sys_lseek(uint64_t fd, uint64_t off, uint64_t whence)
{
    struct file *f;
    uint64_t pa;
    uint64_t ok;
    uint64_t r;
    f = fd_file(fd);
    if (f == NULL) {
        r = ERR(EBADF);
    } else {
        pa = file_is_path(f);
        if (pa != 0) {
            r = ERR(EBADF);
        } else {
            ok = file_has_lseek(f);
            if (ok == 0) {
                r = ERR(ESPIPE);
            } else {
                file_pos_lock(f);
                r = file_lseek(f, off, whence);
                file_pos_unlock(f);
            }
        }
        file_put(f);
    }
    return r;
}

uint64_t sys_fstat(uint64_t fd)
{
    struct file *f;
    uint64_t r;
    f = fd_file(fd);
    if (f == NULL) {
        r = ERR(EBADF);
    } else {
        r = file_stat(f);
        file_put(f);
    }
    return r;
}

uint64_t sys_ioctl(uint64_t fd, uint32_t req, uint64_t arg)
{
    struct file *f;
    uint64_t pa;
    uint64_t r;
    f = fd_file(fd);
    if (f == NULL) {
        r = ERR(EBADF);
    } else {
        pa = file_is_path(f);
        if (pa != 0) {
            r = ERR(EBADF);
        } else {
            r = file_ioctl(f, req, arg);
        }
        file_put(f);
    }
    return r;
}

uint64_t sys_fstatfs(uint64_t fd)
{
    struct file *f;
    uint64_t r;
    f = fd_file(fd);
    if (f == NULL) {
        r = ERR(EBADF);
    } else {
        r = file_statfs(f);
        file_put(f);
    }
    return r;
}
