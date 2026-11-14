/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/fd.lean by `lake build fd_gen`. Do not edit.
 * The Lean files hold the descriptor table's operations, the proofs
 * (files/fd_inv.lean: open_file_count, freed_unnamed, table_count,
 * teardown_alone, get_live; reserved_empty, reserved_count,
 * reserved_alone, handout_unreserved, reserved_unseen) and the
 * printer that produced this text.
 * The lock is the adaptive lock through its specification
 * (concurrency/adaptive_spec.lean); a file's count moves by vfs.c's
 * file_get and file_put; a table is made and freed by
 * files/fd_alloc.c.
 */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "files/fd.h"
#include "files/vfs.h"
#include "concurrency/adaptive.h"
#include "syscall/syscall.h"

struct fdtable * fdtable_copy(struct fdtable *src);
struct fdtable * fdtable_get(struct fdtable *fdt);
void fdtable_put(struct fdtable *fdt);
void fdtable_close_exec(struct fdtable *fdt);
uint64_t fd_install(struct fdtable *fdt, struct file *f, bool cloexec, uint64_t minfd);
uint64_t fd_reserve(struct fdtable *fdt, uint64_t minfd);
void fd_commit(struct fdtable *fdt, uint64_t fd, struct file *f, bool cloexec);
void fd_unreserve(struct fdtable *fdt, uint64_t fd);
struct file * fd_lookup(struct fdtable *fdt, uint64_t fd);
uint64_t fd_close(struct fdtable *fdt, uint64_t fd);
uint64_t fd_dup2(struct fdtable *fdt, uint64_t oldfd, uint64_t newfd, bool cloexec);
uint64_t fd_get_cloexec(struct fdtable *fdt, uint64_t fd);
uint64_t fd_set_cloexec(struct fdtable *fdt, uint64_t fd, bool on);

struct fdtable * fdtable_copy(struct fdtable *src)
{
    struct fdtable *nt;
    uint64_t i;
    struct file *f;
    uint64_t e;
    nt = fdtable_new();
    if (nt == NULL) {
        return nt;
    }
    adaptive_acquire(&src->lock);
    i = 0;
    while (i < FD_MAX) {
        f = __atomic_load_n(&src->fd[i], __ATOMIC_ACQUIRE);
        if (f != NULL) {
            file_get(f);
            __atomic_store_n(&nt->fd[i], f, __ATOMIC_RELEASE);
        }
        e = __atomic_load_n(&src->cloexec[i], __ATOMIC_ACQUIRE);
        __atomic_store_n(&nt->cloexec[i], e, __ATOMIC_RELEASE);
        i = i + 1;
    }
    adaptive_release(&src->lock);
    return nt;
}

struct fdtable * fdtable_get(struct fdtable *fdt)
{
    (void)__atomic_fetch_add(&fdt->refs, 1, __ATOMIC_ACQ_REL);
    return fdt;
}

void fdtable_put(struct fdtable *fdt)
{
    uint64_t ov;
    uint64_t sn;
    uint64_t i;
    struct file *f;
    ov = __atomic_load_n(&fdt->refs, __ATOMIC_ACQUIRE);
    sn = ov;
    (void)__atomic_compare_exchange_n(&fdt->refs, &sn, ov - 1, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
    while (sn != ov) {
        ov = sn;
        sn = ov;
        (void)__atomic_compare_exchange_n(&fdt->refs, &sn, ov - 1, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
    }
    if (ov != 1) {
        return;
    }
    i = 0;
    while (i < FD_MAX) {
        f = __atomic_load_n(&fdt->fd[i], __ATOMIC_ACQUIRE);
        if (f != NULL) {
            __atomic_store_n(&fdt->fd[i], NULL, __ATOMIC_RELEASE);
            file_put(f);
        }
        __atomic_store_n(&fdt->cloexec[i], 0, __ATOMIC_RELEASE);
        i = i + 1;
    }
    fdtable_free(fdt);
}

void fdtable_close_exec(struct fdtable *fdt)
{
    uint64_t i;
    struct file *f;
    struct file *s;
    uint64_t e;
    i = 0;
    while (i < FD_MAX) {
        adaptive_acquire(&fdt->lock);
        f = NULL;
        while (i < FD_MAX && f == NULL) {
            s = __atomic_load_n(&fdt->fd[i], __ATOMIC_ACQUIRE);
            e = __atomic_load_n(&fdt->cloexec[i], __ATOMIC_ACQUIRE);
            if (s != NULL && e != 0) {
                f = s;
                __atomic_store_n(&fdt->fd[i], NULL, __ATOMIC_RELEASE);
                __atomic_store_n(&fdt->cloexec[i], 0, __ATOMIC_RELEASE);
            }
            i = i + 1;
        }
        adaptive_release(&fdt->lock);
        if (f != NULL) {
            file_put(f);
        }
    }
}

uint64_t fd_install(struct fdtable *fdt, struct file *f, bool cloexec, uint64_t minfd)
{
    uint64_t r;
    uint64_t i;
    struct file *s;
    uint64_t rv;
    r = ERR(EMFILE);
    if (minfd < FD_MAX) {
        adaptive_acquire(&fdt->lock);
        i = minfd;
        while (i < FD_MAX) {
            s = __atomic_load_n(&fdt->fd[i], __ATOMIC_ACQUIRE);
            rv = __atomic_load_n(&fdt->reserved[i], __ATOMIC_ACQUIRE);
            if (s == NULL && rv == 0) {
                __atomic_store_n(&fdt->fd[i], f, __ATOMIC_RELEASE);
                __atomic_store_n(&fdt->cloexec[i], cloexec, __ATOMIC_RELEASE);
                adaptive_release(&fdt->lock);
                r = i;
                return r;
            }
            i = i + 1;
        }
        adaptive_release(&fdt->lock);
    } else {
        r = ERR(EINVAL);
    }
    return r;
}

uint64_t fd_reserve(struct fdtable *fdt, uint64_t minfd)
{
    uint64_t r;
    uint64_t i;
    struct file *s;
    uint64_t rv;
    r = ERR(EMFILE);
    if (minfd < FD_MAX) {
        adaptive_acquire(&fdt->lock);
        i = minfd;
        while (i < FD_MAX) {
            s = __atomic_load_n(&fdt->fd[i], __ATOMIC_ACQUIRE);
            rv = __atomic_load_n(&fdt->reserved[i], __ATOMIC_ACQUIRE);
            if (s == NULL && rv == 0) {
                __atomic_store_n(&fdt->reserved[i], 1, __ATOMIC_RELEASE);
                adaptive_release(&fdt->lock);
                r = i;
                return r;
            }
            i = i + 1;
        }
        adaptive_release(&fdt->lock);
    } else {
        r = ERR(EINVAL);
    }
    return r;
}

void fd_commit(struct fdtable *fdt, uint64_t fd, struct file *f, bool cloexec)
{
    adaptive_acquire(&fdt->lock);
    __atomic_store_n(&fdt->reserved[fd], 0, __ATOMIC_RELEASE);
    __atomic_store_n(&fdt->fd[fd], f, __ATOMIC_RELEASE);
    __atomic_store_n(&fdt->cloexec[fd], cloexec, __ATOMIC_RELEASE);
    adaptive_release(&fdt->lock);
}

void fd_unreserve(struct fdtable *fdt, uint64_t fd)
{
    adaptive_acquire(&fdt->lock);
    __atomic_store_n(&fdt->reserved[fd], 0, __ATOMIC_RELEASE);
    adaptive_release(&fdt->lock);
}

struct file * fd_lookup(struct fdtable *fdt, uint64_t fd)
{
    struct file *f;
    f = NULL;
    if (fd < FD_MAX) {
        adaptive_acquire(&fdt->lock);
        f = __atomic_load_n(&fdt->fd[fd], __ATOMIC_ACQUIRE);
        if (f != NULL) {
            file_get(f);
        }
        adaptive_release(&fdt->lock);
    }
    return f;
}

uint64_t fd_close(struct fdtable *fdt, uint64_t fd)
{
    uint64_t r;
    struct file *f;
    r = ERR(EBADF);
    if (fd < FD_MAX) {
        adaptive_acquire(&fdt->lock);
        f = __atomic_load_n(&fdt->fd[fd], __ATOMIC_ACQUIRE);
        __atomic_store_n(&fdt->fd[fd], NULL, __ATOMIC_RELEASE);
        __atomic_store_n(&fdt->cloexec[fd], 0, __ATOMIC_RELEASE);
        adaptive_release(&fdt->lock);
        if (f != NULL) {
            file_put(f);
            r = 0;
        }
    }
    return r;
}

uint64_t fd_dup2(struct fdtable *fdt, uint64_t oldfd, uint64_t newfd, bool cloexec)
{
    uint64_t r;
    struct file *f;
    uint64_t rv;
    struct file *of;
    r = ERR(EBADF);
    if (oldfd < FD_MAX && newfd < FD_MAX) {
        adaptive_acquire(&fdt->lock);
        f = __atomic_load_n(&fdt->fd[oldfd], __ATOMIC_ACQUIRE);
        if (f == NULL) {
            adaptive_release(&fdt->lock);
            return r;
        }
        rv = __atomic_load_n(&fdt->reserved[newfd], __ATOMIC_ACQUIRE);
        if (rv != 0) {
            adaptive_release(&fdt->lock);
            r = ERR(EBUSY);
            return r;
        }
        of = __atomic_load_n(&fdt->fd[newfd], __ATOMIC_ACQUIRE);
        if (of != f) {
            file_get(f);
            __atomic_store_n(&fdt->fd[newfd], f, __ATOMIC_RELEASE);
        } else {
            of = NULL;
        }
        __atomic_store_n(&fdt->cloexec[newfd], cloexec, __ATOMIC_RELEASE);
        adaptive_release(&fdt->lock);
        if (of != NULL) {
            file_put(of);
        }
        r = newfd;
    }
    return r;
}

uint64_t fd_get_cloexec(struct fdtable *fdt, uint64_t fd)
{
    uint64_t r;
    struct file *f;
    r = ERR(EBADF);
    if (fd < FD_MAX) {
        adaptive_acquire(&fdt->lock);
        f = __atomic_load_n(&fdt->fd[fd], __ATOMIC_ACQUIRE);
        if (f != NULL) {
            r = __atomic_load_n(&fdt->cloexec[fd], __ATOMIC_ACQUIRE);
        }
        adaptive_release(&fdt->lock);
    }
    return r;
}

uint64_t fd_set_cloexec(struct fdtable *fdt, uint64_t fd, bool on)
{
    uint64_t r;
    struct file *f;
    r = ERR(EBADF);
    if (fd < FD_MAX) {
        adaptive_acquire(&fdt->lock);
        f = __atomic_load_n(&fdt->fd[fd], __ATOMIC_ACQUIRE);
        if (f != NULL) {
            __atomic_store_n(&fdt->cloexec[fd], on, __ATOMIC_RELEASE);
            r = 0;
        }
        adaptive_release(&fdt->lock);
    }
    return r;
}
