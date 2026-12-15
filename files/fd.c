/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/fdg.lean by `lake build fd_gen`. Do not edit.
 * The Lean files hold the descriptor table's operations, the table
 * one that grows once from FD_SMALL slots to FD_MAX inside a section
 * of its lock; the proofs (files/fdg_inv.lean, the invariant;
 * files/fdg_vinv.lean and files/fdg_cinv.lean, this text's states
 * beside it; files/fdg_tso.lean, under x86-TSO; files/fdg_thm.lean,
 * what is read off: freed_unnamed, c_reserved_empty, reserved_alone,
 * the storages' theorems, size_read) and the printer that produced
 * this text.
 * The lock is the adaptive lock through its specification
 * (concurrency/adaptive_spec.lean); a file's count moves by vfs.c's
 * file_get and file_put; a table and a storage are made and freed
 * by files/fd_alloc.c.
 */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "files/fd.h"
#include "files/vfs.h"
#include "concurrency/adaptive.h"
#include "syscall/syscall.h"

uint64_t fd_grow(struct fdtable *fdt);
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
uint64_t fd_size(struct fdtable *fdt);

uint64_t fd_grow(struct fdtable *fdt)
{
    struct fdslot *ns;
    uint64_t gr;
    struct fdslot *os;
    uint64_t j;
    struct file *gf;
    uint64_t ge;
    uint64_t gv;
    gr = 0;
    ns = fdslots_new(FD_MAX);
    if (ns != NULL) {
        os = __atomic_load_n(&fdt->slots, __ATOMIC_ACQUIRE);
        j = 0;
        while (j < FD_SMALL) {
            gf = __atomic_load_n(&os[j].file, __ATOMIC_ACQUIRE);
            __atomic_store_n(&ns[j].file, gf, __ATOMIC_RELEASE);
            ge = __atomic_load_n(&os[j].cloexec, __ATOMIC_ACQUIRE);
            __atomic_store_n(&ns[j].cloexec, ge, __ATOMIC_RELEASE);
            gv = __atomic_load_n(&os[j].reserved, __ATOMIC_ACQUIRE);
            __atomic_store_n(&ns[j].reserved, gv, __ATOMIC_RELEASE);
            j = j + 1;
        }
        __atomic_store_n(&fdt->slots, ns, __ATOMIC_RELEASE);
        __atomic_store_n(&fdt->size, FD_MAX, __ATOMIC_RELEASE);
        fdslots_free(os, FD_SMALL);
        gr = 1;
    }
    return gr;
}

struct fdtable * fdtable_copy(struct fdtable *src)
{
    struct fdtable *nt;
    struct fdslot *sl;
    uint64_t n;
    struct fdslot *nsl;
    uint64_t i;
    struct file *f;
    uint64_t e;
    adaptive_acquire(&src->lock);
    sl = __atomic_load_n(&src->slots, __ATOMIC_ACQUIRE);
    n = __atomic_load_n(&src->size, __ATOMIC_ACQUIRE);
    if (FD_SMALL < n) {
        nt = fdtable_new_big();
    } else {
        nt = fdtable_new();
    }
    if (nt == NULL) {
        adaptive_release(&src->lock);
        return nt;
    }
    nsl = __atomic_load_n(&nt->slots, __ATOMIC_ACQUIRE);
    i = 0;
    while (i < n) {
        f = __atomic_load_n(&sl[i].file, __ATOMIC_ACQUIRE);
        if (f != NULL) {
            file_get(f);
            __atomic_store_n(&nsl[i].file, f, __ATOMIC_RELEASE);
        }
        e = __atomic_load_n(&sl[i].cloexec, __ATOMIC_ACQUIRE);
        __atomic_store_n(&nsl[i].cloexec, e, __ATOMIC_RELEASE);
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
    struct fdslot *sl;
    uint64_t n;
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
    sl = __atomic_load_n(&fdt->slots, __ATOMIC_ACQUIRE);
    n = __atomic_load_n(&fdt->size, __ATOMIC_ACQUIRE);
    i = 0;
    while (i < n) {
        f = __atomic_load_n(&sl[i].file, __ATOMIC_ACQUIRE);
        if (f != NULL) {
            __atomic_store_n(&sl[i].file, NULL, __ATOMIC_RELEASE);
            file_close_put(fdt, f);
        }
        __atomic_store_n(&sl[i].cloexec, 0, __ATOMIC_RELEASE);
        i = i + 1;
    }
    fdtable_free(fdt);
}

void fdtable_close_exec(struct fdtable *fdt)
{
    uint64_t i;
    struct fdslot *sl;
    uint64_t n;
    struct file *f;
    struct file *s;
    uint64_t e;
    i = 0;
    while (i < FD_MAX) {
        adaptive_acquire(&fdt->lock);
        sl = __atomic_load_n(&fdt->slots, __ATOMIC_ACQUIRE);
        n = __atomic_load_n(&fdt->size, __ATOMIC_ACQUIRE);
        f = NULL;
        while (i < n && f == NULL) {
            s = __atomic_load_n(&sl[i].file, __ATOMIC_ACQUIRE);
            e = __atomic_load_n(&sl[i].cloexec, __ATOMIC_ACQUIRE);
            if (s != NULL && e != 0) {
                f = s;
                __atomic_store_n(&sl[i].file, NULL, __ATOMIC_RELEASE);
                __atomic_store_n(&sl[i].cloexec, 0, __ATOMIC_RELEASE);
            }
            i = i + 1;
        }
        if (i < n) {
        } else {
            i = FD_MAX;
        }
        adaptive_release(&fdt->lock);
        if (f != NULL) {
            file_close_put(fdt, f);
        }
    }
}

uint64_t fd_install(struct fdtable *fdt, struct file *f, bool cloexec, uint64_t minfd)
{
    uint64_t gr;
    uint64_t r;
    struct fdslot *sl;
    uint64_t n;
    uint64_t i;
    struct file *s;
    uint64_t rv;
    r = ERR(EMFILE);
    if (minfd < FD_MAX) {
        adaptive_acquire(&fdt->lock);
        sl = __atomic_load_n(&fdt->slots, __ATOMIC_ACQUIRE);
        n = __atomic_load_n(&fdt->size, __ATOMIC_ACQUIRE);
        i = minfd;
        while (i < FD_MAX) {
            if (i < n) {
                s = __atomic_load_n(&sl[i].file, __ATOMIC_ACQUIRE);
                rv = __atomic_load_n(&sl[i].reserved, __ATOMIC_ACQUIRE);
                if (s == NULL && rv == 0) {
                    __atomic_store_n(&sl[i].file, f, __ATOMIC_RELEASE);
                    __atomic_store_n(&sl[i].cloexec, cloexec, __ATOMIC_RELEASE);
                    adaptive_release(&fdt->lock);
                    r = i;
                    return r;
                }
                i = i + 1;
            } else {
                gr = fd_grow(fdt);
                if (gr == 0) {
                    adaptive_release(&fdt->lock);
                    r = ERR(ENOMEM);
                    return r;
                }
                sl = __atomic_load_n(&fdt->slots, __ATOMIC_ACQUIRE);
                n = FD_MAX;
            }
        }
        adaptive_release(&fdt->lock);
    } else {
        r = ERR(EINVAL);
    }
    return r;
}

uint64_t fd_reserve(struct fdtable *fdt, uint64_t minfd)
{
    uint64_t gr;
    uint64_t r;
    struct fdslot *sl;
    uint64_t n;
    uint64_t i;
    struct file *s;
    uint64_t rv;
    r = ERR(EMFILE);
    if (minfd < FD_MAX) {
        adaptive_acquire(&fdt->lock);
        sl = __atomic_load_n(&fdt->slots, __ATOMIC_ACQUIRE);
        n = __atomic_load_n(&fdt->size, __ATOMIC_ACQUIRE);
        i = minfd;
        while (i < FD_MAX) {
            if (i < n) {
                s = __atomic_load_n(&sl[i].file, __ATOMIC_ACQUIRE);
                rv = __atomic_load_n(&sl[i].reserved, __ATOMIC_ACQUIRE);
                if (s == NULL && rv == 0) {
                    __atomic_store_n(&sl[i].reserved, 1, __ATOMIC_RELEASE);
                    adaptive_release(&fdt->lock);
                    r = i;
                    return r;
                }
                i = i + 1;
            } else {
                gr = fd_grow(fdt);
                if (gr == 0) {
                    adaptive_release(&fdt->lock);
                    r = ERR(ENOMEM);
                    return r;
                }
                sl = __atomic_load_n(&fdt->slots, __ATOMIC_ACQUIRE);
                n = FD_MAX;
            }
        }
        adaptive_release(&fdt->lock);
    } else {
        r = ERR(EINVAL);
    }
    return r;
}

void fd_commit(struct fdtable *fdt, uint64_t fd, struct file *f, bool cloexec)
{
    struct fdslot *sl;
    adaptive_acquire(&fdt->lock);
    sl = __atomic_load_n(&fdt->slots, __ATOMIC_ACQUIRE);
    __atomic_store_n(&sl[fd].reserved, 0, __ATOMIC_RELEASE);
    __atomic_store_n(&sl[fd].file, f, __ATOMIC_RELEASE);
    __atomic_store_n(&sl[fd].cloexec, cloexec, __ATOMIC_RELEASE);
    adaptive_release(&fdt->lock);
}

void fd_unreserve(struct fdtable *fdt, uint64_t fd)
{
    struct fdslot *sl;
    adaptive_acquire(&fdt->lock);
    sl = __atomic_load_n(&fdt->slots, __ATOMIC_ACQUIRE);
    __atomic_store_n(&sl[fd].reserved, 0, __ATOMIC_RELEASE);
    adaptive_release(&fdt->lock);
}

struct file * fd_lookup(struct fdtable *fdt, uint64_t fd)
{
    struct file *f;
    struct fdslot *sl;
    uint64_t n;
    f = NULL;
    if (fd < FD_MAX) {
        adaptive_acquire(&fdt->lock);
        sl = __atomic_load_n(&fdt->slots, __ATOMIC_ACQUIRE);
        n = __atomic_load_n(&fdt->size, __ATOMIC_ACQUIRE);
        if (fd < n) {
            f = __atomic_load_n(&sl[fd].file, __ATOMIC_ACQUIRE);
            if (f != NULL) {
                file_get(f);
            }
        }
        adaptive_release(&fdt->lock);
    }
    return f;
}

uint64_t fd_close(struct fdtable *fdt, uint64_t fd)
{
    uint64_t r;
    struct fdslot *sl;
    uint64_t n;
    struct file *f;
    r = ERR(EBADF);
    if (fd < FD_MAX) {
        adaptive_acquire(&fdt->lock);
        sl = __atomic_load_n(&fdt->slots, __ATOMIC_ACQUIRE);
        n = __atomic_load_n(&fdt->size, __ATOMIC_ACQUIRE);
        if (fd < n) {
            f = __atomic_load_n(&sl[fd].file, __ATOMIC_ACQUIRE);
            __atomic_store_n(&sl[fd].file, NULL, __ATOMIC_RELEASE);
            __atomic_store_n(&sl[fd].cloexec, 0, __ATOMIC_RELEASE);
        } else {
            f = NULL;
        }
        adaptive_release(&fdt->lock);
        if (f != NULL) {
            file_close_put(fdt, f);
            r = 0;
        }
    }
    return r;
}

uint64_t fd_dup2(struct fdtable *fdt, uint64_t oldfd, uint64_t newfd, bool cloexec)
{
    uint64_t gr;
    uint64_t r;
    struct fdslot *sl;
    uint64_t n;
    struct file *f;
    uint64_t rv;
    struct file *of;
    r = ERR(EBADF);
    if (oldfd < FD_MAX && newfd < FD_MAX) {
        adaptive_acquire(&fdt->lock);
        sl = __atomic_load_n(&fdt->slots, __ATOMIC_ACQUIRE);
        n = __atomic_load_n(&fdt->size, __ATOMIC_ACQUIRE);
        if (oldfd < n) {
            f = __atomic_load_n(&sl[oldfd].file, __ATOMIC_ACQUIRE);
        } else {
            f = NULL;
        }
        if (f == NULL) {
            adaptive_release(&fdt->lock);
            return r;
        }
        if (newfd < n) {
        } else {
            gr = fd_grow(fdt);
            if (gr == 0) {
                adaptive_release(&fdt->lock);
                r = ERR(ENOMEM);
                return r;
            }
            sl = __atomic_load_n(&fdt->slots, __ATOMIC_ACQUIRE);
            n = FD_MAX;
        }
        rv = __atomic_load_n(&sl[newfd].reserved, __ATOMIC_ACQUIRE);
        if (rv != 0) {
            adaptive_release(&fdt->lock);
            r = ERR(EBUSY);
            return r;
        }
        of = __atomic_load_n(&sl[newfd].file, __ATOMIC_ACQUIRE);
        if (of != f) {
            file_get(f);
            __atomic_store_n(&sl[newfd].file, f, __ATOMIC_RELEASE);
        } else {
            of = NULL;
        }
        __atomic_store_n(&sl[newfd].cloexec, cloexec, __ATOMIC_RELEASE);
        adaptive_release(&fdt->lock);
        if (of != NULL) {
            file_close_put(fdt, of);
        }
        r = newfd;
    }
    return r;
}

uint64_t fd_get_cloexec(struct fdtable *fdt, uint64_t fd)
{
    uint64_t r;
    struct fdslot *sl;
    uint64_t n;
    struct file *f;
    r = ERR(EBADF);
    if (fd < FD_MAX) {
        adaptive_acquire(&fdt->lock);
        sl = __atomic_load_n(&fdt->slots, __ATOMIC_ACQUIRE);
        n = __atomic_load_n(&fdt->size, __ATOMIC_ACQUIRE);
        if (fd < n) {
            f = __atomic_load_n(&sl[fd].file, __ATOMIC_ACQUIRE);
            if (f != NULL) {
                r = __atomic_load_n(&sl[fd].cloexec, __ATOMIC_ACQUIRE);
            }
        }
        adaptive_release(&fdt->lock);
    }
    return r;
}

uint64_t fd_set_cloexec(struct fdtable *fdt, uint64_t fd, bool on)
{
    uint64_t r;
    struct fdslot *sl;
    uint64_t n;
    struct file *f;
    r = ERR(EBADF);
    if (fd < FD_MAX) {
        adaptive_acquire(&fdt->lock);
        sl = __atomic_load_n(&fdt->slots, __ATOMIC_ACQUIRE);
        n = __atomic_load_n(&fdt->size, __ATOMIC_ACQUIRE);
        if (fd < n) {
            f = __atomic_load_n(&sl[fd].file, __ATOMIC_ACQUIRE);
            if (f != NULL) {
                __atomic_store_n(&sl[fd].cloexec, on, __ATOMIC_RELEASE);
                r = 0;
            }
        }
        adaptive_release(&fdt->lock);
    }
    return r;
}

uint64_t fd_size(struct fdtable *fdt)
{
    uint64_t r;
    adaptive_acquire(&fdt->lock);
    r = __atomic_load_n(&fdt->size, __ATOMIC_ACQUIRE);
    adaptive_release(&fdt->lock);
    return r;
}
