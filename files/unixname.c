/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/unixname.lean by `lake build unixname_gen`. Do
 * not edit. The Lean files hold the names of local sockets and their
 * listeners' queues: a record of the pool claimed, published under a
 * name no record has, its backlog set, a connection queued at the
 * record a name is published under in one section of the name lock,
 * the connection that waited longest taken, and the close (the name
 * taken back, the cells drained, the record freed); the proofs
 * (unixname_inv, unixname_step, unixname_thm: name_mutex,
 * name_unique, pair_count, queued_live, connect_lands, free_empty,
 * accept_fifo, wake_accept, wake_connect, wake_close and
 * unixname_tso, the same under
 * x86-TSO: the program has no plain store) and the printer that
 * produced this text. The lock is the adaptive lock through its
 * specification (concurrency/adaptive_spec.lean); the pool, the
 * comparison of names and the wake are files/unix_glue.c's
 * (files/unixname_prims.h), trusted.
 */
#include <stddef.h>
#include <stdint.h>
#include "files/unix.h"
#include "files/unixname_prims.h"
#include "concurrency/adaptive.h"
#include "syscall/syscall.h"

uint64_t unix_name_alloc(uint64_t tok);
uint64_t unix_name_bind(uint64_t r, uint64_t key);
void unix_name_listen(uint64_t r, uint64_t bl);
uint64_t unix_name_lookup(uint64_t key);
uint64_t unix_name_connect(uint64_t key, uint64_t e);
uint64_t unix_name_accept(uint64_t r);
void unix_name_unbind(uint64_t r);
uint64_t unix_name_drain(uint64_t r);
void unix_name_free(uint64_t r);

uint64_t unix_name_alloc(uint64_t tok)
{
    uint64_t r;
    uint64_t ok;
    r = 1;
    while (r < UNIX_NAMES_MAX + 1) {
        ok = 0;
        (void)__atomic_compare_exchange_n(&unix_names[r].owner, &ok, tok, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
        if (ok == 0) {
            return r;
        }
        r = r + 1;
    }
    r = 0;
    return r;
}

uint64_t unix_name_bind(uint64_t r, uint64_t key)
{
    uint64_t k2;
    uint64_t dup;
    uint64_t j;
    uint64_t x;
    adaptive_acquire(&unix_name_lock);
    dup = 0;
    j = 1;
    while (j < UNIX_NAMES_MAX + 1) {
        k2 = unix_name_same(j, key);
        if (k2 == key) {
            dup = 1;
        }
        j = j + 1;
    }
    if (dup != 0) {
        x = ERR(EADDRINUSE);
    } else {
        unix_name_publish(r, key);
        x = 0;
    }
    adaptive_release(&unix_name_lock);
    return x;
}

void unix_name_listen(uint64_t r, uint64_t bl)
{
    if (UNIX_BACKLOG_MAX < bl) {
        bl = UNIX_BACKLOG_MAX;
    }
    (void)__atomic_exchange_n(&unix_names[r].backlog, bl, __ATOMIC_ACQ_REL);
}

uint64_t unix_name_lookup(uint64_t key)
{
    uint64_t k2;
    uint64_t r;
    uint64_t j;
    r = 0;
    j = 1;
    while (j < UNIX_NAMES_MAX + 1) {
        k2 = unix_name_same(j, key);
        if (k2 == key) {
            r = j;
        }
        j = j + 1;
    }
    return r;
}

uint64_t unix_name_connect(uint64_t key, uint64_t e)
{
    uint64_t r;
    uint64_t x;
    uint64_t bl;
    uint64_t cn;
    uint64_t hf;
    uint64_t fj;
    uint64_t j;
    uint64_t c;
    uint64_t s;
    uint64_t ok;
    adaptive_acquire(&unix_name_lock);
    r = unix_name_lookup(key);
    x = ERR(ECONNREFUSED);
    if (r != 0) {
        bl = __atomic_load_n(&unix_names[r].backlog, __ATOMIC_ACQUIRE);
        if (bl != 0) {
            cn = 0;
            hf = 0;
            fj = 0;
            j = 0;
            while (j < UNIX_BACKLOG_MAX) {
                c = __atomic_load_n(&unix_q[r * UNIX_BACKLOG_MAX + j], __ATOMIC_ACQUIRE);
                if (c != 0) {
                    cn = cn + 1;
                } else {
                    if (hf == 0) {
                        fj = j;
                        hf = 1;
                    }
                }
                j = j + 1;
            }
            x = r;
            if (hf != 0 && cn < bl) {
                s = __atomic_fetch_add(&unix_names[r].stamp, 1, __ATOMIC_ACQ_REL);
                (void)__atomic_exchange_n(&unix_qs[r * UNIX_BACKLOG_MAX + fj], s, __ATOMIC_ACQ_REL);
                ok = 0;
                (void)__atomic_compare_exchange_n(&unix_q[r * UNIX_BACKLOG_MAX + fj], &ok, e, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
                if (ok == 0) {
                    x = 0;
                }
            }
        }
    }
    adaptive_release(&unix_name_lock);
    if (x == 0) {
        unix_name_wake(r);
    }
    return x;
}

uint64_t unix_name_accept(uint64_t r)
{
    uint64_t hb;
    uint64_t bj;
    uint64_t bs;
    uint64_t j;
    uint64_t c;
    uint64_t s;
    uint64_t e;
    adaptive_acquire(&unix_name_lock);
    hb = 0;
    bj = 0;
    bs = 0;
    j = 0;
    while (j < UNIX_BACKLOG_MAX) {
        c = __atomic_load_n(&unix_q[r * UNIX_BACKLOG_MAX + j], __ATOMIC_ACQUIRE);
        if (c != 0) {
            s = __atomic_load_n(&unix_qs[r * UNIX_BACKLOG_MAX + j], __ATOMIC_ACQUIRE);
            if (hb == 0 || s < bs) {
                bj = j;
                bs = s;
                hb = 1;
            }
        }
        j = j + 1;
    }
    e = 0;
    if (hb != 0) {
        e = __atomic_exchange_n(&unix_q[r * UNIX_BACKLOG_MAX + bj], 0, __ATOMIC_ACQ_REL);
    }
    adaptive_release(&unix_name_lock);
    if (e != 0) {
        unix_name_wake(r);
    }
    return e;
}

void unix_name_unbind(uint64_t r)
{
    adaptive_acquire(&unix_name_lock);
    unix_name_unpublish(r);
    (void)__atomic_exchange_n(&unix_names[r].backlog, 0, __ATOMIC_ACQ_REL);
    adaptive_release(&unix_name_lock);
    unix_name_wake(r);
}

uint64_t unix_name_drain(uint64_t r)
{
    uint64_t e;
    uint64_t j;
    e = 0;
    j = 0;
    while (j < UNIX_BACKLOG_MAX) {
        e = __atomic_exchange_n(&unix_q[r * UNIX_BACKLOG_MAX + j], 0, __ATOMIC_ACQ_REL);
        if (e != 0) {
            return e;
        }
        j = j + 1;
    }
    return e;
}

void unix_name_free(uint64_t r)
{
    (void)__atomic_exchange_n(&unix_names[r].owner, 0, __ATOMIC_ACQ_REL);
}
