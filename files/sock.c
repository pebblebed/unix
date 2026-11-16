/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/sock.lean by `lake build sock_gen`. Do not
 * edit. The Lean files hold the socket table's operations, the
 * proofs (sock_wake: no_lost_wakeup, owe_paid, word_owed; sock_inv
 * and sock_step: notify_exact, one_owner, holder_named, id_slot,
 * id_ticket, draw_fresh; sock_cover: abort_covers, word_step,
 * stale_ignored, dead_stays; and sock_tso, the same under x86-TSO:
 * the program has no plain store) and the printer that produced
 * this text. The wait and the wake are files/sock_prims.h's;
 * files/sock_glue.c makes a table, the socket files and the
 * requests to the daemon, trusted.
 */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "files/sock_prims.h"
#include "syscall/syscall.h"

uint64_t sock_alloc(struct netsock *n);
void sock_free(struct netsock *n, uint64_t id);
uint64_t sock_notify(struct netsock *n, uint64_t id, uint64_t sq, uint64_t m);
void sock_abort(struct netsock *n);
uint64_t sock_wait(struct netsock *n, uint64_t i, uint64_t w0);

uint64_t sock_alloc(struct netsock *n)
{
    uint64_t r;
    uint64_t i;
    uint64_t old;
    uint64_t po;
    uint64_t pi;
    uint64_t t;
    uint64_t d;
    r = 0;
    i = 0;
    while (i < NETSOCK_SOCK_MAX) {
        old = 0;
        (void)__atomic_compare_exchange_n(&sock_slot(n, i)->st, &old, SOCK_CLAIM, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
        if (old == 0) {
            po = __atomic_load_n(&sock_slot(n, i)->pout, __ATOMIC_ACQUIRE);
            pi = __atomic_load_n(&sock_slot(n, i)->pin, __ATOMIC_ACQUIRE);
            if (pi == po) {
                (void)__atomic_exchange_n(&sock_slot(n, i)->word, 0, __ATOMIC_ACQ_REL);
                sock_wake(n, i);
                t = __atomic_fetch_add(&netsock_ctr, 1, __ATOMIC_ACQ_REL);
                t = t + 1;
                r = t * NETSOCK_SOCK_MAX + i;
                (void)__atomic_exchange_n(&sock_slot(n, i)->st, r, __ATOMIC_ACQ_REL);
                d = __atomic_load_n(&n->down, __ATOMIC_ACQUIRE);
                if (d != 0) {
                    (void)__atomic_exchange_n(&sock_slot(n, i)->word, SOCK_DEAD, __ATOMIC_ACQ_REL);
                    sock_wake(n, i);
                }
                return r;
            } else {
                (void)__atomic_exchange_n(&sock_slot(n, i)->st, 0, __ATOMIC_ACQ_REL);
            }
        }
        i = i + 1;
    }
    return r;
}

void sock_free(struct netsock *n, uint64_t id)
{
    (void)__atomic_exchange_n(&sock_slot(n, (id) % (NETSOCK_SOCK_MAX))->st, 0, __ATOMIC_ACQ_REL);
}

uint64_t sock_notify(struct netsock *n, uint64_t id, uint64_t sq, uint64_t m)
{
    uint64_t r;
    uint64_t i;
    uint64_t t;
    uint64_t lo;
    uint64_t nw;
    uint64_t w;
    uint64_t old;
    if (id < NETSOCK_SOCK_MAX) {
        r = ERR(ENOENT);
        return r;
    }
    i = (id) % (NETSOCK_SOCK_MAX);
    (void)__atomic_fetch_add(&sock_slot(n, i)->pin, 1, __ATOMIC_ACQ_REL);
    t = __atomic_load_n(&sock_slot(n, i)->st, __ATOMIC_ACQUIRE);
    if (t != id) {
        (void)__atomic_fetch_add(&sock_slot(n, i)->pout, 1, __ATOMIC_ACQ_REL);
        r = ERR(ENOENT);
        return r;
    }
    lo = sq * SOCK_SEQ_STEP;
    nw = lo + m;
    while (1) {
        w = __atomic_load_n(&sock_slot(n, i)->word, __ATOMIC_ACQUIRE);
        if (w < lo) {
            old = w;
            (void)__atomic_compare_exchange_n(&sock_slot(n, i)->word, &old, nw, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
            if (old == w) {
                sock_wake(n, i);
                (void)__atomic_fetch_add(&sock_slot(n, i)->pout, 1, __ATOMIC_ACQ_REL);
                r = 1;
                return r;
            }
        } else {
            (void)__atomic_fetch_add(&sock_slot(n, i)->pout, 1, __ATOMIC_ACQ_REL);
            r = 1;
            return r;
        }
    }
    return r;
}

void sock_abort(struct netsock *n)
{
    uint64_t i;
    (void)__atomic_exchange_n(&n->down, 1, __ATOMIC_ACQ_REL);
    i = 0;
    while (i < NETSOCK_SOCK_MAX) {
        (void)__atomic_exchange_n(&sock_slot(n, i)->word, SOCK_DEAD, __ATOMIC_ACQ_REL);
        sock_wake(n, i);
        i = i + 1;
    }
}

uint64_t sock_wait(struct netsock *n, uint64_t i, uint64_t w0)
{
    uint64_t ws;
    uint64_t r;
    uint64_t sq;
    uint64_t w;
    while (1) {
        sq = __atomic_load_n(&sock_slot(n, i)->wseq, __ATOMIC_ACQUIRE);
        w = __atomic_load_n(&sock_slot(n, i)->word, __ATOMIC_ACQUIRE);
        if (w != w0) {
            r = 0;
            return r;
        }
        ws = sleepq_wait(sock_chan(n, i), sock_wseq(n, i), sq, 0, 0);
        if (ws == SLEEPQ_INTR) {
            r = ERR(ERESTARTSYS);
            return r;
        }
    }
    return r;
}
