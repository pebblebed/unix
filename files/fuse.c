/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/fuse.lean by `lake build fuse_gen`. Do not
 * edit. The Lean files hold a FUSE connection's operations, the
 * proofs (fuse_inv and fuse_step: take_once, reply_once,
 * reply_exact, answered_stays, own_excl, sender_owns, no_orphan,
 * ticket_fresh, no_lost_wakeup_sender and _reader, abort_covers, and
 * fuse_tso, the same under x86-TSO: the program has no plain store)
 * and the printer that produced this text. The waits, the wakes and
 * the request's fields are files/fuse_prims.h's; files/fuse_glue.c
 * makes a connection and its open file, trusted.
 */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "files/fuse_prims.h"
#include "syscall/syscall.h"

uint64_t fuse_send(struct fuse_conn *c, struct fuse_req *q, uint64_t nr);
uint64_t fuse_take(struct fuse_conn *c, uint64_t nb);
uint64_t fuse_reply(struct fuse_conn *c, uint64_t uq, const void *buf, uint64_t len);
void fuse_abort(struct fuse_conn *c);
uint64_t fuse_poll(struct fuse_conn *c);
uint64_t fuse_mount(struct fuse_conn *c);

uint64_t fuse_send(struct fuse_conn *c, struct fuse_req *q, uint64_t nr)
{
    uint64_t fat;
    uint64_t r;
    uint64_t ab;
    uint64_t u;
    uint64_t got;
    uint64_t i;
    uint64_t old;
    uint64_t uq;
    uint64_t fin;
    uint64_t sq;
    uint64_t st;
    ab = __atomic_load_n(&c->abort, __ATOMIC_ACQUIRE);
    if (ab != 0) {
        r = ERR(ENOTCONN);
        return r;
    }
    u = __atomic_fetch_add(&c->ctr, 1, __ATOMIC_ACQ_REL);
    got = 0;
    while (got == 0) {
        i = 0;
        while (i < FUSE_REQ_MAX && got == 0) {
            old = 0;
            (void)__atomic_compare_exchange_n(&c->state[i], &old, u * FUSE_UNIQ_STEP + FUSE_UNIQ_STEP + i + FUSE_FILL, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
            if (old == 0) {
                got = 1;
            } else {
                i = i + 1;
            }
        }
        if (got == 0) {
            fuse_pause();
            fat = fuse_fatal();
            if (fat != 0) {
                r = ERR(EINTR);
                return r;
            }
            ab = __atomic_load_n(&c->abort, __ATOMIC_ACQUIRE);
            if (ab != 0) {
                r = ERR(ENOTCONN);
                return r;
            }
        }
    }
    uq = u * FUSE_UNIQ_STEP + FUSE_UNIQ_STEP + i;
    fuse_slot_fill(c, i, uq, q);
    if (nr != 0) {
        (void)__atomic_exchange_n(&c->state[i], uq + FUSE_PENDN, __ATOMIC_ACQ_REL);
    } else {
        (void)__atomic_exchange_n(&c->state[i], uq + FUSE_PEND, __ATOMIC_ACQ_REL);
    }
    fuse_wake_readers(c);
    ab = __atomic_load_n(&c->abort, __ATOMIC_ACQUIRE);
    if (nr != 0) {
        r = 0;
        if (ab != 0) {
            r = ERR(ENOTCONN);
            old = uq + FUSE_PENDN;
            (void)__atomic_compare_exchange_n(&c->state[i], &old, 0, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
        }
        return r;
    }
    if (ab != 0) {
        old = uq + FUSE_PEND;
        (void)__atomic_compare_exchange_n(&c->state[i], &old, uq + FUSE_DONEA, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
    }
    fin = 0;
    while (fin == 0) {
        sq = __atomic_load_n(&c->seq[i], __ATOMIC_ACQUIRE);
        st = __atomic_load_n(&c->state[i], __ATOMIC_ACQUIRE);
        if (st == uq + FUSE_DONE) {
            r = fuse_slot_result(c, i, q);
            fin = 1;
        } else {
            if (st == uq + FUSE_DONEA) {
                r = ERR(ENOTCONN);
                fin = 1;
            } else {
                fat = fuse_fatal();
                if (fat != 0 && (st == uq + FUSE_PEND || st == uq + FUSE_SENT)) {
                    old = st;
                    (void)__atomic_compare_exchange_n(&c->state[i], &old, 0, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
                    if (old == st) {
                        r = ERR(EINTR);
                        return r;
                    }
                } else {
                    fuse_wait_slot(c, i, sq);
                }
            }
        }
    }
    (void)__atomic_exchange_n(&c->state[i], 0, __ATOMIC_ACQ_REL);
    return r;
}

uint64_t fuse_take(struct fuse_conn *c, uint64_t nb)
{
    uint64_t ws;
    uint64_t m;
    uint64_t r;
    uint64_t armed;
    uint64_t ab;
    uint64_t i;
    uint64_t st;
    uint64_t old;
    uint64_t sq;
    m = __atomic_load_n(&c->mounted, __ATOMIC_ACQUIRE);
    if (m == 0) {
        r = ERR(EPERM);
        return r;
    }
    armed = 0;
    while (1) {
        ab = __atomic_load_n(&c->abort, __ATOMIC_ACQUIRE);
        if (ab != 0) {
            r = ERR(ENODEV);
            return r;
        }
        i = 0;
        while (i < FUSE_REQ_MAX) {
            st = __atomic_load_n(&c->state[i], __ATOMIC_ACQUIRE);
            if ((st) % (FUSE_UNIQ_STEP) == FUSE_PEND + i) {
                old = st;
                (void)__atomic_compare_exchange_n(&c->state[i], &old, st + FUSE_TO_READ, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
                if (old == st) {
                    fuse_slot_out(c, i);
                    (void)__atomic_exchange_n(&c->state[i], st + FUSE_PEND_TO_SENT, __ATOMIC_ACQ_REL);
                    fuse_wake_slot(c, i);
                    ab = __atomic_load_n(&c->abort, __ATOMIC_ACQUIRE);
                    if (ab != 0) {
                        old = st + FUSE_PEND_TO_SENT;
                        (void)__atomic_compare_exchange_n(&c->state[i], &old, st + FUSE_PEND_TO_DONEA, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
                        if (old == st + FUSE_PEND_TO_SENT) {
                            fuse_wake_slot(c, i);
                        }
                    }
                    r = 1;
                    return r;
                }
            } else {
                if ((st) % (FUSE_UNIQ_STEP) == FUSE_PENDN + i) {
                    old = st;
                    (void)__atomic_compare_exchange_n(&c->state[i], &old, st + FUSE_TO_READ, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
                    if (old == st) {
                        fuse_slot_out(c, i);
                        (void)__atomic_exchange_n(&c->state[i], 0, __ATOMIC_ACQ_REL);
                        r = 1;
                        return r;
                    }
                }
            }
            i = i + 1;
        }
        if (armed != 0) {
            ws = fuse_wait_readers(c, sq);
            if (ws == SLEEPQ_INTR) {
                r = ERR(ERESTARTSYS);
                return r;
            }
        } else {
            if (nb != 0) {
                r = 0;
                return r;
            }
            armed = 1;
        }
        sq = __atomic_load_n(&c->rseq, __ATOMIC_ACQUIRE);
    }
    return r;
}

uint64_t fuse_reply(struct fuse_conn *c, uint64_t uq, const void *buf, uint64_t len)
{
    uint64_t r;
    uint64_t m;
    uint64_t i;
    uint64_t old;
    m = __atomic_load_n(&c->mounted, __ATOMIC_ACQUIRE);
    if (m == 0) {
        r = ERR(EPERM);
        return r;
    }
    i = (uq) % (FUSE_REQ_MAX);
    if ((uq) % (FUSE_UNIQ_STEP) != i) {
        r = ERR(ENOENT);
        return r;
    }
    old = uq + FUSE_SENT;
    (void)__atomic_compare_exchange_n(&c->state[i], &old, uq + FUSE_ANSW, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
    if (old != uq + FUSE_SENT) {
        r = ERR(ENOENT);
        return r;
    }
    r = fuse_slot_in(c, i, buf, len);
    (void)__atomic_exchange_n(&c->state[i], uq + FUSE_DONE, __ATOMIC_ACQ_REL);
    fuse_wake_slot(c, i);
    return r;
}

void fuse_abort(struct fuse_conn *c)
{
    uint64_t old;
    uint64_t i;
    uint64_t st;
    old = __atomic_exchange_n(&c->abort, 1, __ATOMIC_ACQ_REL);
    fuse_wake_readers(c);
    if (old != 0) {
        return;
    }
    i = 0;
    while (i < FUSE_REQ_MAX) {
        st = __atomic_load_n(&c->state[i], __ATOMIC_ACQUIRE);
        if ((st) % (FUSE_UNIQ_STEP) == FUSE_PEND + i) {
            old = st;
            (void)__atomic_compare_exchange_n(&c->state[i], &old, st + FUSE_PEND_TO_DONEA, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
            if (old == st) {
                fuse_wake_slot(c, i);
            }
        } else {
            if ((st) % (FUSE_UNIQ_STEP) == FUSE_SENT + i) {
                old = st;
                (void)__atomic_compare_exchange_n(&c->state[i], &old, st + FUSE_SENT_TO_DONEA, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
                if (old == st) {
                    fuse_wake_slot(c, i);
                }
            } else {
                if ((st) % (FUSE_UNIQ_STEP) == FUSE_PENDN + i) {
                    old = st;
                    (void)__atomic_compare_exchange_n(&c->state[i], &old, 0, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
                }
            }
        }
        i = i + 1;
    }
}

uint64_t fuse_poll(struct fuse_conn *c)
{
    uint64_t m;
    uint64_t ab;
    uint64_t ev;
    uint64_t i;
    uint64_t got;
    uint64_t st;
    m = __atomic_load_n(&c->mounted, __ATOMIC_ACQUIRE);
    ab = __atomic_load_n(&c->abort, __ATOMIC_ACQUIRE);
    if (m == 0 || ab != 0) {
        ev = POLLERR;
    } else {
        ev = POLLOUT;
        i = 0;
        got = 0;
        while (i < FUSE_REQ_MAX && got == 0) {
            st = __atomic_load_n(&c->state[i], __ATOMIC_ACQUIRE);
            if ((st) % (FUSE_UNIQ_STEP) == FUSE_PEND + i || (st) % (FUSE_UNIQ_STEP) == FUSE_PENDN + i) {
                got = 1;
            }
            i = i + 1;
        }
        if (got != 0) {
            ev = ev + POLLIN;
        }
    }
    return ev;
}

uint64_t fuse_mount(struct fuse_conn *c)
{
    uint64_t old;
    old = 0;
    (void)__atomic_compare_exchange_n(&c->mounted, &old, 1, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
    return old;
}
