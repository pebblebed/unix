/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/eventfd.lean by `lake build eventfd_gen`. Do
 * not edit. The Lean files hold the eventfd's operations, the proofs
 * (eventfd_inv: count_le, count_step, read_ret,
 * no_lost_wakeup_reader and _writer, owe_paid, and eventfd_tso, the
 * same under x86-TSO: the program has no plain store) and the
 * printer that produced this text. The wait and the wake are
 * files/eventfd_prims.h's; files/eventfd_alloc.c makes an eventfd
 * and its open file and frees it, trusted.
 */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "files/eventfd_prims.h"
#include "syscall/syscall.h"

uint64_t eventfd_read(struct eventfd *e, uint64_t nb);
uint64_t eventfd_write(struct eventfd *e, uint64_t v, uint64_t nb);
uint64_t eventfd_poll(struct eventfd *e);

uint64_t eventfd_read(struct eventfd *e, uint64_t nb)
{
    uint64_t ws;
    uint64_t c;
    uint64_t old;
    uint64_t r;
    uint64_t sq;
    while (1) {
        c = __atomic_load_n(&e->count, __ATOMIC_ACQUIRE);
        if (c != 0) {
            old = c;
            (void)__atomic_compare_exchange_n(&e->count, &old, 0, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
            if (old == c) {
                eventfd_wake(e);
                r = c;
                return r;
            }
        } else {
            if (nb != 0) {
                r = 0;
                return r;
            }
            sq = __atomic_load_n(&e->seq, __ATOMIC_ACQUIRE);
            c = __atomic_load_n(&e->count, __ATOMIC_ACQUIRE);
            if (c == 0) {
                ws = sleepq_wait(eventfd_chan(e), &e->seq, sq, 0, 0);
                if (ws == SLEEPQ_INTR) {
                    r = EVENTFD_INTR;
                    return r;
                }
            }
        }
    }
    return r;
}

uint64_t eventfd_write(struct eventfd *e, uint64_t v, uint64_t nb)
{
    uint64_t ws;
    uint64_t r;
    uint64_t c;
    uint64_t sq;
    uint64_t old;
    if (v == UINT64_MAX) {
        r = ERR(EINVAL);
        return r;
    }
    while (1) {
        c = __atomic_load_n(&e->count, __ATOMIC_ACQUIRE);
        if (EFD_MAX - c < v) {
            if (nb != 0) {
                r = ERR(EAGAIN);
                return r;
            }
            sq = __atomic_load_n(&e->seq, __ATOMIC_ACQUIRE);
            c = __atomic_load_n(&e->count, __ATOMIC_ACQUIRE);
            if (EFD_MAX - c < v) {
                ws = sleepq_wait(eventfd_chan(e), &e->seq, sq, 0, 0);
                if (ws == SLEEPQ_INTR) {
                    r = ERR(ERESTARTSYS);
                    return r;
                }
            }
        } else {
            old = c;
            (void)__atomic_compare_exchange_n(&e->count, &old, c + v, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
            if (old == c) {
                eventfd_wake(e);
                r = 0;
                return r;
            }
        }
    }
    return r;
}

uint64_t eventfd_poll(struct eventfd *e)
{
    uint64_t c;
    uint64_t ev;
    c = __atomic_load_n(&e->count, __ATOMIC_ACQUIRE);
    ev = 0;
    if (c != 0) {
        ev = ev + POLLIN;
    }
    if (c < EFD_MAX) {
        ev = ev + POLLOUT;
    }
    return ev;
}
