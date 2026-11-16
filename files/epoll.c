/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/epoll.lean by `lake build epoll_gen`. Do not
 * edit. The Lean files hold the epoll's operations, the proofs
 * (epoll_inv: epoll_mutex, list_nodup, slot_in_bounds, report_sound,
 * stale_only, copy_in_range, and epoll_tso, the same under x86-TSO:
 * the program has no plain store) and the printer that produced this
 * text. The lock is the adaptive lock through its specification
 * (concurrency/adaptive_spec.lean); the probe, the event's packing
 * and the wait are files/epoll_prims.h's; files/epoll_alloc.c makes
 * an epoll and its open file and frees it, trusted.
 */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "files/epoll_prims.h"
#include "syscall/syscall.h"

uint64_t epoll_ctl_slot(struct epoll *ep, uint64_t op, uint64_t fd, uint64_t id, uint64_t ev, uint64_t et, uint64_t data);
uint64_t epoll_wait_user(struct epoll *ep, uint64_t p, uint64_t max, uint64_t zero, uint64_t peek, uint64_t deadline, uint64_t forever);

uint64_t epoll_ctl_slot(struct epoll *ep, uint64_t op, uint64_t fd, uint64_t id, uint64_t ev, uint64_t et, uint64_t data)
{
    uint64_t j;
    uint64_t hit;
    uint64_t fr;
    uint64_t u;
    uint64_t f;
    uint64_t r;
    adaptive_acquire(&ep->lock);
    j = 0;
    hit = EPOLL_WATCH_MAX;
    fr = EPOLL_WATCH_MAX;
    while (j < EPOLL_WATCH_MAX) {
        u = __atomic_load_n(&ep->slot[j].used, __ATOMIC_ACQUIRE);
        if (u != 0) {
            f = __atomic_load_n(&ep->slot[j].sfd, __ATOMIC_ACQUIRE);
            if (f == fd) {
                hit = j;
            }
        } else {
            if (fr == EPOLL_WATCH_MAX) {
                fr = j;
            }
        }
        j = j + 1;
    }
    if (hit != EPOLL_WATCH_MAX) {
        j = hit;
        f = __atomic_load_n(&ep->slot[j].sid, __ATOMIC_ACQUIRE);
        if (f != id) {
            (void)__atomic_exchange_n(&ep->slot[j].used, 0, __ATOMIC_ACQ_REL);
            fr = hit;
            hit = EPOLL_WATCH_MAX;
        }
    }
    if (op == EPOLL_CTL_ADD) {
        if (hit != EPOLL_WATCH_MAX) {
            r = ERR(EEXIST);
        } else {
            if (fr == EPOLL_WATCH_MAX) {
                r = ERR(ENOSPC);
            } else {
                j = fr;
                (void)__atomic_exchange_n(&ep->slot[j].sfd, fd, __ATOMIC_ACQ_REL);
                (void)__atomic_exchange_n(&ep->slot[j].sid, id, __ATOMIC_ACQ_REL);
                (void)__atomic_exchange_n(&ep->slot[j].sev, ev, __ATOMIC_ACQ_REL);
                (void)__atomic_exchange_n(&ep->slot[j].set, et, __ATOMIC_ACQ_REL);
                (void)__atomic_exchange_n(&ep->slot[j].sdata, data, __ATOMIC_ACQ_REL);
                (void)__atomic_exchange_n(&ep->slot[j].sarm, 1, __ATOMIC_ACQ_REL);
                (void)__atomic_exchange_n(&ep->slot[j].sgen, 0, __ATOMIC_ACQ_REL);
                (void)__atomic_exchange_n(&ep->slot[j].used, 1, __ATOMIC_ACQ_REL);
                r = 0;
            }
        }
    } else {
        if (hit == EPOLL_WATCH_MAX) {
            r = ERR(ENOENT);
        } else {
            j = hit;
            if (op == EPOLL_CTL_MOD) {
                (void)__atomic_exchange_n(&ep->slot[j].sev, ev, __ATOMIC_ACQ_REL);
                (void)__atomic_exchange_n(&ep->slot[j].set, et, __ATOMIC_ACQ_REL);
                (void)__atomic_exchange_n(&ep->slot[j].sdata, data, __ATOMIC_ACQ_REL);
                (void)__atomic_exchange_n(&ep->slot[j].sarm, 1, __ATOMIC_ACQ_REL);
            } else {
                (void)__atomic_exchange_n(&ep->slot[j].used, 0, __ATOMIC_ACQ_REL);
            }
            r = 0;
        }
    }
    adaptive_release(&ep->lock);
    if (r == 0) {
        poll_notify();
    }
    return r;
}

uint64_t epoll_wait_user(struct epoll *ep, uint64_t p, uint64_t max, uint64_t zero, uint64_t peek, uint64_t deadline, uint64_t forever)
{
    uint64_t sq;
    uint64_t m;
    uint64_t pid;
    uint64_t pgen;
    uint64_t left;
    uint64_t ws;
    uint64_t st;
    uint64_t i;
    uint64_t cnt;
    uint64_t ret;
    uint64_t j;
    uint64_t got;
    uint64_t u;
    uint64_t fd;
    uint64_t ev;
    uint64_t id0;
    uint64_t f;
    uint64_t e2;
    uint64_t id;
    uint64_t et;
    uint64_t a;
    uint64_t g;
    uint64_t d;
    uint64_t q;
    while (1) {
        sq = poll_seq();
        st = __atomic_load_n(&ep->cur, __ATOMIC_ACQUIRE);
        i = 0;
        cnt = 0;
        ret = 0;
        while (i < EPOLL_WATCH_MAX && cnt < max && ret == 0) {
            j = (st + i) % (EPOLL_WATCH_MAX);
            got = 0;
            adaptive_acquire(&ep->lock);
            u = __atomic_load_n(&ep->slot[j].used, __ATOMIC_ACQUIRE);
            fd = __atomic_load_n(&ep->slot[j].sfd, __ATOMIC_ACQUIRE);
            ev = __atomic_load_n(&ep->slot[j].sev, __ATOMIC_ACQUIRE);
            id0 = __atomic_load_n(&ep->slot[j].sid, __ATOMIC_ACQUIRE);
            adaptive_release(&ep->lock);
            if (u != 0) {
                m = epoll_probe(fd, ev, &pid, &pgen);
                adaptive_acquire(&ep->lock);
                u = __atomic_load_n(&ep->slot[j].used, __ATOMIC_ACQUIRE);
                f = __atomic_load_n(&ep->slot[j].sfd, __ATOMIC_ACQUIRE);
                e2 = __atomic_load_n(&ep->slot[j].sev, __ATOMIC_ACQUIRE);
                id = __atomic_load_n(&ep->slot[j].sid, __ATOMIC_ACQUIRE);
                if (u != 0 && f == fd && e2 == ev && id == id0) {
                    if (id != pid) {
                        (void)__atomic_exchange_n(&ep->slot[j].used, 0, __ATOMIC_ACQ_REL);
                    } else {
                        if (m != 0) {
                            et = __atomic_load_n(&ep->slot[j].set, __ATOMIC_ACQUIRE);
                            a = __atomic_load_n(&ep->slot[j].sarm, __ATOMIC_ACQUIRE);
                            g = __atomic_load_n(&ep->slot[j].sgen, __ATOMIC_ACQUIRE);
                            if (et == 0 || a != 0 || g != pgen) {
                                if (et != 0 && peek == 0) {
                                    (void)__atomic_exchange_n(&ep->slot[j].sarm, 0, __ATOMIC_ACQ_REL);
                                    if (g < pgen) {
                                        (void)__atomic_exchange_n(&ep->slot[j].sgen, pgen, __ATOMIC_ACQ_REL);
                                    }
                                }
                                d = __atomic_load_n(&ep->slot[j].sdata, __ATOMIC_ACQUIRE);
                                got = 1;
                            }
                        }
                    }
                }
                adaptive_release(&ep->lock);
            }
            if (got != 0) {
                if (peek != 0) {
                    cnt = cnt + 1;
                } else {
                    epoll_event_put(m, d);
                    q = p + EPOLL_EVENT_LEN * cnt;
                    left = copy_out_scratch(q, EPOLL_EVENT_LEN);
                    if (left != 0) {
                        ret = ERR(EFAULT);
                        adaptive_acquire(&ep->lock);
                        (void)__atomic_exchange_n(&ep->slot[j].sarm, 1, __ATOMIC_ACQ_REL);
                        adaptive_release(&ep->lock);
                        poll_notify();
                    } else {
                        cnt = cnt + 1;
                        (void)__atomic_exchange_n(&ep->cur, (j + 1) % (EPOLL_WATCH_MAX), __ATOMIC_ACQ_REL);
                    }
                }
            }
            i = i + 1;
        }
        if (cnt != 0) {
            ret = cnt;
        }
        if (ret != 0 || zero != 0) {
            return ret;
        }
        ws = epoll_block(sq, deadline, forever);
        if (ws == SLEEPQ_INTR) {
            ret = ERR(ERESTARTNOHAND);
            return ret;
        }
        if (ws == SLEEPQ_TIMEOUT) {
            return ret;
        }
    }
    return ret;
}
