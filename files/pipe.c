/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/pipe.lean by `lake build pipe_gen`. Do not edit.
 * The Lean files hold the pipe's operations, the proofs (pipe_lock:
 * pipe_mutex; pipe_safe: touch_live, counts_exact, free_alone;
 * pipe_bytes: read_bytes, write_bytes, write_atomic; pipe_wakeup:
 * no_lost_wakeup_reader and _writer, eof_exact, epipe_exact,
 * poll_read, poll_write; pipe_tso: the same under x86-TSO) and the
 * printer that produced this text. The lock is the adaptive lock
 * through its specification (concurrency/adaptive_spec.lean); the
 * wait, the wake, the signal and the free are files/pipe_prims.h's
 * and files/pipe_alloc.c's, which also makes a pipe and its two open
 * files, trusted.
 */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "files/pipe_prims.h"
#include "syscall/syscall.h"

uint64_t pipe_read(struct pipe *p, void *buf, uint64_t n, uint64_t nb);
uint64_t pipe_write(struct pipe *p, const void *buf, uint64_t n, uint64_t nb);
void pipe_end_release(struct pipe *p, uint64_t rdr);
uint64_t pipe_read_poll(struct pipe *p);
uint64_t pipe_write_poll(struct pipe *p);

uint64_t pipe_read(struct pipe *p, void *buf, uint64_t n, uint64_t nb)
{
    uint64_t ws;
    uint64_t ln;
    uint64_t got;
    uint64_t hd;
    uint64_t i;
    uint8_t c;
    uint64_t r;
    uint64_t wr;
    uint64_t sq;
    while (1) {
        adaptive_acquire(&p->lock);
        ln = p->len;
        if (ln != 0) {
            got = n;
            if (ln < n) {
                got = ln;
            }
            hd = p->head;
            i = 0;
            while (i < got) {
                c = p->ring[(hd + i) % (PIPE_SIZE)];
                ((uint8_t *)buf)[i] = c;
                i = i + 1;
            }
            p->head = (hd + got) % (PIPE_SIZE);
            p->len = ln - got;
            adaptive_release(&p->lock);
            pipe_wake(pipe_wchan(p), &p->wseq);
            r = got;
            return r;
        }
        wr = p->writers;
        if (wr == 0) {
            adaptive_release(&p->lock);
            r = 0;
            return r;
        }
        if (nb != 0) {
            adaptive_release(&p->lock);
            r = ERR(EAGAIN);
            return r;
        }
        sq = __atomic_load_n(&p->rseq, __ATOMIC_ACQUIRE);
        adaptive_release(&p->lock);
        ws = sleepq_wait(pipe_rchan(p), &p->rseq, sq, 0, 0);
        if (ws == SLEEPQ_INTR) {
            r = ERR(ERESTARTSYS);
            return r;
        }
    }
    return r;
}

uint64_t pipe_write(struct pipe *p, const void *buf, uint64_t n, uint64_t nb)
{
    uint64_t ws;
    uint64_t done;
    uint64_t rd;
    uint64_t r;
    uint64_t ln;
    uint64_t room;
    uint64_t need;
    uint64_t sq;
    uint64_t k;
    uint64_t hd;
    uint64_t i;
    uint8_t c;
    done = 0;
    while (done < n) {
        adaptive_acquire(&p->lock);
        rd = p->readers;
        if (rd == 0) {
            adaptive_release(&p->lock);
            if (done != 0) {
                r = done;
                return r;
            }
            pipe_sigpipe();
            r = ERR(EPIPE);
            return r;
        }
        ln = p->len;
        room = PIPE_SIZE - ln;
        need = 1;
        if (n < PIPE_BUF + 1) {
            need = n;
        }
        if (room < need) {
            if (nb != 0) {
                adaptive_release(&p->lock);
                if (done != 0) {
                    r = done;
                } else {
                    r = ERR(EAGAIN);
                }
                return r;
            }
            sq = __atomic_load_n(&p->wseq, __ATOMIC_ACQUIRE);
            adaptive_release(&p->lock);
            ws = sleepq_wait(pipe_wchan(p), &p->wseq, sq, 0, 0);
            if (ws == SLEEPQ_INTR) {
                if (done != 0) {
                    r = done;
                } else {
                    r = ERR(ERESTARTSYS);
                }
                return r;
            }
        } else {
            k = n - done;
            if (room < k) {
                k = room;
            }
            hd = p->head;
            i = 0;
            while (i < k) {
                c = ((const uint8_t *)buf)[done + i];
                p->ring[(hd + ln + i) % (PIPE_SIZE)] = c;
                i = i + 1;
            }
            p->len = ln + k;
            done = done + k;
            adaptive_release(&p->lock);
            pipe_wake(pipe_rchan(p), &p->rseq);
        }
    }
    r = done;
    return r;
}

void pipe_end_release(struct pipe *p, uint64_t rdr)
{
    uint64_t e;
    uint64_t rd;
    uint64_t wr;
    uint64_t pn;
    uint64_t last;
    adaptive_acquire(&p->lock);
    if (rdr != 0) {
        e = p->readers;
        p->readers = e - 1;
    } else {
        e = p->writers;
        p->writers = e - 1;
    }
    rd = p->readers;
    wr = p->writers;
    pn = p->pins;
    last = 0;
    if (rd == 0 && wr == 0 && pn == 0) {
        last = 1;
    } else {
        p->pins = pn + 1;
    }
    adaptive_release(&p->lock);
    if (last == 0) {
        if (rdr != 0) {
            pipe_wake(pipe_wchan(p), &p->wseq);
        } else {
            pipe_wake(pipe_rchan(p), &p->rseq);
        }
        adaptive_acquire(&p->lock);
        pn = p->pins;
        p->pins = pn - 1;
        rd = p->readers;
        wr = p->writers;
        if (rd == 0 && wr == 0 && pn == 1) {
            last = 1;
        }
        adaptive_release(&p->lock);
    }
    if (last != 0) {
        pipe_free(p);
    }
}

uint64_t pipe_read_poll(struct pipe *p)
{
    uint64_t ln;
    uint64_t wr;
    uint64_t ev;
    adaptive_acquire(&p->lock);
    ln = p->len;
    wr = p->writers;
    adaptive_release(&p->lock);
    ev = 0;
    if (ln != 0) {
        ev = ev + POLLIN;
    }
    if (wr == 0) {
        ev = ev + POLLHUP;
    }
    return ev;
}

uint64_t pipe_write_poll(struct pipe *p)
{
    uint64_t ln;
    uint64_t rd;
    uint64_t ev;
    adaptive_acquire(&p->lock);
    ln = p->len;
    rd = p->readers;
    adaptive_release(&p->lock);
    ev = 0;
    if (ln < PIPE_SIZE) {
        ev = ev + POLLOUT;
    }
    if (rd == 0) {
        ev = ev + POLLERR;
    }
    return ev;
}
