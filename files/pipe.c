/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/pipe2.lean by `lake build pipe2_gen`. Do not edit.
 * The Lean files hold the pipe's operations, the proofs (pipe2_lock:
 * pipe_mutex, call_mutex; pipe2_safe: touch_live, counts_exact,
 * free_alone, lock_outlives; pipe2_bytes: ring_clean, write_bytes,
 * peek_bytes, peek_takes_nothing, commit_bytes, efault_keeps,
 * read_bytes, hist_stable, write_atomic; pipe2_wakeup:
 * no_lost_wakeup_reader, _writer and _fault, oweR_paid, oweW_paid,
 * eof_exact, epipe_exact, poll_read, poll_write; pipe2_bound:
 * section_bounded; pipe2_tso: the same under x86-TSO) and the printer
 * that produced this text. The locks are the adaptive lock through its
 * specification (concurrency/adaptive_spec.lean); the wait, the wake,
 * the signal and the free are files/pipe_prims.h's and
 * files/pipe_alloc.c's, which also makes a pipe and its two open files,
 * trusted.
 */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "files/pipe_prims.h"
#include "syscall/syscall.h"

uint64_t pipe_peek(struct pipe *p, void *buf, uint64_t off, uint64_t k, uint64_t want, uint64_t first, uint64_t nb, uint64_t *endp);
void pipe_commit(struct pipe *p, uint64_t m);
uint64_t pipe_read(struct pipe *p, void *buf, uint64_t n, uint64_t nb);
uint64_t pipe_write(struct pipe *p, const void *buf, uint64_t n, uint64_t nb, uint64_t cm);
uint64_t pipe_write_fault(struct pipe *p, uint64_t n, uint64_t nb, uint64_t cm);
void pipe_end_release(struct pipe *p, uint64_t rdr);
uint64_t pipe_read_poll(struct pipe *p);
uint64_t pipe_write_poll(struct pipe *p);

uint64_t pipe_peek(struct pipe *p, void *buf, uint64_t off, uint64_t k, uint64_t want, uint64_t first, uint64_t nb, uint64_t *endp)
{
    uint64_t ws;
    uint64_t end;
    uint64_t rc;
    uint64_t rh;
    uint64_t pz;
    uint64_t got;
    uint64_t hd;
    uint64_t i;
    uint8_t c;
    uint64_t r;
    uint64_t wr;
    uint64_t sq;
    while (1) {
        adaptive_acquire(&p->lock);
        rc = p->rcnt;
        if (rc != 0) {
            rh = p->rhead;
            pz = p->rlen[rh];
            if (want < pz) {
                pz = want;
            }
            got = pz - off;
            if (k < got) {
                got = k;
            }
            hd = p->head;
            i = 0;
            while (i < got) {
                c = p->ring[(hd + off + i) % (PIPE_SIZE)];
                ((uint8_t *)buf)[i] = c;
                i = i + 1;
            }
            end = 0;
            if (off + got == pz) {
                end = 1;
            }
            adaptive_release(&p->lock);
            r = got;
            *endp = end; return r;
        }
        end = 0;
        wr = p->writers;
        if (wr == 0 || first == 0) {
            adaptive_release(&p->lock);
            r = 0;
            *endp = end; return r;
        }
        if (nb != 0) {
            adaptive_release(&p->lock);
            r = ERR(EAGAIN);
            *endp = end; return r;
        }
        sq = __atomic_load_n(&p->rseq, __ATOMIC_ACQUIRE);
        adaptive_release(&p->lock);
        adaptive_release(&p->call);
        ws = sleepq_wait(pipe_rchan(p), &p->rseq, sq, 0, 0);
        adaptive_acquire(&p->call);
        if (ws == SLEEPQ_INTR) {
            r = ERR(ERESTARTSYS);
            *endp = end; return r;
        }
    }
    *endp = end; return r;
}

void pipe_commit(struct pipe *p, uint64_t m)
{
    uint64_t rh;
    uint64_t rl;
    uint64_t hd;
    uint64_t ln;
    uint64_t rc;
    adaptive_acquire(&p->lock);
    rh = p->rhead;
    rl = p->rlen[rh];
    hd = p->head;
    ln = p->len;
    p->head = (hd + m) % (PIPE_SIZE);
    p->len = ln - m;
    p->rlen[rh] = rl - m;
    if (rl == m) {
        rc = p->rcnt;
        p->rhead = (rh + 1) % (PIPE_RECS);
        p->rcnt = rc - 1;
    }
    adaptive_release(&p->lock);
    pipe_wake(pipe_wchan(p), &p->wseq);
}

uint64_t pipe_read(struct pipe *p, void *buf, uint64_t n, uint64_t nb)
{
    uint64_t ws;
    uint64_t r;
    uint64_t got;
    uint64_t rc;
    uint64_t rc0;
    uint64_t rh;
    uint64_t rl;
    uint64_t t;
    uint64_t hd;
    uint64_t ln;
    uint64_t i;
    uint8_t c;
    uint64_t wr;
    uint64_t sq;
    if (n == 0) {
        r = 0;
        return r;
    }
    while (1) {
        adaptive_acquire(&p->lock);
        got = 0;
        rc = p->rcnt;
        rc0 = rc;
        while (got < n && rc != 0) {
            rh = p->rhead;
            rl = p->rlen[rh];
            t = rl;
            if (n - got < t) {
                t = n - got;
            }
            hd = p->head;
            ln = p->len;
            i = 0;
            while (i < t) {
                c = p->ring[(hd + i) % (PIPE_SIZE)];
                ((uint8_t *)buf)[got + i] = c;
                i = i + 1;
            }
            p->head = (hd + t) % (PIPE_SIZE);
            p->len = ln - t;
            p->rlen[rh] = rl - t;
            if (rl == t) {
                p->rhead = (rh + 1) % (PIPE_RECS);
                p->rcnt = rc - 1;
                rc = rc - 1;
            }
            got = got + t;
        }
        if (rc0 != 0) {
            adaptive_release(&p->lock);
            pipe_wake(pipe_wchan(p), &p->wseq);
            if (got != 0) {
                r = got;
                return r;
            }
        } else {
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
    }
    return r;
}

uint64_t pipe_write(struct pipe *p, const void *buf, uint64_t n, uint64_t nb, uint64_t cm)
{
    uint64_t ws;
    uint64_t done;
    uint64_t rd;
    uint64_t r;
    uint64_t ln;
    uint64_t room;
    uint64_t need;
    uint64_t rc;
    uint64_t mg;
    uint64_t rh;
    uint64_t lt;
    uint64_t lf;
    uint64_t sq;
    uint64_t k;
    uint64_t hd;
    uint64_t i;
    uint8_t c;
    uint64_t rl;
    uint64_t ns;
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
        rc = p->rcnt;
        mg = 0;
        if (n < PIPE_BUF && rc != 0) {
            rh = p->rhead;
            lt = (rh + rc - 1) % (PIPE_RECS);
            lf = p->rfill[lt];
            if (lf + n < PIPE_BUF + 1) {
                mg = 1;
            }
        }
        if (room < need || (mg == 0 && rc == PIPE_RECS)) {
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
            if (cm != 0) {
                adaptive_release(&p->call);
            }
            ws = sleepq_wait(pipe_wchan(p), &p->wseq, sq, 0, 0);
            if (cm != 0) {
                adaptive_acquire(&p->call);
            }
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
            if (mg != 0) {
                rl = p->rlen[lt];
                p->rlen[lt] = rl + k;
                p->rfill[lt] = lf + k;
            } else {
                rh = p->rhead;
                ns = (rh + rc) % (PIPE_RECS);
                p->rlen[ns] = k;
                p->rfill[ns] = k;
                p->rcnt = rc + 1;
            }
            done = done + k;
            adaptive_release(&p->lock);
            pipe_wake(pipe_rchan(p), &p->rseq);
        }
    }
    r = done;
    return r;
}

uint64_t pipe_write_fault(struct pipe *p, uint64_t n, uint64_t nb, uint64_t cm)
{
    uint64_t ws;
    uint64_t rd;
    uint64_t r;
    uint64_t rc;
    uint64_t mg;
    uint64_t rh;
    uint64_t lt;
    uint64_t lf;
    uint64_t ns;
    uint64_t sq;
    while (1) {
        adaptive_acquire(&p->lock);
        rd = p->readers;
        if (rd == 0) {
            adaptive_release(&p->lock);
            pipe_sigpipe();
            r = ERR(EPIPE);
            return r;
        }
        rc = p->rcnt;
        mg = 0;
        if (n < PIPE_BUF && rc != 0) {
            rh = p->rhead;
            lt = (rh + rc - 1) % (PIPE_RECS);
            lf = p->rfill[lt];
            if (lf + n < PIPE_BUF + 1) {
                mg = 1;
            }
        }
        if (mg != 0) {
            adaptive_release(&p->lock);
            r = ERR(EFAULT);
            return r;
        }
        if (rc < PIPE_RECS) {
            rh = p->rhead;
            ns = (rh + rc) % (PIPE_RECS);
            p->rlen[ns] = 0;
            p->rfill[ns] = 0;
            p->rcnt = rc + 1;
            adaptive_release(&p->lock);
            pipe_wake(pipe_rchan(p), &p->rseq);
            r = ERR(EFAULT);
            return r;
        }
        if (nb != 0) {
            adaptive_release(&p->lock);
            r = ERR(EAGAIN);
            return r;
        }
        sq = __atomic_load_n(&p->wseq, __ATOMIC_ACQUIRE);
        adaptive_release(&p->lock);
        if (cm != 0) {
            adaptive_release(&p->call);
        }
        ws = sleepq_wait(pipe_wchan(p), &p->wseq, sq, 0, 0);
        if (cm != 0) {
            adaptive_acquire(&p->call);
        }
        if (ws == SLEEPQ_INTR) {
            r = ERR(ERESTARTSYS);
            return r;
        }
    }
    return r;
}

void pipe_end_release(struct pipe *p, uint64_t rdr)
{
    uint64_t e;
    uint64_t o;
    adaptive_acquire(&p->lock);
    if (rdr != 0) {
        e = p->readers;
        p->readers = e - 1;
    } else {
        e = p->writers;
        p->writers = e - 1;
    }
    adaptive_release(&p->lock);
    if (rdr != 0) {
        pipe_wake(pipe_wchan(p), &p->wseq);
    } else {
        pipe_wake(pipe_rchan(p), &p->rseq);
    }
    o = __atomic_fetch_add(&p->closed, 1, __ATOMIC_ACQ_REL);
    if (o == 1) {
        pipe_free(p);
    }
}

uint64_t pipe_read_poll(struct pipe *p)
{
    uint64_t rc;
    uint64_t wr;
    uint64_t ev;
    adaptive_acquire(&p->lock);
    rc = p->rcnt;
    wr = p->writers;
    adaptive_release(&p->lock);
    ev = 0;
    if (rc != 0) {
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
    uint64_t rc;
    uint64_t rd;
    uint64_t ev;
    adaptive_acquire(&p->lock);
    ln = p->len;
    rc = p->rcnt;
    rd = p->readers;
    adaptive_release(&p->lock);
    ev = 0;
    if (ln < PIPE_SIZE && rc < PIPE_RECS) {
        ev = ev + POLLOUT;
    }
    if (rd == 0) {
        ev = ev + POLLERR;
    }
    return ev;
}
