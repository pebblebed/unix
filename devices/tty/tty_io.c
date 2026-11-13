/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from devices/tty/tty_io.lean and tty_rw.lean by
 * `lake build tty_io_gen`. Do not edit. The Lean files hold the
 * program, the terminal's entries for a byte from a device's
 * interrupt thread, for a read, for a poll, for an ioctl and for a
 * write, and the proofs (devices/tty/tty_rw.lean, of every CPU doing
 * any): one CPU at a time is between the lock's two calls; a call
 * of the discipline runs undisturbed and leaves the terminal well
 * formed;
 * tty_wake_readers is called only after a call that reported a wake
 * and proc_send_pgrp only with a signal it reported and a foreground
 * group that was not 0 under the lock, both the specification's for
 * the byte (devices/tty/ldisc.lean, `Spec.input`); tty_read returns
 * a count only from a call that answered the read, the answer and
 * the count the specification's for the VMIN and VTIME of its first
 * look (`Spec.take`); tty_poll and tty_ioctl make the discipline's
 * calls under the lock, and new settings are followed by a wake;
 * tty_write takes no lock, its TOSTOP read as tty.c read it.
 * The primitives are trusted (tty_io_prims.h).
 */
#include <stdint.h>
#include "devices/tty/tty.h"
#include "devices/tty/ldisc.h"
#include "devices/tty/tty_io_prims.h"
#include "concurrency/adaptive.h"
#include "files/vfs.h"
#include "scheduler/sleepq.h"
#include "syscall/syscall.h"

void tty_input(struct tty *t, uint8_t c);
uint64_t tty_read(struct tty *t, struct file *f, void *buf, uint64_t n);
uint64_t tty_poll(struct tty *t);
uint64_t tty_ioctl(struct tty *t, uint64_t req, uint64_t arg, void *buf);
uint64_t tty_write(struct tty *t, const void *buf, uint64_t n);

void tty_input(struct tty *t, uint8_t c)
{
    uint64_t wake;
    uint64_t sg;
    uint64_t pg;
    adaptive_acquire(&t->lock);
    wake = tty_ldisc_input(t, c, &sg);
    pg = __atomic_load_n(&t->pgrp, __ATOMIC_ACQUIRE);
    adaptive_release(&t->lock);
    if (wake != 0) {
        tty_wake_readers(t);
    }
    if (sg != 0 && pg != 0) {
        proc_send_pgrp(pg, sg);
    }
}

uint64_t tty_read(struct tty *t, struct file *f, void *buf, uint64_t n)
{
    uint64_t r;
    uint64_t start;
    uint64_t got;
    uint64_t rdo;
    uint64_t w;
    uint64_t seen;
    uint64_t mark;
    uint64_t vmin;
    uint64_t vtime;
    uint64_t first;
    uint64_t expired;
    uint64_t ticks;
    uint64_t canon;
    uint64_t nb;
    uint64_t sq;
    r = proc_tty_check(t, SIGTTIN);
    if (r != 0) {
        return r;
    }
    start = tty_now_ticks();
    seen = 0;
    mark = start;
    vmin = 0;
    vtime = 0;
    first = 1;
    while (1) {
        adaptive_acquire(&t->lock);
        if (first != 0) {
            vmin = t->tio.c_cc[VMIN];
            vtime = t->tio.c_cc[VTIME];
            first = 0;
        }
        expired = 0;
        ticks = 0;
        canon = ((t->tio.c_lflag & ICANON) != 0);
        if (canon == 0 && vtime != 0) {
            ticks = tty_vtime_left(t, vmin, vtime, start, &seen, &mark, &expired);
        }
        got = tty_ldisc_take(t, buf, n, expired, vmin, vtime, &rdo);
        if (rdo != 0) {
            adaptive_release(&t->lock);
            r = got;
            return r;
        }
        nb = ((f->flags & O_NONBLOCK) != 0);
        if (nb != 0) {
            adaptive_release(&t->lock);
            r = ERR(EAGAIN);
            return r;
        }
        sq = t->seq;
        adaptive_release(&t->lock);
        w = tty_wait_readers(t, sq, ticks);
        if (w == SLEEPQ_INTR) {
            r = ERR(ERESTARTSYS);
            return r;
        }
    }
    return r;
}

uint64_t tty_poll(struct tty *t)
{
    uint64_t rd;
    uint64_t ev;
    adaptive_acquire(&t->lock);
    rd = tty_ldisc_readable(t);
    adaptive_release(&t->lock);
    ev = POLLOUT;
    if (rd != 0) {
        ev = POLLIN | POLLOUT;
    }
    return ev;
}

uint64_t tty_ioctl(struct tty *t, uint64_t req, uint64_t arg, void *buf)
{
    uint64_t r;
    uint64_t was;
    uint64_t now;
    r = 0;
    if (req == TIOCGPGRP || req == TIOCSPGRP || req == TIOCGSID || req == TIOCSCTTY || req == TIOCNOTTY) {
        r = proc_tty_ioctl(t, req, arg, buf);
        return r;
    }
    if (req == TCSETS || req == TCSETSW || req == TCSETSF || req == TCFLSH) {
        r = proc_tty_check(t, SIGTTOU);
        if (r != 0) {
            return r;
        }
    }
    adaptive_acquire(&t->lock);
    if (req == TCGETS) {
        tty_get_termios(t, buf);
    } else {
        if (req == TCSETS || req == TCSETSW || req == TCSETSF) {
            if (req == TCSETSF) {
                tty_ldisc_flush(t);
            }
            was = ((t->tio.c_lflag & ICANON) != 0);
            tty_set_termios(t, buf);
            now = ((t->tio.c_lflag & ICANON) != 0);
            tty_ldisc_mode(t, was, now);
        } else {
            if (req == TIOCGWINSZ) {
                tty_get_winsize(t, buf);
            } else {
                if (req == TIOCSWINSZ) {
                    tty_set_winsize(t, buf);
                } else {
                    if (req == FIONREAD) {
                        tty_fionread(t, buf);
                    } else {
                        if (req == TCFLSH) {
                            if (arg == TCIFLUSH || arg == TCIOFLUSH) {
                                tty_ldisc_flush(t);
                            } else {
                                if (arg != TCOFLUSH) {
                                    r = ERR(EINVAL);
                                }
                            }
                        } else {
                            r = ERR(ENOTTY);
                        }
                    }
                }
            }
        }
    }
    adaptive_release(&t->lock);
    if (req == TCSETS || req == TCSETSW || req == TCSETSF) {
        tty_wake_readers(t);
    }
    return r;
}

uint64_t tty_write(struct tty *t, const void *buf, uint64_t n)
{
    uint64_t r;
    uint64_t stop;
    stop = ((t->tio.c_lflag & TOSTOP) != 0);
    if (stop != 0) {
        r = proc_tty_check(t, SIGTTOU);
        if (r != 0) {
            return r;
        }
    }
    tty_out(t, buf, n);
    r = n;
    return r;
}
