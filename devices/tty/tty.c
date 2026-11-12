/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The terminal (devices/tty/tty.h): what surrounds the line
 * discipline. The discipline itself, what a byte, a read, a flush and
 * a change of mode do to the queue, is devices/tty/ldisc.c, generated
 * from devices/tty/ldisc.lean and proved against its specification;
 * this file, trusted C, is the lock around it, the sleep and the
 * wake, the signal's sending, VTIME's clock, the output and the
 * ioctls' copies of the settings. The guarantees are
 * devices/INVARIANTS.md's.
 *
 * Input. The device's interrupt thread hands bytes to tty_input one
 * at a time; under the tty lock each byte goes through the
 * discipline: ICRNL, IGNCR and INLCR first; then, with ISIG, the
 * interrupt and quit characters flush the input and signal the
 * foreground group (after the lock is released: proc's lock ranks
 * above the terminal's, concurrency/LOCKORDER); with ICANON the erase and kill characters edit
 * the line being written at the ring's tail, the end-of-file
 * character and a newline complete it (the newline kept, the
 * end-of-file character not, so an empty line completed by it is a
 * zero-length line, which a read answers with 0); without ICANON
 * every byte is readable as it comes. ECHO writes each byte back
 * (control characters as ^X with ECHOCTL, an erase as backspace,
 * space, backspace with ECHOE, a newline as itself, the end-of-file
 * character not at all). A full ring drops the byte. After a byte
 * that makes a read possible the readers are woken: the tty's
 * sequence word is counted up under the sleep queue's lock and the
 * channel woken, after the tty lock is released.
 *
 * Job control is proc's (proc/proc.c, proc_tty_*): a read, a write
 * with TOSTOP and TIOCSPGRP first ask whether the caller may, and a
 * background caller's group is stopped by SIGTTIN or SIGTTOU with the
 * call restarting after; the foreground group and the session words
 * are under proc_lock, read here as one word by the discipline.
 *
 * Reads sleep on the channel in the pipe's shape (files/pipe.c): the
 * waiter reads the sequence word under the tty lock when it finds
 * nothing, drops the lock and sleeps comparing it under the sleep
 * queue's lock, so a wake between the test and the sleep is seen.
 * A canonical read returns up to one completed line, the remainder
 * of a line longer than the buffer staying first in the queue; a
 * raw read returns what is queued, up to the count asked, once at
 * least VMIN bytes (or the count, if fewer) are there. VTIME, in
 * tenths of a second, times a raw read as termios(3) says: with
 * VMIN 0 the read returns as soon as one byte is there, or 0 once
 * VTIME has passed from the call; with VMIN above 0 it waits with
 * no limit for the first byte and then at most VTIME after each
 * byte for the next, returning what has come when the timer runs
 * out. The timer is the wait's own timeout, on the boot CPU's tick
 * count (the clock clock_gettime reads), recomputed after every
 * wake, so a byte, a mode change or a stray wake costs no time.
 *
 * Output goes to the device's output function byte by byte under no
 * lock of the terminal; ONLCR is the console's own (serial_putc
 * sends CR before LF). The lock is held across no sleep and no
 * wake and takes nothing but the console lock under it (the echo). */
#include <stddef.h>
#include "devices/tty/tty.h"
#include "devices/tty/ldisc.h"
#include "devices/tty/ldisc_prims.h"
#include "devices/tty/tty_io_prims.h"
#include "devices/console/console.h"
#include "files/vfs.h"
#include "syscall/syscall.h"
#include "proc/proc.h"
#include "scheduler/sleepq.h"
#include "scheduler/ccb.h"
#include "arch/x86_64/hal/apic.h"
#include "scheduler/pollwait.h"
#include "lib/string.h"

struct tty console_tty;

static struct wchan chan(struct tty *t) { return (struct wchan){ (uint64_t)t, 1 }; }

/* The console: Linux's defaults for a serial console, so a program
 * that asks sees what it would see there. */
void tty_init(void)
{
    struct tty *t = &console_tty;
    memset(t, 0, sizeof *t);
    t->lock = (struct adaptive)ADAPTIVE_INIT(ADAPTIVE_TTY);
    t->putc = NULL;                                  /* the multiplexer: console_write */
    t->tio.c_iflag = ICRNL | IXON;
    t->tio.c_oflag = OPOST | ONLCR;
    t->tio.c_cflag = 0xcbd;                          /* B9600 CS8 CREAD HUPCL CLOCAL */
    t->tio.c_lflag = ISIG | ICANON | ECHO | ECHOE | ECHOK | ECHOCTL | ECHOKE | IEXTEN;
    static const uint8_t cc[NCCS] = { 3, 28, 127, 21, 4, 0, 1, 0, 17, 19, 26, 0, 18, 15, 23, 22, 0, 0, 0 };
    memcpy(t->tio.c_cc, cc, sizeof cc);
}

/* --- Output --------------------------------------------------------- */

static void out(struct tty *t, const char *s, uint64_t n)
{
    if (t->putc != NULL)
        for (uint64_t i = 0; i < n; i++)
            t->putc(s[i]);
    else
        console_write(s, n);
}

/* The discipline's output primitive (devices/tty/ldisc_prims.h): one
 * token, a byte, a rub-out or a control character as ^X. */
void tty_emit(struct tty *t, uint64_t tok)
{
    if (tok < TTY_EMIT_ERASE) {
        char c = (char)tok;
        out(t, &c, 1);
    } else if (tok == TTY_EMIT_ERASE) {
        out(t, "\b \b", 3);
    } else {
        char s[2] = { '^', (char)((tok - TTY_EMIT_CARET) ^ 0x40) };
        out(t, s, 2);
    }
}

/* Counts the sequence word up and wakes: the generated tty_input's
 * primitive too (devices/tty/tty_io_prims.h). */
void tty_wake_readers(struct tty *t)
{
    struct wchan c = chan(t);
    sleepq_acquire(c);
    t->seq++;
    (void)sleepq_wake_locked(c, ~UINT64_C(0));
    sleepq_release(c);
    poll_notify();                      /* a poll or select on the terminal may now be ready */
}

/* --- Input ---------------------------------------------------------- */

/* tty_input, a byte from a device's interrupt thread, is
 * devices/tty/tty_io.c, generated from tty_io.lean: the lock, the
 * discipline's call, the foreground group's word, the release, then
 * the wake and the signal. */

void tty_console_input(uint8_t c)
{
    tty_input(&console_tty, c);
}

/* --- read, write, ioctl --------------------------------------------- */

/* The clock VTIME is kept on: the boot CPU's ticks, one per T. */
static uint64_t now_ticks(void) { return __atomic_load_n(&ccb[0].ticks, __ATOMIC_RELAXED); }

/* VTIME's timer, under the lock, for a raw read with VTIME set: the
 * ticks still to wait, 0 for no limit, with *expired set when it has
 * run out. With VMIN 0 it runs from the call (start); with VMIN above
 * 0 from the last time the queue grew (*seen bytes at *mark), and not
 * at all while the queue is empty. A period is one tick more than
 * VTIME's, the first tick being partly gone (as nanosleep counts). */
static uint64_t vtime_left(struct tty *t, uint64_t vmin, uint64_t vtime, uint64_t start, uint64_t *seen,
                           uint64_t *mark, bool *expired)
{
    uint64_t now = now_ticks();
    uint64_t span = vtime * (TICK_HZ / 10) + 1;
    uint64_t from = start;
    *expired = false;
    if (vmin != 0) {
        if (t->len != *seen) {
            *seen = t->len;
            *mark = now;
        }
        if (t->len == 0)
            return 0;                                /* the first byte: no limit */
        from = *mark;
    }
    if (now - from >= span) {
        *expired = true;
        return 0;
    }
    return span - (now - from);
}

uint64_t tty_read(struct tty *t, struct file *f, void *buf, uint64_t n)
{
    uint64_t r = proc_tty_check(t, SIGTTIN);         /* a background reader is stopped, and restarts */
    if (r != 0)
        return r;
    uint64_t start = now_ticks(), seen = 0, mark = start;
    uint64_t vmin = 0, vtime = 0;
    bool first = true;
    for (;;) {
        adaptive_acquire(&t->lock);
        if (first) {                                 /* a read goes by the VMIN and VTIME of its call, */
            vmin = t->tio.c_cc[VMIN];                /* whatever the settings become while it waits, as */
            vtime = t->tio.c_cc[VTIME];              /* the reference kernel's does; ICANON it reads each */
            first = false;                           /* time (devices/tty/ldisc_latch.lean) */
        }
        bool timed = !(t->tio.c_lflag & ICANON) && vtime != 0;
        bool expired = false;
        uint64_t ticks = timed ? vtime_left(t, vmin, vtime, start, &seen, &mark, &expired) : 0;
        uint64_t ready;
        uint64_t got = tty_ldisc_take(t, buf, n, expired, vmin, vtime, &ready);
        if (ready) {
            adaptive_release(&t->lock);
            return got;
        }
        if (f->flags & O_NONBLOCK) {
            adaptive_release(&t->lock);
            return ERR(EAGAIN);
        }
        uint64_t seq = t->seq;
        adaptive_release(&t->lock);
        if (sleepq_wait(chan(t), &t->seq, seq, ticks, 0) == SLEEPQ_INTR)
            return ERR(ERESTARTSYS);                 /* EINTR, or a restart after the handler (SA_RESTART) */
    }
}

uint64_t tty_poll(struct tty *t)
{
    adaptive_acquire(&t->lock);
    bool readable = tty_ldisc_readable(t) != 0;
    adaptive_release(&t->lock);
    return (readable ? POLLIN : 0) | POLLOUT;
}

uint64_t tty_write(struct tty *t, const void *buf, uint64_t n)
{
    if (t->tio.c_lflag & TOSTOP) {                   /* a background writer is stopped too */
        uint64_t r = proc_tty_check(t, SIGTTOU);
        if (r != 0)
            return r;
    }
    out(t, buf, n);
    return n;
}

uint64_t tty_ioctl_len(uint64_t req)
{
    switch (req) {
    case TCGETS: case TCSETS: case TCSETSW: case TCSETSF: return sizeof(struct ktermios);
    case TIOCGWINSZ: case TIOCSWINSZ: return sizeof(struct kwinsize);
    case TIOCGPGRP: case TIOCSPGRP: case TIOCGSID: case FIONREAD: return 4;
    default: return 0;
    }
}

uint64_t tty_ioctl(struct tty *t, uint64_t req, uint64_t arg, void *buf)
{
    uint64_t r = 0;
    if (req == TIOCGPGRP || req == TIOCSPGRP || req == TIOCGSID || req == TIOCSCTTY || req == TIOCNOTTY)
        return proc_tty_ioctl(t, req, arg, buf);     /* job control: proc's, under its lock */
    if (req == TCSETS || req == TCSETSW || req == TCSETSF || req == TCFLSH) {
        r = proc_tty_check(t, SIGTTOU);              /* a background caller may not change the terminal */
        if (r != 0)
            return r;
    }
    adaptive_acquire(&t->lock);
    switch (req) {
    case TCGETS:
        memcpy(buf, &t->tio, sizeof t->tio);
        break;
    case TCSETSF:
        tty_ldisc_flush(t);
        /* fall through */
    case TCSETS:
    case TCSETSW: {
        struct ktermios nt;
        memcpy(&nt, buf, sizeof nt);
        bool was_canon = (t->tio.c_lflag & ICANON) != 0;
        t->tio = nt;
        tty_ldisc_mode(t, was_canon, (nt.c_lflag & ICANON) != 0);
        break;
    }
    case TIOCGWINSZ:
        memcpy(buf, &t->ws, sizeof t->ws);
        break;
    case TIOCSWINSZ:
        memcpy(&t->ws, buf, sizeof t->ws);
        break;
    case FIONREAD: {
        uint32_t n = (uint32_t)t->len;
        memcpy(buf, &n, sizeof n);
        break;
    }
    case TCFLSH:
        if (arg == 0 || arg == 2)                    /* TCIFLUSH, TCIOFLUSH */
            tty_ldisc_flush(t);
        else if (arg != 1)
            r = ERR(EINVAL);
        break;
    default:
        r = ERR(ENOTTY);
    }
    bool wake = req == TCSETS || req == TCSETSW || req == TCSETSF;
    adaptive_release(&t->lock);
    if (wake)
        tty_wake_readers(t);                         /* new settings may make a waiting read possible, with
                                                      * nothing queued too: VMIN and VTIME set to 0
                                                      * (devices/tty/ldisc_ready.lean, mode_wakes) */
    return r;
}
