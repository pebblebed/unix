/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The terminal: the line discipline (devices/tty/tty.h). Trusted C;
 * the guarantees are devices/INVARIANTS.md's.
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

static void echo_byte(struct tty *t, uint8_t c)
{
    if (c == '\n' || c == '\t' || c >= 0x20) {
        if (c == 0x7f && (t->tio.c_lflag & ECHOCTL)) {
            out(t, "^?", 2);
            return;
        }
        out(t, (const char *)&c, 1);
    } else if (t->tio.c_lflag & ECHOCTL) {
        char s[2] = { '^', (char)(c + '@') };
        out(t, s, 2);
    } else {
        out(t, (const char *)&c, 1);
    }
}

/* --- The ring ------------------------------------------------------- */

static uint8_t at(struct tty *t, uint64_t i) { return t->in[(t->head + i) % TTY_INPUT]; }

static bool push(struct tty *t, uint8_t c)
{
    if (t->len == TTY_INPUT)
        return false;
    t->in[(t->head + t->len) % TTY_INPUT] = c;
    t->len++;
    return true;
}

static void drop_tail(struct tty *t)
{
    t->len--;
    t->edit--;
}

/* Complete the line being edited: its length (0 for an empty line
 * ended by the end-of-file character) joins the queue. */
static bool complete_line(struct tty *t)
{
    if (t->nlines == TTY_LINES)
        return false;
    t->line_len[(t->line_head + t->nlines) % TTY_LINES] = (uint16_t)t->edit;
    t->nlines++;
    t->edit = 0;
    return true;
}

static void flush_input(struct tty *t)
{
    t->head = 0;
    t->len = 0;
    t->edit = 0;
    t->line_head = 0;
    t->nlines = 0;
}

static void wake_readers(struct tty *t)
{
    struct wchan c = chan(t);
    sleepq_acquire(c);
    t->seq++;
    (void)sleepq_wake_locked(c, ~UINT64_C(0));
    sleepq_release(c);
    poll_notify();                      /* a poll or select on the terminal may now be ready */
}

/* --- Input ---------------------------------------------------------- */

/* One byte through the discipline, under the lock: true when a read
 * may now proceed; *sig the signal for the foreground group, 0 none,
 * sent by the caller after the release. */
static bool input_locked(struct tty *t, uint8_t c, uint64_t *sig)
{
    uint32_t ifl = t->tio.c_iflag, lfl = t->tio.c_lflag;
    const uint8_t *cc = t->tio.c_cc;
    if (c == '\r') {
        if (ifl & IGNCR)
            return false;
        if (ifl & ICRNL)
            c = '\n';
    } else if (c == '\n' && (ifl & INLCR)) {
        c = '\r';
    }
    if ((lfl & ISIG) && (c == cc[VINTR] || c == cc[VQUIT] || c == cc[VSUSP]) && c != 0) {
        *sig = c == cc[VINTR] ? SIGINT : c == cc[VQUIT] ? SIGQUIT : SIGTSTP;
        if (!(lfl & NOFLSH))
            flush_input(t);
        if (lfl & ECHO)
            echo_byte(t, c);
        return false;
    }
    if (lfl & ICANON) {
        if (c == cc[VERASE] && c != 0) {
            if (t->edit > 0) {
                uint8_t last = at(t, t->len - 1);
                drop_tail(t);
                if (lfl & ECHO) {
                    if (lfl & ECHOE) {
                        out(t, "\b \b", 3);
                        if (last < 0x20 && (lfl & ECHOCTL))
                            out(t, "\b \b", 3);     /* the ^ of a ^X */
                    } else {
                        echo_byte(t, c);
                    }
                }
            }
            return false;
        }
        if (c == cc[VKILL] && c != 0) {
            while (t->edit > 0) {
                uint8_t last = at(t, t->len - 1);
                drop_tail(t);
                if ((lfl & ECHO) && (lfl & ECHOKE)) {
                    out(t, "\b \b", 3);
                    if (last < 0x20 && (lfl & ECHOCTL))
                        out(t, "\b \b", 3);
                }
            }
            if ((lfl & ECHO) && !(lfl & ECHOKE)) {
                echo_byte(t, c);
                if (lfl & ECHOK)
                    out(t, "\n", 1);
            }
            return false;
        }
        if (c == cc[VEOF] && c != 0)
            return complete_line(t);                 /* not queued, not echoed */
        if (c == '\n' || (c == cc[VEOL] && c != 0)) {
            if (!push(t, c))
                return false;
            t->edit++;
            if (lfl & (ECHO | ECHONL))
                out(t, "\n", 1);
            return complete_line(t);
        }
        if (!push(t, c))
            return false;
        t->edit++;
        if (lfl & ECHO)
            echo_byte(t, c);
        return false;
    }
    if (!push(t, c))
        return false;
    if (lfl & ECHO)
        echo_byte(t, c);
    return true;
}

void tty_input(struct tty *t, uint8_t c)
{
    uint64_t sig = 0;
    adaptive_acquire(&t->lock);
    bool wake = input_locked(t, c, &sig);
    uint64_t pgrp = __atomic_load_n(&t->pgrp, __ATOMIC_ACQUIRE);
    adaptive_release(&t->lock);
    if (wake)
        wake_readers(t);
    if (sig != 0 && pgrp != 0)
        proc_send_pgrp(pgrp, sig);
}

void tty_console_input(uint8_t c)
{
    tty_input(&console_tty, c);
}

/* --- read, write, ioctl --------------------------------------------- */

/* Under the lock: copy up to n bytes a read may take, or 0 with
 * *ready false when it must wait. Raw, expired says VTIME's timer
 * has run out: what is queued is taken even if short of VMIN, and
 * an empty queue answers 0. */
static uint64_t take(struct tty *t, uint8_t *buf, uint64_t n, bool expired, bool *ready)
{
    *ready = true;
    if (t->tio.c_lflag & ICANON) {
        if (t->nlines == 0) {
            *ready = false;
            return 0;
        }
        uint16_t *L = &t->line_len[t->line_head % TTY_LINES];
        uint64_t got = n < *L ? n : *L;
        for (uint64_t i = 0; i < got; i++)
            buf[i] = at(t, i);
        t->head = (t->head + got) % TTY_INPUT;
        t->len -= got;
        if (got == *L) {                             /* the line is done (0: an end of file) */
            t->line_head = (t->line_head + 1) % TTY_LINES;
            t->nlines--;
        } else {
            *L = (uint16_t)(*L - got);               /* the rest stays first */
        }
        return got;
    }
    uint64_t avail = t->len;
    uint64_t min = t->tio.c_cc[VMIN] < n ? t->tio.c_cc[VMIN] : n;
    bool enough = avail > 0 && (avail >= min || expired);
    if (!enough) {
        if (min == 0 && (t->tio.c_cc[VTIME] == 0 || expired))
            return 0;                                /* nothing to wait for, or no more time */
        *ready = false;
        return 0;
    }
    uint64_t got = n < avail ? n : avail;
    for (uint64_t i = 0; i < got; i++)
        buf[i] = at(t, i);
    t->head = (t->head + got) % TTY_INPUT;
    t->len -= got;
    t->edit = t->len;                                /* raw: everything is the tail */
    return got;
}

/* The clock VTIME is kept on: the boot CPU's ticks, one per T. */
static uint64_t now_ticks(void) { return __atomic_load_n(&ccb[0].ticks, __ATOMIC_RELAXED); }

/* VTIME's timer, under the lock, for a raw read with VTIME set: the
 * ticks still to wait, 0 for no limit, with *expired set when it has
 * run out. With VMIN 0 it runs from the call (start); with VMIN above
 * 0 from the last time the queue grew (*seen bytes at *mark), and not
 * at all while the queue is empty. A period is one tick more than
 * VTIME's, the first tick being partly gone (as nanosleep counts). */
static uint64_t vtime_left(struct tty *t, uint64_t start, uint64_t *seen, uint64_t *mark, bool *expired)
{
    uint64_t now = now_ticks();
    uint64_t span = (uint64_t)t->tio.c_cc[VTIME] * (TICK_HZ / 10) + 1;
    uint64_t from = start;
    *expired = false;
    if (t->tio.c_cc[VMIN] != 0) {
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
    for (;;) {
        adaptive_acquire(&t->lock);
        bool timed = !(t->tio.c_lflag & ICANON) && t->tio.c_cc[VTIME] != 0;
        bool expired = false;
        uint64_t ticks = timed ? vtime_left(t, start, &seen, &mark, &expired) : 0;
        bool ready;
        uint64_t got = take(t, buf, n, expired, &ready);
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
    bool readable = (t->tio.c_lflag & ICANON) ? t->nlines > 0
                                              : t->len >= t->tio.c_cc[VMIN] && t->len > 0;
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
        flush_input(t);
        /* fall through */
    case TCSETS:
    case TCSETSW: {
        struct ktermios nt;
        memcpy(&nt, buf, sizeof nt);
        bool was_canon = (t->tio.c_lflag & ICANON) != 0;
        t->tio = nt;
        if (was_canon && !(nt.c_lflag & ICANON)) {   /* the lines and the edited tail become bytes */
            t->nlines = 0;
            t->line_head = 0;
            t->edit = t->len;
        } else if (!was_canon && (nt.c_lflag & ICANON)) {
            t->edit = t->len;                        /* the bytes are one line being edited */
        }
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
            flush_input(t);
        else if (arg != 1)
            r = ERR(EINVAL);
        break;
    default:
        r = ERR(ENOTTY);
    }
    bool wake = (req == TCSETS || req == TCSETSW || req == TCSETSF) && t->len > 0;
    adaptive_release(&t->lock);
    if (wake)
        wake_readers(t);                             /* a mode change may make a waiting read possible */
    return r;
}
