/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from devices/tty/ldisc.lean by `lake build ldisc_gen`.
 * Do not edit. The Lean files hold the line discipline's program and
 * its specification, a pure function on lists (ldisc.lean), the
 * proofs that each function here, run alone from a well-formed
 * terminal, ends with memory holding exactly the specification's
 * state, results and echo, in a bounded number of instructions and
 * with every index inside its array (ldisc_ring, ldisc_input,
 * ldisc_take), and the printer that produced this text. The callers
 * hold the terminal's lock (devices/tty/tty.c, trusted); tty_emit is
 * trusted (ldisc_prims.h).
 */
#include <stdint.h>
#include "devices/tty/tty.h"
#include "devices/tty/ldisc.h"
#include "devices/tty/ldisc_prims.h"
#include "syscall/syscall.h"

uint64_t tty_ldisc_input(struct tty *t, uint64_t c, uint64_t *sig);
uint64_t tty_ldisc_take(struct tty *t, uint8_t *buf, uint64_t n, uint64_t expired, uint64_t *ready);
void tty_ldisc_flush(struct tty *t);
void tty_ldisc_mode(struct tty *t, uint64_t was, uint64_t now);
uint64_t tty_ldisc_readable(struct tty *t);

uint64_t tty_ldisc_input(struct tty *t, uint64_t c, uint64_t *sig)
{
    uint64_t igncr;
    uint64_t icrnl;
    uint64_t inlcr;
    uint64_t isig;
    uint64_t icanon;
    uint64_t echo;
    uint64_t echoe;
    uint64_t echok;
    uint64_t echonl;
    uint64_t noflsh;
    uint64_t echoctl;
    uint64_t echoke;
    uint64_t vintr;
    uint64_t vquit;
    uint64_t verase;
    uint64_t vkill;
    uint64_t veof;
    uint64_t vsusp;
    uint64_t veol;
    uint64_t wake;
    uint64_t eb;
    uint64_t nlo;
    uint64_t go;
    uint64_t ed;
    uint64_t hd;
    uint64_t ln;
    uint64_t last;
    uint64_t ob;
    uint64_t nn;
    uint64_t lhh;
    uint64_t isnl;
    uint64_t pushed;
    uint64_t caret;
    igncr = ((t->tio.c_iflag & IGNCR) != 0);
    icrnl = ((t->tio.c_iflag & ICRNL) != 0);
    inlcr = ((t->tio.c_iflag & INLCR) != 0);
    isig = ((t->tio.c_lflag & ISIG) != 0);
    icanon = ((t->tio.c_lflag & ICANON) != 0);
    echo = ((t->tio.c_lflag & ECHO) != 0);
    echoe = ((t->tio.c_lflag & ECHOE) != 0);
    echok = ((t->tio.c_lflag & ECHOK) != 0);
    echonl = ((t->tio.c_lflag & ECHONL) != 0);
    noflsh = ((t->tio.c_lflag & NOFLSH) != 0);
    echoctl = ((t->tio.c_lflag & ECHOCTL) != 0);
    echoke = ((t->tio.c_lflag & ECHOKE) != 0);
    vintr = t->tio.c_cc[VINTR];
    vquit = t->tio.c_cc[VQUIT];
    verase = t->tio.c_cc[VERASE];
    vkill = t->tio.c_cc[VKILL];
    veof = t->tio.c_cc[VEOF];
    vsusp = t->tio.c_cc[VSUSP];
    veol = t->tio.c_cc[VEOL];
    *sig = 0;
    wake = 0;
    eb = 0;
    nlo = 0;
    go = 1;
    if (c == 13) {
        if (igncr != 0) {
            go = 0;
        } else {
            if (icrnl != 0) {
                c = 10;
            }
        }
    } else {
        if (c == 10 && inlcr != 0) {
            c = 13;
        }
    }
    if (go != 0) {
        if (isig != 0 && c != 0 && (c == vintr || c == vquit || c == vsusp)) {
            if (c == vintr) {
                *sig = SIGINT;
            } else {
                if (c == vquit) {
                    *sig = SIGQUIT;
                } else {
                    *sig = SIGTSTP;
                }
            }
            if (noflsh == 0) {
                t->head = 0;
                t->len = 0;
                t->edit = 0;
                t->line_head = 0;
                t->nlines = 0;
            }
            if (echo != 0) {
                eb = 1;
            }
        } else {
            if (icanon != 0) {
                if (c == verase && c != 0) {
                    ed = t->edit;
                    if (ed != 0) {
                        hd = t->head;
                        ln = t->len;
                        last = t->in[(hd + ln - 1) % (TTY_INPUT)];
                        t->len = ln - 1;
                        t->edit = ed - 1;
                        if (echo != 0) {
                            if (echoe != 0) {
                                ob = TTY_EMIT_ERASE;
                                tty_emit(t, ob);
                                if (last < 32 && echoctl != 0) {
                                    ob = TTY_EMIT_ERASE;
                                    tty_emit(t, ob);
                                }
                            } else {
                                eb = 1;
                            }
                        }
                    }
                } else {
                    if (c == vkill && c != 0) {
                        ed = t->edit;
                        while (ed != 0) {
                            hd = t->head;
                            ln = t->len;
                            last = t->in[(hd + ln - 1) % (TTY_INPUT)];
                            t->len = ln - 1;
                            t->edit = ed - 1;
                            ed = ed - 1;
                            if (echo != 0 && echoke != 0) {
                                ob = TTY_EMIT_ERASE;
                                tty_emit(t, ob);
                                if (last < 32 && echoctl != 0) {
                                    ob = TTY_EMIT_ERASE;
                                    tty_emit(t, ob);
                                }
                            }
                        }
                        if (echo != 0 && echoke == 0) {
                            eb = 1;
                            if (echok != 0) {
                                nlo = 1;
                            }
                        }
                    } else {
                        if (c == veof && c != 0) {
                            nn = t->nlines;
                            if (nn == TTY_LINES) {
                            } else {
                                lhh = t->line_head;
                                ed = t->edit;
                                t->line_len[(lhh + nn) % (TTY_LINES)] = ed;
                                t->nlines = nn + 1;
                                t->edit = 0;
                                wake = 1;
                            }
                        } else {
                            isnl = 0;
                            if (c == 10) {
                                isnl = 1;
                            } else {
                                if (c == veol && c != 0) {
                                    isnl = 1;
                                }
                            }
                            if (isnl != 0) {
                                ln = t->len;
                                if (ln == TTY_INPUT) {
                                    pushed = 0;
                                } else {
                                    hd = t->head;
                                    t->in[(hd + ln) % (TTY_INPUT)] = c;
                                    t->len = ln + 1;
                                    pushed = 1;
                                }
                                if (pushed != 0) {
                                    ed = t->edit;
                                    t->edit = ed + 1;
                                    if (echo != 0 || echonl != 0) {
                                        ob = 10;
                                        tty_emit(t, ob);
                                    }
                                    nn = t->nlines;
                                    if (nn == TTY_LINES) {
                                    } else {
                                        lhh = t->line_head;
                                        ed = t->edit;
                                        t->line_len[(lhh + nn) % (TTY_LINES)] = ed;
                                        t->nlines = nn + 1;
                                        t->edit = 0;
                                        wake = 1;
                                    }
                                }
                            } else {
                                ln = t->len;
                                if (ln == TTY_INPUT) {
                                    pushed = 0;
                                } else {
                                    hd = t->head;
                                    t->in[(hd + ln) % (TTY_INPUT)] = c;
                                    t->len = ln + 1;
                                    pushed = 1;
                                }
                                if (pushed != 0) {
                                    ed = t->edit;
                                    t->edit = ed + 1;
                                    if (echo != 0) {
                                        eb = 1;
                                    }
                                }
                            }
                        }
                    }
                }
            } else {
                ln = t->len;
                if (ln == TTY_INPUT) {
                    pushed = 0;
                } else {
                    hd = t->head;
                    t->in[(hd + ln) % (TTY_INPUT)] = c;
                    t->len = ln + 1;
                    pushed = 1;
                }
                if (pushed != 0) {
                    if (echo != 0) {
                        eb = 1;
                    }
                    wake = 1;
                }
            }
        }
    }
    if (eb != 0) {
        caret = 0;
        if (c == 127) {
            caret = 1;
        } else {
            if (c < 32 && c != 10 && c != 9) {
                caret = 1;
            }
        }
        if (echoctl != 0 && caret != 0) {
            ob = TTY_EMIT_CARET + c;
            tty_emit(t, ob);
        } else {
            ob = c;
            tty_emit(t, ob);
        }
    }
    if (nlo != 0) {
        ob = 10;
        tty_emit(t, ob);
    }
    return wake;
}

uint64_t tty_ldisc_take(struct tty *t, uint8_t *buf, uint64_t n, uint64_t expired, uint64_t *ready)
{
    uint64_t got;
    uint64_t icanon;
    uint64_t nn;
    uint64_t lhh;
    uint64_t ll0;
    uint64_t hd;
    uint64_t i;
    uint64_t ch;
    uint64_t ln;
    uint64_t avail;
    uint64_t vmin;
    uint64_t min;
    uint64_t enough;
    uint64_t vtime;
    *ready = 1;
    got = 0;
    icanon = ((t->tio.c_lflag & ICANON) != 0);
    if (icanon != 0) {
        nn = t->nlines;
        if (nn == 0) {
            *ready = 0;
        } else {
            lhh = t->line_head;
            ll0 = t->line_len[lhh];
            if (n < ll0) {
                got = n;
            } else {
                got = ll0;
            }
            hd = t->head;
            i = 0;
            while (i < got) {
                ch = t->in[(hd + i) % (TTY_INPUT)];
                buf[i] = ch;
                i = i + 1;
            }
            t->head = (hd + got) % (TTY_INPUT);
            ln = t->len;
            t->len = ln - got;
            if (got == ll0) {
                t->line_head = (lhh + 1) % (TTY_LINES);
                t->nlines = nn - 1;
            } else {
                t->line_len[lhh] = ll0 - got;
            }
        }
    } else {
        avail = t->len;
        vmin = t->tio.c_cc[VMIN];
        if (vmin < n) {
            min = vmin;
        } else {
            min = n;
        }
        enough = 0;
        if (avail != 0) {
            if (avail < min) {
                if (expired != 0) {
                    enough = 1;
                }
            } else {
                enough = 1;
            }
        }
        if (enough != 0) {
            if (n < avail) {
                got = n;
            } else {
                got = avail;
            }
            hd = t->head;
            i = 0;
            while (i < got) {
                ch = t->in[(hd + i) % (TTY_INPUT)];
                buf[i] = ch;
                i = i + 1;
            }
            t->head = (hd + got) % (TTY_INPUT);
            t->len = avail - got;
            t->edit = avail - got;
        } else {
            vtime = t->tio.c_cc[VTIME];
            if (min == 0 && (vtime == 0 || expired != 0)) {
            } else {
                *ready = 0;
            }
        }
    }
    return got;
}

void tty_ldisc_flush(struct tty *t)
{
    t->head = 0;
    t->len = 0;
    t->edit = 0;
    t->line_head = 0;
    t->nlines = 0;
}

void tty_ldisc_mode(struct tty *t, uint64_t was, uint64_t now)
{
    uint64_t ln;
    if (was != 0 && now == 0) {
        t->nlines = 0;
        t->line_head = 0;
        ln = t->len;
        t->edit = ln;
    } else {
        if (was == 0 && now != 0) {
            ln = t->len;
            t->edit = ln;
        }
    }
}

uint64_t tty_ldisc_readable(struct tty *t)
{
    uint64_t rd;
    uint64_t icanon;
    uint64_t nn;
    uint64_t ln;
    uint64_t vmin;
    rd = 0;
    icanon = ((t->tio.c_lflag & ICANON) != 0);
    if (icanon != 0) {
        nn = t->nlines;
        if (nn != 0) {
            rd = 1;
        }
    } else {
        ln = t->len;
        vmin = t->tio.c_cc[VMIN];
        if (ln != 0 && vmin < ln + 1) {
            rd = 1;
        }
    }
    return rd;
}
