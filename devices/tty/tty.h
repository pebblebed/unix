/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The terminal (devices/tty/tty.c): a line discipline over an input
 * queue fed by a device's interrupt thread and an output function,
 * with Linux's termios as its settings, so a program sees the console
 * as the terminal musl expects (syscall/ABI.md). The discipline is
 * devices/tty/ldisc.c, emitted from ldisc.lean and proved; the rest,
 * tty.c, is trusted C; devices/INVARIANTS.md. */
#pragma once
#include <stdbool.h>
#include <stdint.h>
#include "concurrency/adaptive.h"

struct file;

/* Linux x86_64's struct termios as the TCGETS and TCSETS ioctls move
 * it: 36 bytes. */
#define NCCS 19
struct ktermios {
    uint32_t c_iflag, c_oflag, c_cflag, c_lflag;
    uint8_t c_line;
    uint8_t c_cc[NCCS];
};
_Static_assert(sizeof(struct ktermios) == 36, "termios is 36 bytes");

struct kwinsize {
    uint16_t ws_row, ws_col, ws_xpixel, ws_ypixel;
};

#define TTY_INPUT  4096                 /* bytes of input queued at most */
#define TTY_LINES  256                  /* completed lines queued at most */

struct tty {
    void (*write_out)(struct tty *, const void *, uint64_t);
    bool hungup;
    uint32_t dev;                     /* controlling device for procfs */
    struct adaptive lock;               /* class tty: the queue, the lines, the settings */
    void (*putc)(char c);               /* output, one character */
    uint8_t in[TTY_INPUT];              /* the input ring: completed lines, then the line being edited */
    uint64_t head, len;                 /* the ring's oldest byte and count */
    uint64_t edit;                      /* bytes at the ring's tail not yet in a completed line */
    uint16_t line_len[TTY_LINES];       /* each completed line's length; 0 is an end of file */
    uint64_t line_head, nlines;
    uint64_t seq;                       /* the readers' wait word: counted up under the sleep queue's
                                           lock by every wake (devices/tty/tty.c) */
    struct ktermios tio;
    struct kwinsize ws;
    uint64_t pgrp;                      /* the foreground process group (TIOCSPGRP) and the session
                                           the terminal is the controlling terminal of; 0 none. Both
                                           under proc_lock, not the tty lock (proc/proc.c owns job
                                           control); read as one word by the discipline */
    uint64_t session;
};

/* The console's terminal, made at boot over the console multiplexer. */
extern struct tty console_tty;
void tty_init(void);

/* A byte from the device, in the interrupt thread's context: run the
 * discipline, queue, echo, and wake readers when a read can proceed.
 * Takes the lock; wakes after releasing it. */
void tty_input(struct tty *t, uint8_t c);
/* The console's input, for the serial receive thread. */
void tty_console_input(uint8_t c);

/* The file operations' halves (files/consdev.c): read blocks,
 * interruptibly, until a line (canonical) or a byte (raw) is there,
 * EAGAIN on a non-blocking file; write puts every byte (OPOST's
 * ONLCR is the output function's); ioctl acts on the termios, the
 * window size and the foreground group through buf, which the
 * dispatcher moved from and to user memory (TTY_IOCTL_LEN bytes). */
uint64_t tty_read(struct tty *t, struct file *f, void *buf, uint64_t n);
uint64_t tty_write(struct tty *t, const void *buf, uint64_t n);
uint64_t tty_ioctl(struct tty *t, uint64_t req, uint64_t arg, void *buf);
/* The events ready now: readable when a read would not wait, always
 * writable. */
uint64_t tty_poll(struct tty *t);
/* The bytes an ioctl request moves through the scratch area: 0 for a
 * request with no pointer or none this terminal knows. */
uint64_t tty_ioctl_len(uint64_t req);

/* termios bits and the ioctl requests, Linux x86_64's. */
#define IGNCR   0000200
#define ICRNL   0000400
#define INLCR   0000100
#define IXON    0002000
#define OPOST   0000001
#define ONLCR   0000004
#define ISIG    0000001
#define ICANON  0000002
#define ECHO    0000010
#define ECHOE   0000020
#define ECHOK   0000040
#define ECHONL  0000100
#define NOFLSH  0000200
#define TOSTOP  0000400
#define ECHOCTL 0001000
#define ECHOKE  0004000
#define IEXTEN  0100000
#define VINTR 0
#define VQUIT 1
#define VERASE 2
#define VKILL 3
#define VEOF 4
#define VTIME 5
#define VMIN 6
#define VSUSP 10
#define VEOL 11
#define TCGETS     0x5401
#define TCSETS     0x5402
#define TCSETSW    0x5403
#define TCSETSF    0x5404
#define TCFLSH     0x540B
#define TCIFLUSH   0                     /* TCFLSH's argument: the input, */
#define TCOFLUSH   1                     /* the output, both */
#define TCIOFLUSH  2
#define TIOCSCTTY  0x540E
#define TIOCGPGRP  0x540F
#define TIOCSPGRP  0x5410
#define TIOCGWINSZ 0x5413
#define TIOCSWINSZ 0x5414
#define FIONREAD   0x541B
#define TIOCNOTTY  0x5422
#define TIOCGSID   0x5429
void tty_init_one(struct tty *t);
#define TIOCGPTN   0x80045430
#define TIOCSPTLCK 0x40045431
#define TIOCGPTLCK 0x80045439
