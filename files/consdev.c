/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The console as a character device, major 5: /dev/console (minor
 * 1) and /dev/tty (minor 0), both the console's terminal
 * (devices/tty/tty.c): read through the line discipline, blocking;
 * write to the console multiplexer; ioctl on the termios, the window
 * size and the foreground group (files/INVARIANTS.md, "file_ops").
 * /dev/tty is the caller's controlling terminal, so it opens only
 * when the console is that (ENXIO otherwise). /dev/console does not
 * become a controlling terminal by being opened, as on Linux (it is
 * not a real terminal but a redirector): a session leader takes it
 * with the TIOCSCTTY ioctl (proc/proc.c), which busybox's setsid -c
 * and cttyhack do. Trusted C. */
#include <stddef.h>
#include "files/vfs.h"
#include "syscall/syscall.h"
#include "devices/tty/tty.h"
#include "proc/proc.h"

#define CONSOLE_MAJOR 5

static uint64_t cons_read(struct file *f, void *buf, uint64_t n)
{
    return tty_read(&console_tty, f, buf, n);
}

static uint64_t cons_write(struct file *f, const void *buf, uint64_t n)
{
    (void)f;
    return tty_write(&console_tty, buf, n);
}

static uint64_t cons_lseek(struct file *f, uint64_t off, uint64_t whence)
{
    (void)f; (void)off; (void)whence;
    return ERR(ESPIPE);
}

static uint64_t cons_ioctl(struct file *f, uint64_t req, uint64_t arg, void *buf)
{
    (void)f;
    return tty_ioctl(&console_tty, req, arg, buf);
}

static uint64_t cons_poll(struct file *f)
{
    (void)f;
    return tty_poll(&console_tty);
}

/* The terminal's event generation (file_ops' gen): its readers' wait
 * word, counted up by tty_wake_readers at every input. */
static uint64_t cons_gen(struct file *f)
{
    (void)f;
    return __atomic_load_n(&console_tty.seq, __ATOMIC_ACQUIRE);
}

static uint64_t cons_open(struct file *f)
{
    uint64_t minor = vnode_minor(f->v);
    if (minor == 0) {
        struct proc *p = me_proc();
        return p != NULL && p->ctty == &console_tty ? 0 : ERR(ENXIO);
    }
    return minor == 1 ? 0 : ERR(ENXIO);
}

static const struct file_ops cons_ops = {
    .open = cons_open, .read = cons_read, .write = cons_write, .lseek = cons_lseek, .ioctl = cons_ioctl,
    .poll = cons_poll, .gen = cons_gen,
};

void consdev_init(void)
{
    cdev_register(CONSOLE_MAJOR, &cons_ops);
}
