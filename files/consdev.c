/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The console as a character device, major 5: /dev/console (minor
 * 1) and /dev/tty (minor 0), until the console is a terminal
 * (PLAN.md, item 13's third slice: the line discipline and the
 * serial interrupt thread replace this file). A write goes to the
 * console multiplexer; a read answers the end of the file, there
 * being no input yet; ioctl is the default ENOTTY, so a program
 * sees no terminal. Trusted C. */
#include <stddef.h>
#include "files/vfs.h"
#include "syscall/syscall.h"
#include "devices/console/console.h"

#define CONSOLE_MAJOR 5

static uint64_t cons_read(struct file *f, void *buf, uint64_t n)
{
    (void)f; (void)buf; (void)n;
    return 0;
}

static uint64_t cons_write(struct file *f, const void *buf, uint64_t n)
{
    (void)f;
    console_write(buf, n);
    return n;
}

static uint64_t cons_lseek(struct file *f, uint64_t off, uint64_t whence)
{
    (void)f; (void)off; (void)whence;
    return ERR(ESPIPE);
}

static uint64_t cons_open(struct file *f)
{
    uint64_t minor = vnode_minor(f->v);
    return minor == 0 || minor == 1 ? 0 : ERR(ENXIO);
}

static const struct file_ops cons_ops = {
    .open = cons_open, .read = cons_read, .write = cons_write, .lseek = cons_lseek,
};

void consdev_init(void)
{
    cdev_register(CONSOLE_MAJOR, &cons_ops);
}
