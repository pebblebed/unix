/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Unix98 pairs. proc_lock protects allocation and attachment.
 * The tty lock covers both directions, including echo. No second
 * lock is needed by the discipline's output callback. */
#include <stddef.h>
#include "devices/tty/pty.h"
#include "devices/tty/tty.h"
#include "devices/tty/tty_io_prims.h"
#include "devices/tty/ldisc.h"
#include "files/vfs.h"
#include "proc/proc.h"
#include "scheduler/sleepq.h"
#include "syscall/syscall.h"
#include "lib/string.h"

#define OUTPUT 16384
struct pty {
    struct tty tty;
    uint64_t generation, published, owner, slaves, pins;
    bool master, locked, closed;
    uint64_t head, count;
    uint8_t out[OUTPUT];
};
static struct pty pairs[PTY_MAX];
static const struct file_ops master_ops, slave_ops;

static bool dead(struct pty *p)
{
    return __atomic_load_n(&p->tty.hungup, __ATOMIC_ACQUIRE);
}

uint64_t pty_generation(uint64_t index)
{
    return __atomic_load_n(&pairs[index].published, __ATOMIC_ACQUIRE);
}

uint64_t pty_owner(uint64_t index)
{
    return __atomic_load_n(&pairs[index].owner, __ATOMIC_ACQUIRE);
}

static void output(struct tty *t, const void *buf, uint64_t n)
{
    struct pty *p = (struct pty *)t;
    const uint8_t *s = buf;
    for (uint64_t i = 0; i < n; i++) {
        bool cr = s[i] == '\n' && (t->tio.c_oflag & (OPOST | ONLCR)) == (OPOST | ONLCR);
        if (OUTPUT - p->count < 1u + cr)
            return;
        if (cr)
            p->out[(p->head + p->count++) % OUTPUT] = '\r';
        p->out[(p->head + p->count++) % OUTPUT] = s[i];
    }
}

uint64_t pty_open_master(struct file *f)
{
    adaptive_acquire(&proc_lock);
    for (struct pty *p = pairs; p < pairs + PTY_MAX; p++) {
        if (p->master || p->slaves || p->pins)
            continue;
        tty_init_one(&p->tty);
        p->tty.write_out = output;
        p->tty.dev = makedev(PTY_MAJOR, p - pairs);
        p->tty.tio.c_cflag = 0xbf;
        p->head = p->count = 0;
        p->generation++;
        __atomic_store_n(&p->owner, cred_effective(), __ATOMIC_RELEASE);
        p->master = p->locked = true;
        p->closed = false;
        __atomic_store_n(&p->published, p->generation, __ATOMIC_RELEASE);
        f->ops = &master_ops;
        f->priv = p;
        adaptive_release(&proc_lock);
        return 0;
    }
    adaptive_release(&proc_lock);
    return ERR(ENOSPC);
}

static uint64_t attach(struct file *f, struct pty *p)
{
    if (!p->master || dead(p) || p->locked)
        return ERR(EIO);
    p->slaves++;
    __atomic_store_n(&p->closed, false, __ATOMIC_RELEASE);
    f->ops = &slave_ops;
    f->priv = p;
    return 0;
}

uint64_t pty_open_current(struct file *f)
{
    struct proc *q = me_proc();
    adaptive_acquire(&proc_lock);
    struct tty *t = q ? q->ctty : NULL;
    uint64_t r = !t ? ERR(ENXIO) : t == &console_tty ? 0 : attach(f, (struct pty *)t);
    adaptive_release(&proc_lock);
    return r;
}

static uint64_t slave_open(struct file *f)
{
    uint64_t i = vnode_minor(f->v);
    if (i >= PTY_MAX)
        return ERR(ENXIO);
    struct pty *p = &pairs[i];
    adaptive_acquire(&proc_lock);
    uint64_t r = (uint64_t)f->v->priv == p->generation ? attach(f, p) : ERR(EIO);
    adaptive_release(&proc_lock);
    if (!r && !(f->flags & O_NOCTTY))
        (void)proc_tty_ioctl(&p->tty, TIOCSCTTY, 0, NULL);
    return r;
}

static void release(struct file *f)
{
    struct pty *p = f->priv;
    if (!p)
        return;
    adaptive_acquire(&proc_lock);
    if (f->ops == &master_ops) {
        __atomic_store_n(&p->published, 0, __ATOMIC_RELEASE);
        proc_tty_hangup_locked(&p->tty);
        adaptive_release(&proc_lock);
        tty_wake_readers(&p->tty);
        adaptive_acquire(&proc_lock);
        p->master = false;
    } else if (--p->slaves == 0 && p->master) {
        __atomic_store_n(&p->closed, true, __ATOMIC_RELEASE);
        /* Pin the slot until the wake has finished. */
        p->pins++;
        adaptive_release(&proc_lock);
        tty_wake_readers(&p->tty);
        adaptive_acquire(&proc_lock);
        p->pins--;
    }
    adaptive_release(&proc_lock);
}

static uint64_t generation(struct file *f)
{
    struct pty *p = f->priv;
    return __atomic_load_n(&p->tty.seq, __ATOMIC_ACQUIRE);
}

static uint64_t wait_io(struct file *f, uint64_t seq)
{
    struct pty *p = f->priv;
    if (f->flags & O_NONBLOCK)
        return ERR(EAGAIN);
    return tty_wait_readers(&p->tty, seq, 0) == SLEEPQ_INTR ? ERR(ERESTARTSYS) : 0;
}

static uint64_t slave_read(struct file *f, void *buf, uint64_t n)
{
    struct pty *p = f->priv;
    if (dead(p))
        return 0;
    uint64_t r = tty_read(&p->tty, f, buf, n);
    if (IS_ERR(r) && dead(p))
        return ERR(EIO);
    if (!IS_ERR(r))
        tty_wake_readers(&p->tty);
    return r;
}

static uint64_t master_read(struct file *f, void *buf, uint64_t n)
{
    struct pty *p = f->priv;
    while (n) {
        adaptive_acquire(&p->tty.lock);
        uint64_t seq = generation(f);
        if (p->count) {
            if (n > p->count)
                n = p->count;
            for (uint64_t i = 0; i < n; i++)
                ((uint8_t *)buf)[i] = p->out[(p->head + i) % OUTPUT];
            p->head = (p->head + n) % OUTPUT;
            p->count -= n;
            adaptive_release(&p->tty.lock);
            tty_wake_readers(&p->tty);
            return n;
        }
        adaptive_release(&p->tty.lock);
        if (__atomic_load_n(&p->closed, __ATOMIC_ACQUIRE))
            return ERR(EIO);
        uint64_t r = wait_io(f, seq);
        if (r)
            return r;
    }
    return 0;
}

static bool room(struct tty *t)
{
    if (!(t->tio.c_lflag & ICANON))
        return t->len < TTY_INPUT;
    return t->nlines < TTY_LINES && (t->len < TTY_INPUT - 1 || !t->nlines);
}

static uint64_t transfer(struct file *f, const void *buf, uint64_t n)
{
    struct pty *p = f->priv;
    struct tty *t = &p->tty;
    bool master = f->ops == &master_ops;
    if (!master && (t->tio.c_lflag & TOSTOP)) {
        uint64_t r = proc_tty_check(t, SIGTTOU);
        if (r)
            return r;
    }
    uint64_t done = 0;
    while (done < n) {
        adaptive_acquire(&t->lock);
        uint64_t seq = generation(f);
        if (dead(p)) {
            adaptive_release(&t->lock);
            return done ? done : ERR(EIO);
        }
        if (master ? room(t) : p->count <= OUTPUT - 2) {
            uint8_t c = ((const uint8_t *)buf)[done++];
            uint64_t sig = 0;
            if (master) {
                /* Leave a newline slot for an overlong edited line. */
                if (t->edit == TTY_INPUT - 1 && (t->tio.c_lflag & ICANON) &&
                    c >= 32 && c != t->tio.c_cc[VERASE] && c != t->tio.c_cc[VEOL]) {
                    adaptive_release(&t->lock);
                    continue;
                }
                tty_ldisc_input(t, c, &sig);
            } else {
                output(t, &c, 1);
            }
            uint64_t pg = __atomic_load_n(&t->pgrp, __ATOMIC_ACQUIRE);
            adaptive_release(&t->lock);
            if (sig && pg)
                proc_send_pgrp(pg, sig);
            continue;
        }
        adaptive_release(&t->lock);
        if (done)
            break;
        uint64_t r = wait_io(f, seq);
        if (r)
            return dead(p) ? ERR(EIO) : r;
    }
    tty_wake_readers(t);
    return done;
}

static uint64_t events(struct file *f)
{
    struct pty *p = f->priv;
    struct tty *t = &p->tty;
    adaptive_acquire(&t->lock);
    uint64_t r;
    if (f->ops == &master_ops) {
        r = (p->count ? POLLIN : 0) | (room(t) ? POLLOUT : 0);
        if (__atomic_load_n(&p->closed, __ATOMIC_ACQUIRE))
            r |= POLLHUP;
    } else {
        r = dead(p) ? POLLIN | POLLOUT | POLLERR | POLLHUP :
            (tty_ldisc_readable(t) ? POLLIN : 0) | (p->count <= OUTPUT - 2 ? POLLOUT : 0);
    }
    adaptive_release(&t->lock);
    return r;
}

static uint64_t control(struct file *f, uint64_t req, uint64_t arg, void *buf)
{
    struct pty *p = f->priv;
    struct tty *t = &p->tty;
    if (dead(p))
        return ERR(EIO);
    if (req == TCFLSH) {
        uint64_t r = tty_ioctl(t, req, arg, buf);
        if (!r) {
            if (arg == TCOFLUSH || arg == TCIOFLUSH) {
                adaptive_acquire(&t->lock);
                p->count = 0;
                adaptive_release(&t->lock);
            }
            tty_wake_readers(t);
        }
        return r;
    }
    if (req == TIOCSWINSZ) {
        adaptive_acquire(&t->lock);
        bool changed = memcmp(&t->ws, buf, sizeof t->ws) != 0;
        tty_set_winsize(t, buf);
        uint64_t pg = __atomic_load_n(&t->pgrp, __ATOMIC_ACQUIRE);
        adaptive_release(&t->lock);
        if (changed && pg)
            proc_send_pgrp(pg, SIGWINCH);
        return 0;
    }
    if (f->ops == &master_ops) {
        uint32_t word;
        switch (req) {
        case TIOCGPTN: word = p - pairs; break;
        case TIOCGPTLCK: case TIOCSPTLCK:
            adaptive_acquire(&proc_lock);
            if (req == TIOCSPTLCK) {
                memcpy(&word, buf, sizeof word);
                p->locked = word != 0;
            }
            word = p->locked;
            adaptive_release(&proc_lock);
            break;
        case FIONREAD:
            adaptive_acquire(&t->lock);
            word = p->count;
            adaptive_release(&t->lock);
            break;
        case TIOCGPGRP: case TIOCGSID:
            adaptive_acquire(&proc_lock);
            word = req == TIOCGPGRP ? t->pgrp : t->session;
            adaptive_release(&proc_lock);
            if (req == TIOCGSID && !word)
                return ERR(ENOTTY);
            break;
        case TIOCSCTTY: return ERR(EPERM);
        case TIOCNOTTY: return ERR(ENOTTY);
        default: return tty_ioctl(t, req, arg, buf);
        }
        memcpy(buf, &word, sizeof word);
        return 0;
    }
    return tty_ioctl(t, req, arg, buf);
}

static uint64_t seek(struct file *f, uint64_t off, uint64_t whence)
{
    (void)f; (void)off; (void)whence;
    return ERR(ESPIPE);
}

static const struct file_ops master_ops = {
    .read = master_read, .write = transfer, .poll = events, .gen = generation,
    .release = release, .ioctl = control, .lseek = seek,
};
static const struct file_ops slave_ops = {
    .open = slave_open, .read = slave_read, .write = transfer, .poll = events,
    .gen = generation, .release = release, .ioctl = control, .lseek = seek,
};

void pty_init(void)
{
    cdev_register(PTY_MAJOR, &slave_ops);
}
