/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The family-neutral socket calls (files/sock.h; PLAN.md, n2f and
 * n2c; arch/x86_64/INVARIANTS.md, "files/sockcall.c"): the bodies of
 * the dispatcher's arms for shutdown, sendto, recvfrom, sendmsg,
 * recvmsg, getsockopt, setsockopt, bind, getsockname, getpeername,
 * listen, accept and accept4 (syscall/dispatch.lean), which find the
 * file a descriptor names, ask sock_ops_of for its family and call
 * it. A call's bytes are not moved here: the dispatcher runs
 * write's, writev's, read's and readv's statements between a call's
 * first step and its last, and this file keeps what the call adds
 * (its flags, its msghdr, its control bytes) in the call's state.
 *
 * The state (struct sock_call) is in the calling thread's exec
 * buffer's pack, past the record stage: valid while
 * thread.sock_serial is the thread's current call (sys_serial, which
 * the entry glue counts), and sock_call() is the one place that makes
 * it so, after zeroing the state. The pack's bytes are a program's to
 * choose in other calls (execve's strings, select's sets), so nothing
 * of them is read before that zeroing. A descriptor is looked up
 * again at each step, as the gather's is (files/netdev_glue.c): a
 * step that finds another file there, or none, answers for what it
 * finds, and call_end frees the call's own whatever happened.
 * Trusted C. No lock is taken here. */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "arch/x86_64/hal/trap.h"
#include "arch/x86_64/hal/user.h"
#include "files/vfs.h"
#include "files/sock.h"
#include "files/fdcall_prims.h"
#include "files/fdtab_prims.h"
#include "files/fd.h"
#include "threads/thread.h"
#include "threads/thread_prims.h"
#include "syscall/syscall.h"
#include "syscall/dispatch_prims.h"
#include "syscall/ucopy_prims.h"
#include "memory_management/slab_alloc/slab.h"
#include "lib/string.h"
#include "lib/panic.h"

struct msghdr64 {
    uint64_t name;
    uint32_t namelen, pad0;
    uint64_t iov, iovlen;
    uint64_t control, controllen;
    uint32_t flags, pad1;
};
_Static_assert(sizeof(struct msghdr64) == 56 && sizeof(struct msghdr64) == sizeof ((struct sock_call *)0)->msg,
               "struct msghdr is 56 bytes on x86_64");
_Static_assert(SOCK_CALL_OFF + sizeof(struct sock_call) <= sizeof ((struct exec_buf *)0)->pack,
               "the call's state fits the exec buffer's pack");
_Static_assert(SOCK_CTL_MAX <= KMALLOC_MAX, "a call's control bytes fit an allocation");
_Static_assert(SOCK_OPT_MAX + 16 <= SCRATCH_LEN, "an option's value and its length fit the scratch area");
_Static_assert(SOCK_NAME_MAX <= SCRATCH_LEN, "an address fits the scratch area");

static uint8_t *scratch(void) { return thread_self()->exec->scratch; }
static uint8_t *chunk(void) { return (uint8_t *)thread_self()->exec->chunk; }

struct sock_call *sock_call(void)
{
    struct thread *t = thread_self();
    struct sock_call *c = (struct sock_call *)(t->exec->pack + SOCK_CALL_OFF);
    if (t->sock_serial != t->sys_serial) {
        memset(c, 0, sizeof *c);
        t->sock_serial = t->sys_serial;
    }
    return c;
}

static struct msghdr64 *hdr(struct sock_call *c) { return (struct msghdr64 *)c->msg; }

/* The socket fd names, with a reference, and its family; or NULL and
 * *err: EBADF for no file, ENOTSOCK for a file that is no socket. */
static struct file *sock_file(uint64_t fd, const struct sock_ops **ops, uint64_t *err)
{
    struct file *f = fd_file(fd);
    if (f == NULL) {
        *err = ERR(EBADF);
        return NULL;
    }
    *ops = sock_ops_of(f);
    if (*ops == NULL) {
        file_put(f);
        *err = ERR(ENOTSOCK);
        return NULL;
    }
    return f;
}

uint64_t sys_shutdown(uint32_t fd, uint64_t how)
{
    const struct sock_ops *ops;
    uint64_t r;
    struct file *f = sock_file(fd, &ops, &r);
    if (f == NULL)
        return r;
    how = (uint32_t)how;
    if (how > 2)
        r = ERR(EINVAL);
    else
        r = ops->shutdown != NULL ? ops->shutdown(f, how) : ERR(EOPNOTSUPP);
    file_put(f);
    return r;
}

/* The call is over: the family frees what it hung on it, the control
 * bytes are freed, the state is empty again. */
static uint64_t call_end(uint64_t ret)
{
    struct sock_call *c = sock_call();
    ret = inet_read_done(ret);
    if (c->ops != NULL && c->ops->call_end != NULL)
        c->ops->call_end(c);
    if (c->cbuf != NULL)
        kfree(c->cbuf);
    memset(c, 0, sizeof *c);
    return ret;
}

/* A call's first step: the socket found, the family's check, the
 * state begun. 0, or the error with no state left. */
static uint64_t call_begin(uint64_t fd, uint64_t flags, bool send, bool has_name, bool recvmsg,
                           const struct msghdr64 *h)
{
    const struct sock_ops *ops;
    uint64_t r;
    struct file *f = sock_file(fd, &ops, &r);
    if (f == NULL)
        return r;
    struct sock_call *c = sock_call();
    memset(c, 0, sizeof *c);
    c->flags = (uint32_t)flags;
    c->recvmsg = recvmsg;
    c->ops = ops;
    if (h != NULL)
        memcpy(c->msg, h, sizeof *h);
    r = 0;
    if (send && ops->send_check != NULL)
        r = ops->send_check(f, c->flags, has_name);
    if (recvmsg && h->name != 0 && (int32_t)h->namelen < 0)
        r = ERR(EINVAL);               /* before even a zero-room receive */
    else if (!send && ops->recv_check != NULL)
        r = ops->recv_check(f, c->flags);
    file_put(f);
    return r != 0 ? call_end(r) : 0;
}

/* A send of no bytes: the family's empty message, if it has one. */
static uint64_t send_empty(uint64_t fd)
{
    const struct sock_ops *ops;
    uint64_t r;
    struct file *f = sock_file(fd, &ops, &r);
    if (f == NULL)
        return r;
    r = ops == sock_call()->ops && ops->send_empty != NULL ? ops->send_empty(f) : 0;
    file_put(f);
    return r;
}

/* send and sendto: the state for the write that follows, which is
 * write's own statement. The family is told whether an address was
 * given; its bytes are copied in after this answers 0 (the arm's
 * name site, then sys_send_name), before the write. */
uint64_t sys_send_begin(uint32_t fd, uint64_t flags, uint64_t addr, uint64_t alen)
{
    return call_begin(fd, flags, true, addr != 0 && (uint32_t)alen != 0, false, NULL);
}

uint64_t sys_send_end(uint32_t fd, uint64_t n, uint64_t ret)
{
    if (n == 0 && ret == 0)
        ret = send_empty(fd);
    return call_end(ret);
}

/* recv and recvfrom: the state for the read that follows. The
 * source the family's read leaves in the state is copied out after
 * it (sock_name_out, the arm's sites). */
uint64_t sys_recv_begin(uint32_t fd, uint64_t flags)
{
    return call_begin(fd, flags, false, false, false, NULL);
}

uint64_t sys_recv_end(uint64_t ret)
{
    /* Only the syscall result may exceed the bytes copied. Preserve
     * errors, including a fault copying the source or msghdr. */
    uint64_t len = sock_call()->recv_len;
    return call_end(!IS_ERR(ret) && len > ret ? len : ret);
}

/* sendmsg's first step: the msghdr the dispatcher copied into the
 * scratch area; room made for its control bytes, at most
 * SOCK_CTL_MAX (ENOBUFS beyond, the reference kernel's answer to a
 * control message past its limit). */
uint64_t sys_sendmsg_begin(uint32_t fd, uint64_t flags)
{
    struct msghdr64 h;
    memcpy(&h, scratch(), sizeof h);
    if (h.control == 0)
        h.controllen = 0;
    uint64_t r = call_begin(fd, flags, true, h.name != 0 && h.namelen != 0, false, &h);
    if (r != 0)
        return r;
    struct sock_call *c = sock_call();
    if (h.name != 0 && (int32_t)h.namelen < 0)
        return call_end(ERR(EINVAL));   /* the reference kernel's copy_msghdr, before the name */
    if (h.controllen > SOCK_CTL_MAX)
        return call_end(ERR(ENOBUFS));
    if (h.controllen != 0) {
        c->cbuf = kmalloc(h.controllen);
        if (c->cbuf == NULL)
            return call_end(ERR(ENOBUFS));
        c->clen = h.controllen;
    }
    return 0;
}

uint64_t sock_iov(void) { return hdr(sock_call())->iov; }
uint64_t sock_iovlen(void) { return hdr(sock_call())->iovlen; }
uint64_t sock_ctl_ptr(void) { return hdr(sock_call())->control; }
uint64_t sock_ctl_len(void) { return sock_call()->clen; }

/* A chunk of the control bytes, k <= SYS_WRITE_MAX at user address p
 * inside the range the dispatcher checked, [control, control + clen):
 * in through the file layer's chunk copy to its place in cbuf, or out
 * from it. The count not copied. A chunk outside cbuf is a panic. */
static uint64_t ctl_off(struct sock_call *c, uint64_t p, uint64_t k)
{
    uint64_t off = p - hdr(c)->control;
    if (k > SYS_WRITE_MAX || c->cbuf == NULL || off > c->clen || k > c->clen - off)
        panic("sock_ctl: %lu bytes at %lu of %lu", k, off, c->clen);
    return off;
}

uint64_t sock_ctl_in(uint64_t p, uint64_t k)
{
    struct sock_call *c = sock_call();
    uint64_t off = ctl_off(c, p, k);
    uint64_t left = vfs_copy_in_chunk(p, k);
    if (left == 0)
        memcpy(c->cbuf + off, chunk(), k);
    return left;
}

uint64_t sock_ctl_out(uint64_t p, uint64_t k)
{
    struct sock_call *c = sock_call();
    uint64_t off = ctl_off(c, p, k);
    memcpy(chunk(), c->cbuf + off, k);
    return vfs_copy_out_chunk(p, k);
}

/* sendmsg's control bytes, all in cbuf: the family's to parse. */
uint64_t sys_sendmsg_ctl(uint32_t fd)
{
    struct sock_call *c = sock_call();
    if (c->clen == 0)
        return 0;
    const struct sock_ops *ops;
    uint64_t r;
    struct file *f = sock_file(fd, &ops, &r);
    if (f == NULL)
        return r;
    r = ops == c->ops && ops->send_ctl != NULL ? ops->send_ctl(f, c->cbuf, c->clen) : 0;
    file_put(f);
    return r;
}

uint64_t sys_sendmsg_end(uint32_t fd, uint64_t ret)
{
    if (ret == 0 && sock_call()->wrote == 0)
        ret = send_empty(fd);
    return call_end(ret);
}

/* recvmsg's first step: the msghdr read. */
uint64_t sys_recvmsg_begin(uint32_t fd, uint64_t flags)
{
    struct msghdr64 h;
    memcpy(&h, scratch(), sizeof h);
    if (h.control == 0)
        h.controllen = 0;
    return call_begin(fd, flags, false, false, true, &h);
}

/* recvmsg after its bytes: the family builds the control message in
 * cbuf, at most the caller's room; the msghdr's answer (the source's
 * whole length where a name was asked for, else the length as given;
 * the control's length; the flags) goes to the scratch area for the
 * dispatcher's copy. Answers the control bytes to copy out. */
uint64_t sys_recvmsg_ctl(uint32_t fd)
{
    struct sock_call *c = sock_call();
    struct msghdr64 *h = hdr(c);
    uint64_t room = h->controllen < SOCK_CTL_MAX ? h->controllen : SOCK_CTL_MAX;
    uint64_t n = 0, used = 0;
    c->clen = 0;
    const struct sock_ops *ops;
    uint64_t err;
    struct file *f = sock_file(fd, &ops, &err);
    if (f != NULL) {
        if (ops == c->ops && ops->recv_ctl != NULL) {
            if (room != 0)
                c->cbuf = kmalloc(room);
            if (c->cbuf == NULL)
                room = 0;
            n = ops->recv_ctl(f, c->cbuf, room, &used);
            if (n > room || used > room)
                panic("sys_recvmsg_ctl: %lu bytes, %lu used, room %lu", n, used, room);
        }
        file_put(f);
    }
    c->clen = n;
    struct msghdr64 out = *h;
    if (h->name != 0)
        out.namelen = (uint32_t)c->namelen; /* the whole length, whatever was copied */
    out.controllen = used;
    out.flags = (uint32_t)c->mflags;
    memcpy(scratch(), &out, sizeof out);
    return n;
}

uint64_t sys_recvmsg_end(uint64_t ret)
{
    return sys_recv_end(ret);
}

/* getsockopt, after the dispatcher copied the caller's length (an
 * int) into the scratch area: the option's value in the area's first
 * bytes, cut to that length, and the length kept after it for
 * sys_getsockopt_len and sys_getsockopt_put. */
uint64_t sys_getsockopt(uint32_t fd, uint64_t level, uint64_t opt)
{
    int32_t len;
    memcpy(&len, scratch(), sizeof len);
    const struct sock_ops *ops;
    uint64_t r;
    struct file *f = sock_file(fd, &ops, &r);
    if (f == NULL)
        return r;
    uint8_t val[SOCK_OPT_MAX];
    uint64_t have = 0;
    memset(val, 0, sizeof val);
    if (ops->getsockopt == NULL)
        r = ERR(EOPNOTSUPP);
    else if (len < 0)
        r = ERR(EINVAL);
    else
        r = ops->getsockopt(f, (uint32_t)level, (uint32_t)opt, val, &have);
    file_put(f);
    if (IS_ERR(r))
        return r;
    if (have > SOCK_OPT_MAX)
        panic("sys_getsockopt: a value of %lu bytes", have);
    if ((uint64_t)len < have)
        have = (uint64_t)len;
    memcpy(scratch(), val, sizeof val);
    memcpy(scratch() + SOCK_OPT_MAX, &have, sizeof have);
    return 0;
}

/* The value's length, for its copy out, at most SOCK_OPT_MAX. */
uint64_t sys_getsockopt_len(void)
{
    uint64_t have;
    memcpy(&have, scratch() + SOCK_OPT_MAX, sizeof have);
    return have <= SOCK_OPT_MAX ? have : 0;
}

/* That length as the int the caller's length word becomes. */
void sys_getsockopt_put(void)
{
    uint64_t have;
    memcpy(&have, scratch() + SOCK_OPT_MAX, sizeof have);
    uint32_t l = (uint32_t)have;
    memcpy(scratch(), &l, sizeof l);
}

/* setsockopt: has_val says the dispatcher copied an int into the
 * scratch area (the program's length was at least four); without
 * one the family sees a length of 0. */
uint64_t sys_setsockopt(uint32_t fd, uint64_t level, uint64_t opt, uint64_t has_val)
{
    uint8_t val[4];
    memcpy(val, scratch(), sizeof val);
    const struct sock_ops *ops;
    uint64_t r;
    struct file *f = sock_file(fd, &ops, &r);
    if (f == NULL)
        return r;
    r = ops->setsockopt != NULL ? ops->setsockopt(f, (uint32_t)level, (uint32_t)opt, val, has_val != 0 ? 4 : 0)
                                : ERR(EOPNOTSUPP);
    file_put(f);
    return r;
}

/* --- Names (n2c) -------------------------------------------------- */

/* The first step of bind, before its address is copied: EBADF for no
 * file, ENOTSOCK for a file that is no socket, as the reference
 * kernel looks before it copies. */
uint64_t sock_fd_check(uint32_t fd)
{
    const struct sock_ops *ops;
    uint64_t r;
    struct file *f = sock_file(fd, &ops, &r);
    if (f == NULL)
        return r;
    file_put(f);
    return 0;
}

/* An address's length as the program gave it (an int): the bytes to
 * copy in, at most SOCK_NAME_MAX; EINVAL for a negative length or a
 * longer one (the reference kernel's move_addr_to_kernel). */
uint64_t sock_name_len(uint64_t len)
{
    int32_t l = (int32_t)len;
    if (l < 0 || (uint64_t)l > SOCK_NAME_MAX)
        return ERR(EINVAL);
    return (uint64_t)l;
}

/* bind: the address's n bytes in the scratch area (the arm's copy). */
uint64_t sys_bind(uint32_t fd, uint64_t n)
{
    const struct sock_ops *ops;
    uint64_t r;
    if (n > SOCK_NAME_MAX)
        panic("sys_bind: an address of %lu bytes", n);
    struct file *f = sock_file(fd, &ops, &r);
    if (f == NULL)
        return r;
    uint8_t a[SOCK_NAME_MAX];
    memcpy(a, scratch(), n);
    r = ops->bind != NULL ? ops->bind(f, a, n) : ERR(EOPNOTSUPP);
    file_put(f);
    return r;
}

/* getsockname (peer 0) and getpeername (peer 1): the family's answer
 * kept in the call's state for sock_name_out. */
uint64_t sys_getname(uint32_t fd, uint64_t peer)
{
    const struct sock_ops *ops;
    uint64_t r;
    struct file *f = sock_file(fd, &ops, &r);
    if (f == NULL)
        return r;
    struct sock_call *c = sock_call();
    uint64_t len = 0;
    memset(c->name, 0, sizeof c->name);
    r = ops->getname != NULL ? ops->getname(f, peer != 0, c->name, &len) : ERR(EOPNOTSUPP);
    file_put(f);
    if (r != 0)
        return r;
    if (len > SOCK_NAME_MAX)
        panic("sys_getname: a name of %lu bytes", len);
    c->namelen = len;
    return 0;
}

/* After the program's length (an int) was copied into the scratch
 * area: EINVAL if it is negative; else the call's name, cut to it,
 * laid in the scratch area for the copy out (sock_name_n bytes). */
uint64_t sock_name_out(void)
{
    struct sock_call *c = sock_call();
    int32_t l;
    memcpy(&l, scratch(), sizeof l);
    if (l < 0)
        return ERR(EINVAL);
    c->nameout = (uint64_t)l < c->namelen ? (uint64_t)l : c->namelen;
    memcpy(scratch(), c->name, c->nameout);
    return 0;
}

uint64_t sock_name_n(void)
{
    uint64_t n = sock_call()->nameout;
    return n <= SOCK_NAME_MAX ? n : 0;
}

/* The name's whole length, as the int the program's length becomes. */
void sock_name_put(void)
{
    uint32_t l = (uint32_t)sock_call()->namelen;
    memcpy(scratch(), &l, sizeof l);
}

/* A send's destination, n bytes in the scratch area (the arm's copy),
 * kept in the call's state for the family's write. */
void sys_send_name(uint64_t n)
{
    struct sock_call *c = sock_call();
    if (n > SOCK_NAME_MAX)
        panic("sys_send_name: an address of %lu bytes", n);
    memcpy(c->name, scratch(), n);
    c->namelen = n;
}

/* sendmsg's and recvmsg's msg_name, from the msghdr the begin kept
 * (which refused a negative length): the bytes of it to copy, 0 with
 * no name, a longer one cut to SOCK_NAME_MAX as the reference
 * kernel's copy_msghdr cuts it; and where it is. */
uint64_t sock_msg_namelen(void)
{
    struct msghdr64 *h = hdr(sock_call());
    if (h->name == 0 || (int32_t)h->namelen < 0)
        return 0;
    return h->namelen < SOCK_NAME_MAX ? h->namelen : SOCK_NAME_MAX;
}

uint64_t sock_msg_name(void)
{
    return hdr(sock_call())->name;
}

/* recvmsg after its bytes: the source cut to the msghdr's room, laid
 * in the scratch area for the copy out; the bytes to copy (0 with no
 * name asked for). The begin refused a negative length. */
uint64_t sock_msg_nameout(void)
{
    struct sock_call *c = sock_call();
    struct msghdr64 *h = hdr(c);
    if (h->name == 0)
        return 0;
    uint64_t room = h->namelen < SOCK_NAME_MAX ? h->namelen : SOCK_NAME_MAX;
    c->nameout = room < c->namelen ? room : c->namelen;
    memcpy(scratch(), c->name, c->nameout);
    return c->nameout;
}

/* The dispatcher's variable-length setsockopt arm. The option
 * number is the third syscall argument in the saved user frame.
 * Never fetch trailing bytes beyond the structure or device name. */
uint64_t sock_devname_len(uint64_t len)
{
    int32_t l = (int32_t)len;
    if (l < 0)
        return ERR(EINVAL);
    uint64_t opt = user_frame(thread_self())->rdx;
    if (opt == SO_BINDTODEVICE)
        return l < SOCK_DEVNAME_MAX ? (uint64_t)l : SOCK_DEVNAME_MAX;
    int32_t size = opt == 13 ? 8 : 16;  /* struct linger or timeval */
    return l < size ? ERR(EINVAL) : (uint64_t)size;
}

/* setsockopt with a value of n bytes in the scratch area. */
uint64_t sys_setsockopt_buf(uint32_t fd, uint64_t level, uint64_t opt, uint64_t n)
{
    if (n > SOCK_OPT_MAX)
        panic("sys_setsockopt_buf: a value of %lu bytes", n);
    uint8_t val[SOCK_OPT_MAX];
    memcpy(val, scratch(), n);
    const struct sock_ops *ops;
    uint64_t r;
    struct file *f = sock_file(fd, &ops, &r);
    if (f == NULL)
        return r;
    r = ops->setsockopt != NULL ? ops->setsockopt(f, (uint32_t)level, (uint32_t)opt, val, n) : ERR(EOPNOTSUPP);
    file_put(f);
    return r;
}

/* --- Listeners (n2f.2) -------------------------------------------- */

uint64_t sys_listen(uint32_t fd, uint64_t backlog)
{
    const struct sock_ops *ops;
    uint64_t r;
    struct file *f = sock_file(fd, &ops, &r);
    if (f == NULL)
        return r;
    r = ops->listen != NULL ? ops->listen(f, (uint32_t)backlog) : ERR(EOPNOTSUPP);
    file_put(f);
    return r;
}

/* accept and accept4, the first half, as sys_pipe2's: the errors in
 * the reference kernel's order (no file; flags it does not know; not
 * a socket), a descriptor reserved, then the family's accept, which
 * may sleep. On 0 the new file, its reserved descriptor and its
 * peer's address are kept in the call's state: the arm copies the
 * address out if the program asked (sock_name_out, the sites of
 * getpeername's shape), then sys_accept_commit, or on a fault
 * sys_accept_abort. */
uint64_t sys_accept(uint32_t fd, uint64_t flags)
{
    struct file *f = fd_file(fd);
    if (f == NULL)
        return ERR(EBADF);
    flags = (uint32_t)flags;
    const struct sock_ops *ops = sock_ops_of(f);
    struct fdtable *t = fd_table();
    uint64_t r;
    if ((flags & ~(uint64_t)(O_NONBLOCK | O_CLOEXEC)) != 0) {
        r = ERR(EINVAL);
    } else if (ops == NULL) {
        r = ERR(ENOTSOCK);
    } else if (ops->accept == NULL) {
        r = ERR(EOPNOTSUPP);
    } else if (t == NULL) {
        r = ERR(EPERM);
    } else {
        uint64_t a = fd_reserve(t, 0);
        if (IS_ERR(a)) {
            r = a;
        } else {
            struct sock_call *c = sock_call();
            struct file *nf = NULL;
            uint64_t len = 0;
            memset(c->name, 0, sizeof c->name);
            r = ops->accept(f, flags & O_NONBLOCK, &nf, c->name, &len);
            if (r != 0) {
                fd_unreserve(t, a);
            } else {
                if (len > SOCK_NAME_MAX || nf == NULL)
                    panic("sys_accept: a name of %lu bytes", len);
                c->namelen = len;
                c->atab = t;
                c->afd = a;
                c->afile = nf;
                c->acx = (flags & O_CLOEXEC) != 0;
            }
        }
    }
    file_put(f);
    return r;
}

/* The accepted file into its reserved descriptor: the descriptor. */
uint64_t sys_accept_commit(void)
{
    struct sock_call *c = sock_call();
    if (c->afile == NULL)
        panic("sys_accept_commit: no accepted file");
    uint64_t fd = c->afd;
    fd_commit(c->atab, fd, c->afile, c->acx != 0);
    c->afile = NULL;
    return fd;
}

/* The address could not be written: the descriptor given back and the
 * connection closed, as the reference kernel loses it. */
void sys_accept_abort(void)
{
    struct sock_call *c = sock_call();
    if (c->afile == NULL)
        panic("sys_accept_abort: no accepted file");
    fd_unreserve(c->atab, c->afd);
    file_put(c->afile);
    c->afile = NULL;
}
