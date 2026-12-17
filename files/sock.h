/* Copyright 2026 Pebblebed Management Company, LLC. */
/* Sockets as the family-neutral calls see them (PLAN.md, n2f and
 * n2b; doc/sock-survey.md): what a family gives its open files so
 * that files/sockcall.c (trusted; the bodies of the dispatcher's
 * arms for socketpair's second half, shutdown, sendto, recvfrom,
 * sendmsg, recvmsg, getsockopt, setsockopt and, from n2c, bind,
 * getsockname and getpeername; from n2f.2, listen, accept and accept4,
 * and connect for a family that gives the operation) can serve them.
 * The creation side is not here: socket(2), the daemon's connect and
 * which family and type make which object are the creation
 * dispatch's (n2b).
 *
 * How a family registers: a socket is an open file (files/vfs.h)
 * whose file_ops table names the family's sock_ops in its `sock`
 * field. sock_ops_of reads that field and nothing else, so there is
 * no table of families and no lock; a file whose table has no `sock`
 * is not a socket, and every call here answers ENOTSOCK for it.
 *
 * Who moves the bytes. A call's bytes do not pass through sock_ops:
 * the dispatcher runs write's, writev's, read's and readv's own
 * statements on the descriptor (syscall/dispatch.lean), so they reach
 * the family through file_ops' read and write (and, for a record
 * file, the gather: one write a message), in the file layer's chunks
 * (files/rw.lean). What the call adds, its flags, its address and
 * its control message, is the call's state, below, which the
 * family's read and write ask for with sock_call(). So a family that
 * serves read(2) and write(2) on its files serves send and recv with
 * no more than the flags it chooses to honour.
 *
 * The order of one call, every step on the calling thread:
 *   send, sendto     send_check; the write (file_ops); with no byte
 *                    to send, send_empty; call_end.
 *   sendmsg          send_check; the control bytes copied in, then
 *                    send_ctl; the writev (file_ops); with no byte,
 *                    send_empty; call_end.
 *   recv, recvfrom   recv_check; the read (file_ops); call_end.
 *   recvmsg          recv_check; the readv (file_ops); recv_ctl; the
 *                    control bytes and the msghdr copied out;
 *                    call_end.
 * call_end runs on every path once the check has answered 0, whatever
 * failed between, and frees what the family hung on the call.
 *
 * Errors are values ERR(e) (syscall/syscall.h). An operation may
 * block only where its line says so; none is called with a lock of
 * the files layer held; each is called with a reference to the file
 * held by the caller. A NULL operation is the default its line
 * names. */
#pragma once
#include <stdbool.h>
#include <stdint.h>
#include "files/vfs.h"

/* The most bytes of a call's control message, in or out, and of an
 * option's value and of an address. */
#define SOCK_CTL_MAX   2048
#define SOCK_OPT_MAX   64
#define SOCK_NAME_MAX  128

/* A socket call's state: the calling thread's, valid from the check
 * that answered 0 to call_end, and empty (all zero) in any other
 * call, so a plain read(2) or write(2) on a socket sees no flags.
 * It lies in the thread's exec buffer's pack past the record stage
 * (files/netdev_glue.c), trusted only once this call has emptied it
 * (files/sockcall.c, sock_call, under thread.sock_serial; a family's
 * read keeps its own stage at the pack's start under
 * thread.stage_serial, which sock_call does not touch). */
struct sock_ops;
struct sock_call {
    struct file *tcp_file;              /* pins one staged receive across iovecs */
    uint64_t tcp_len, tcp_off;          /* bytes offered and successfully copied */
    uint64_t dg_len, dg_off, dg_total;
    struct dg_pages *pages;             /* large UDP read: owned until the call ends */
    uint64_t flags;                     /* the call's MSG_* as given */
    uint64_t recvmsg;                   /* the call is recvmsg: recv_ctl will run (a family keeps
                                           what it receives beside the bytes only then) */
    uint64_t began;                     /* the family's: a read's first chunk was answered */
    uint64_t stop;                      /* the family's: the read is to answer 0 from here on */
    uint64_t wrote;                     /* the family's: a message went */
    uint64_t record;                    /* the family's: the read took a whole record */
    uint64_t recv_room;                 /* room across all chunks and iovecs */
    uint64_t recv_len;                  /* UDP MSG_TRUNC: whole length to report on success */
    uint64_t mflags;                    /* recvmsg's msg_flags, set by the family (MSG_TRUNC,
                                           MSG_CTRUNC), copied out with the msghdr */
    void *out;                          /* the family's: what send_ctl made, until a write takes it */
    void *in;                           /* the family's: what a read kept for recv_ctl */
    const struct sock_ops *ops;         /* sockcall.c's: the family whose call this is, from the
                                           check to call_end (a table of operations is the
                                           kernel's for good; the file may be closed meanwhile) */
    uint8_t *cbuf;                      /* sockcall.c's: the control bytes, kmalloc */
    uint64_t clen;
    uint64_t namelen;                   /* the address's bytes in `name`: a send's destination as
                                           copied in (0: none given), before the write; a receive's
                                           source as the family's read left it (0: none), copied
                                           out after it to the program's room (n2c) */
    uint64_t nameout;                   /* sockcall.c's: the bytes of `name` laid in the scratch
                                           area for the copy out, at most SOCK_NAME_MAX */
    uint64_t msg[7];                    /* sockcall.c's: the msghdr as copied in */
    struct fdtable *atab;               /* sockcall.c's, accept: the table, the descriptor reserved in
                                           it, the accepted file (one reference, this call's until the
                                           commit hands it to the slot or the abort puts it) and its
                                           close-on-exec; afile NULL with none (n2f.2) */
    uint64_t afd;
    struct file *afile;
    uint64_t acx;
    uint8_t name[SOCK_NAME_MAX];
};
#define SOCK_CALL_OFF  2240             /* in the pack; netdev_glue.c and sockcall.c assert the room */

/* This call's state, emptied at its first use in the call. */
struct sock_call *sock_call(void);
uint64_t inet_read_done(uint64_t ret);

struct sock_ops {
    /* shutdown(2), how already checked to be 0 (SHUT_RD), 1 or 2.
     * Takes no lock across a sleep; a family that must ask a daemon
     * may sleep in its own named wait for the answer. 0, or ENOTCONN
     * and the like. NULL: EOPNOTSUPP. */
    uint64_t (*shutdown)(struct file *f, uint64_t how);

    /* getsockopt(2): the option's value into val (SOCK_OPT_MAX bytes,
     * zeroed), *len its length; the caller cuts it to the length the
     * program gave and writes that back, as the reference kernel
     * does for an int. Does not block (a family that must ask a
     * daemon may sleep in its own named wait). The errors are the
     * family's, as the reference kernel answers for it: a local
     * socket EOPNOTSUPP for a level other than SOL_SOCKET and
     * ENOPROTOOPT for an option it does not have (measured,
     * user/t_unix.c); a TCP socket ENOPROTOOPT for either. NULL:
     * EOPNOTSUPP. */
    uint64_t (*getsockopt)(struct file *f, uint64_t level, uint64_t opt, uint8_t *val, uint64_t *len);

    /* setsockopt(2): val is the program's first len bytes. The arm
     * copies an int in when the program's length is at least four,
     * so len is 4, or 0 for a shorter value (the family's EINVAL).
     * Errors as getsockopt's. Does not block. NULL: EOPNOTSUPP. */
    uint64_t (*setsockopt)(struct file *f, uint64_t level, uint64_t opt, const uint8_t *val, uint64_t len);

    /* Before a send's bytes: the flags (sock_call()->flags is set)
     * and whether an address was given (has_name: the program's
     * pointer and length were both not zero; its bytes are not
     * copied in yet). Does not block. 0 to go on; EISCONN,
     * EOPNOTSUPP, EDESTADDRREQ and the like. NULL: 0. */
    uint64_t (*send_check)(struct file *f, uint64_t flags, bool has_name);

    /* Before a receive's bytes: check the flags. With no room the
     * file layer skips the read, so UDP receives here instead and
     * may block as its read does. 0 or an error. NULL: 0. */
    uint64_t (*recv_check)(struct file *f, uint64_t flags);

    /* sendmsg's control message, len bytes (1..SOCK_CTL_MAX), whole,
     * as the program gave it: parsed, and what it carries hung on
     * the call (sock_call()->out) for the write that follows. Does
     * not block. 0; EINVAL for a header that does not fit; the
     * family's errors (EBADF for a descriptor of SCM_RIGHTS not
     * open). NULL: 0, the bytes ignored. */
    uint64_t (*send_ctl)(struct file *f, const uint8_t *ctl, uint64_t len);

    /* A send or sendmsg that had no byte to write (the file layer
     * calls no file for none): a datagram family sends its empty
     * message here, with what send_ctl hung on the call. May block as
     * the family's write does. 0 or an error, the call's answer.
     * NULL: 0. */
    uint64_t (*send_empty)(struct file *f);

    /* recvmsg after its bytes: the control message built into ctl,
     * at most room bytes (the program's msg_controllen cut to
     * SOCK_CTL_MAX; 0 with no control buffer), from what the read
     * kept (sock_call()->in); sock_call()->mflags completed. Answers
     * the bytes built, to be copied out, and in *used the
     * msg_controllen to report (the bytes with their padding, at
     * most room). Does not block. No error: what does not fit is
     * dropped and MSG_CTRUNC set. NULL: 0 bytes. */
    uint64_t (*recv_ctl)(struct file *f, uint8_t *ctl, uint64_t room, uint64_t *used);

    /* The call is over, on every path after a check that answered 0:
     * free what `out` and `in` still hold. The fields are zeroed by
     * the caller after. Does not block. NULL: nothing. */
    void (*call_end)(struct sock_call *c);

    /* bind(2) (n2c): addr is the program's first len bytes
     * (0..SOCK_NAME_MAX), copied in. May sleep in the family's own
     * named wait for a daemon's answer. 0; EINVAL for a short
     * address or a socket bound already, EAFNOSUPPORT, EADDRINUSE,
     * EADDRNOTAVAIL. NULL: EOPNOTSUPP. */
    uint64_t (*bind)(struct file *f, const uint8_t *addr, uint64_t len);

    /* getsockname(2) (peer 0) and getpeername(2) (peer 1) (n2c): the
     * address into name (SOCK_NAME_MAX bytes, zeroed), *len its
     * length; the caller copies out as much as the program has room
     * for and reports the whole length. Waits as bind. 0, or
     * ENOTCONN for a peer there is none of. NULL: EOPNOTSUPP. */
    uint64_t (*getname)(struct file *f, uint64_t peer, uint8_t *name, uint64_t *len);

    /* connect(2) (n2f.2): addr is the program's first len bytes
     * (0..SOCK_NAME_MAX), copied in. May sleep in the family's own
     * named wait (a full queue; a signal ends it: ERESTARTSYS). 0;
     * EINVAL for an address the family does not take, ECONNREFUSED,
     * EISCONN, EAGAIN on a non-blocking file. NULL: the family's
     * sockets are connected by files/sock_glue.c (the daemon's). */
    uint64_t (*connect)(struct file *f, const uint8_t *addr, uint64_t len);

    /* listen(2) (n2f.2): backlog as the program gave it (an int).
     * Does not block. 0; EINVAL for a socket with no name or
     * connected. NULL: EOPNOTSUPP. */
    uint64_t (*listen)(struct file *f, uint64_t backlog);

    /* accept(2) and accept4(2) (n2f.2): a connection waiting at f, as
     * a new open file in *out (one reference, the caller's; nonblock
     * its O_NONBLOCK, 0 or O_NONBLOCK), its peer's address in name
     * (SOCK_NAME_MAX bytes, zeroed) and *len. May sleep in the
     * family's own named wait for a connection (ERESTARTSYS at a
     * signal). 0; EINVAL for a socket that does not listen, EAGAIN on
     * a non-blocking file with none waiting. NULL: EOPNOTSUPP. */
    uint64_t (*accept)(struct file *f, uint64_t nonblock, struct file **out, uint8_t *name, uint64_t *len);
};

/* The family's operations for f, or NULL when f is not a socket. */
static inline const struct sock_ops *sock_ops_of(const struct file *f)
{
    return f->ops->sock;
}

/* Readiness and close are not here: a socket's poll, gen and
 * release are its file_ops', as any file's (files/vfs.h). */
