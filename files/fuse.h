/* Copyright 2026 Pebblebed Management Company, LLC. */
/* A FUSE connection (files/fuse.c, emitted from files/fuse.lean;
 * files/fuse_glue.c, trusted; syscall/ABI.md; doc/fuse-survey.md):
 * what an open of /dev/fuse makes, and the kernel's side of a
 * request. This header is what the rest of the kernel calls: the
 * mount (PLAN.md, u1d) and the vnode operations (u1e).
 *
 * A request is bytes: an opcode, a node id and an argument go to the
 * daemon behind a struct fuse_in_header; the daemon's reply, behind a
 * struct fuse_out_header, comes back as an error or the reply's bytes.
 * Nothing here knows what an opcode means.
 *
 * The caller holds a reference to the connection for the whole call
 * (the mount's, or one of its own from fuse_conn_get) and holds no
 * lock a daemon's own system calls may need: a call sleeps until the
 * daemon answers, the connection is aborted or the calling thread is
 * dying, however long that is. */
#pragma once
#include <stdint.h>

#define FUSE_MAJOR 10                   /* Linux's misc major (NETDEV_MAJOR's) */
#define FUSE_MINOR 229                  /* Linux's /dev/fuse */

#define FUSE_ARG_MAX    2048            /* the most bytes of a request's argument, after its header */
#define FUSE_REQUEST_MAX (40 + FUSE_ARG_MAX)
                                        /* the read side's limit: the most bytes of a request, its
                                           40-byte header counted (2088), what one read or readv of the
                                           descriptor delivers; staged in the exec buffer's pack */
#define FUSE_IO_MAX     4096            /* the most payload the kernel asks a daemon for: a READ's
                                           size and a READDIR's (one page each), the max_readahead
                                           INIT offers and the max_write it takes (the daemon's cut
                                           to this: BIG_WRITES refused, Linux's own cut then) */
#define FUSE_REPLY_MAX  (16 + FUSE_IO_MAX)
                                        /* the most bytes of a reply, its 16-byte header counted
                                           (4112): /dev/fuse's message size (file_ops.msg_max), which
                                           a writev's reply is gathered into; a longer one is EINVAL.
                                           write(2) hands the file at most PIPE_BUF, 4096 (files/
                                           vfs.c), so a reply by write is at most that */
#define FUSE_NOREPLY_MAX 56             /* the most argument bytes of a request that expects no reply:
                                           they are kept in the connection, the sender not waiting */
#define FUSE_MIN_READ_BUFFER 8192       /* a read of /dev/fuse into less is EINVAL, as Linux's */

struct fuse_conn;
struct file;

/* One request, the caller's. `arg` and `reply` are kernel memory the
 * caller owns and keeps until the call returns. */
struct fuse_req {
    uint32_t opcode;
    uint64_t nodeid;
    const void *arg;                    /* the argument's bytes, arglen <= FUSE_ARG_MAX */
    uint64_t arglen;
    void *reply;                        /* where the reply's bytes go, at most cap of them */
    uint64_t cap;                       /* <= FUSE_REPLY_MAX - 16, FUSE_IO_MAX */
    uint64_t rlen;                      /* out: the bytes of the reply, <= cap, when the answer is 0 */
    uint32_t noreply;                   /* the call's own: set by fuse_request and _noreply */
};

/* Send q and sleep for its reply. 0: the daemon answered with error
 * 0 and q->rlen bytes at q->reply (never more than q->cap: a longer
 * reply is the daemon's error, EINVAL to its write and ERR(EIO)
 * here). ERR(e), 0 < e < 512: the daemon's answer was error -e, or
 * its reply was malformed (EIO). ERR(ENOTCONN): the connection is, or
 * became, aborted; nothing was answered. ERR(EINTR): the calling
 * thread is dying (a fatal signal, its group's exit or exec); the
 * request is forgotten, and a reply that comes for it later is
 * refused, never given to another request. ERR(EINVAL): the request
 * breaks a bound above. A signal the thread catches does not end the
 * wait. Thread context, no lock held. */
uint64_t fuse_request(struct fuse_conn *c, struct fuse_req *q);

/* Send q with no reply expected (FORGET): 0 once it is queued, with
 * its argument copied (arglen <= FUSE_NOREPLY_MAX), or ERR(ENOTCONN)
 * on an aborted connection, ERR(EINTR), ERR(EINVAL). It does not
 * sleep for the daemon. q->reply, cap and rlen are not used. */
uint64_t fuse_request_noreply(struct fuse_conn *c, struct fuse_req *q);

/* The connection of an open file of /dev/fuse, with a reference for
 * the caller, or NULL when f is no such file (mount's fd=). */
struct fuse_conn *fuse_file_conn(struct file *f);
struct fuse_conn *fuse_conn_get(struct fuse_conn *c);   /* one more reference; returns c */
void fuse_conn_put(struct fuse_conn *c);                /* one fewer; freed at zero */

/* The connection mounted: 0, or 1 if it already was (a descriptor
 * may be mounted once). Before it, a read or write of the descriptor
 * is EPERM, as Linux's. The mount's. */
uint64_t fuse_mount(struct fuse_conn *c);
/* The connection ended (the daemon's last close does this; unmount
 * will): every request queued or with the daemon is answered
 * ERR(ENOTCONN) to its sender, every later request fails at once,
 * every reader of the descriptor gets ENODEV. Idempotent. */
void fuse_abort(struct fuse_conn *c);
/* Whether c is aborted: once 1, 1 for good. A hint for an answer that
 * needs no request (the mount's root before u1e: files/fuse_mount.c),
 * read with no lock. */
uint64_t fuse_conn_dead(struct fuse_conn *c);

/* The descriptor's halves for a second device on the same connection
 * code, /dev/netsock (files/sock_glue.c; PLAN.md, n2b): a connection
 * with one reference, not mounted (NULL: no memory); one chunk of a
 * read(2) or readv(2) of the descriptor, nb nonzero on a non-blocking
 * file, as /dev/fuse's read; one whole reply (never a notification:
 * unique 0 is EINVAL), as /dev/fuse's write; and the bytes the calling
 * read(2) or readv(2) has room for, from the thread's saved frame, or
 * an error for any other call. */
struct record_msg;
struct fuse_conn *fuse_conn_new(void);
uint64_t fuse_dev_read(struct fuse_conn *c, uint64_t nb, void *buf, uint64_t n);
uint64_t fuse_dev_write(struct fuse_conn *c, const struct record_msg *m);
uint64_t fuse_call_room(void);
uint64_t fuse_iov_room(uint64_t p, uint64_t cnt);

/* The misc major's open, for minor FUSE_MINOR (files/netdev_glue.c
 * owns the major's table entry). */
uint64_t fusedev_open(struct file *f);

/* The boot's exercise of the above against an in-kernel daemon
 * thread (arch/x86_64/boot/start.c); panics on a wrong answer. */
void fuse_selftest(void);
/* "fusetest" on the command line: the descriptor takes
 * FUSE_DEV_IOC_SELFTEST (test/boot/run.sh, user/t_fusedev.c). */
extern uint64_t fuse_test_enabled;
#define FUSE_DEV_IOC_SELFTEST 0xe570    /* _IO(229, 0x70): arg 2 has a kernel thread send one request
                                           on the connection (mounted by mount(2)) and print its answer;
                                           arg 3 the same with room for FUSE_IO_MAX bytes of reply.
                                           ENOTTY unless the kernel was booted with "fusetest" */
