/* Copyright 2026 Pebblebed Management Company, LLC. */
/* The wire between the kernel's socket layer and the network daemon
 * over /dev/netsock (doc/netsock.md is the specification; doc/
 * sock-survey.md the design; PLAN.md, n2b). Version 1.4.
 *
 * This header is the protocol and nothing of the kernel's: it
 * includes <stdint.h> alone, so the daemon's side (user/t_netsock.c;
 * user/go/netd transcribes it) reads the same numbers. Every field is
 * little-endian, as the machine's; a socket address is carried as
 * Linux's struct sockaddr_in carries it (port and address in network
 * order).
 *
 * A message from the kernel is one read of the descriptor: a struct
 * netsock_in_header and the opcode's argument. A message to the
 * kernel is one write: a struct netsock_out_header and a body; with
 * `unique` the request's it is that request's reply, with `unique` 0
 * it is a notification whose code is in `error`. The two headers are
 * FUSE's (Linux's include/uapi/linux/fuse.h): the connection under
 * them is files/fuse.lean's, which knows no opcode.
 *
 * Version 1.1 (PLAN.md, n2c) adds datagram sockets and names: SOCKET
 * of SOCK_DGRAM, BIND, SENDTO, RECVFROM, GETSOCKNAME, GETPEERNAME and
 * SETSOCKOPT, and GETSOCKOPT of SO_REUSEADDR and SO_BROADCAST. No
 * message of 1.0 changed. Version 1.2 adds TCP servers and multipart
 * UDP transfers without changing any earlier message. Version 1.3
 * adds options and stream PEEK in the existing fields. Version 1.4
 * adds FIONREAD. */
#pragma once
#include <stdint.h>

#define NETSOCK_MAJOR_VERSION 1
#define NETSOCK_MINOR_VERSION 4             /* kernel opcode set */
#define NETSOCK_OPTIONS_MINOR 3             /* daemon supports stream PEEK and options */

#define NETSOCK_FIONREAD_MINOR 4

#define NETSOCK_DEV_MAJOR 10            /* /dev/netsock: the misc major */
#define NETSOCK_DEV_MINOR 230

/* --- Bounds ----------------------------------------------------------- */

#define NETSOCK_DGRAM_MAX     65507     /* IPv4 less the IP and UDP headers */
#define NETSOCK_IO_MAX        4096      /* the protocol's most payload bytes in one SEND or one RECV;
                                           a kernel says what it uses in INIT, never more */
#define NETSOCK_READ_MIN      8192      /* a read of the descriptor into less is EINVAL: every
                                           request of this major version fits it */
#define NETSOCK_WRITE_PLAIN   4096      /* the longest message write(2) delivers whole; a longer one
                                           (to 16 + NETSOCK_IO_MAX) must be one writev(2) */
#define NETSOCK_ADDR_MAX      16        /* the longest address of this version: sockaddr_in */
#define NETSOCK_SEQ_MAX       ((UINT64_C(1) << 47) - 1)
                                        /* a notification's sequence number is 1..this */

/* --- The headers ------------------------------------------------------ */

struct netsock_in_header {              /* the kernel's request: 40 bytes */
    uint32_t len;                       /* the whole message, this header counted */
    uint32_t opcode;                    /* NETSOCK_* below */
    uint64_t unique;                    /* the reply's name; never 0, never reused on a connection */
    uint64_t sock;                      /* the socket's id (0 in INIT): the kernel's choice, never 0,
                                           never reused, opaque to the daemon */
    uint32_t uid;                       /* the calling process's (0 today) */
    uint32_t gid;
    uint32_t pid;
    uint32_t zero;
};

struct netsock_out_header {             /* the daemon's message: 16 bytes */
    uint32_t len;                       /* the whole message, this header counted; the write's count */
    int32_t error;                      /* a reply: 0 or -errno, -511..0. A notification: its code */
    uint64_t unique;                    /* a reply: the request's. A notification: 0 */
};

_Static_assert(sizeof(struct netsock_in_header) == 40 && sizeof(struct netsock_out_header) == 16,
               "FUSE's two headers");

/* --- Requests ---------------------------------------------------------- */

/* "No reply": the daemon reads it and writes nothing for it (a write
 * naming its unique is ENOENT). Every other request is answered at
 * once: without waiting for the network, for a peer or for another
 * request (doc/netsock.md, "At once"). An opcode the daemon does not
 * know is answered -ENOSYS. */
#define NETSOCK_INIT        1           /* no reply; the first message of a connection */
#define NETSOCK_SOCKET      2
#define NETSOCK_CLOSE       3           /* no reply */
#define NETSOCK_CONNECT     4
#define NETSOCK_GETSOCKOPT  5
#define NETSOCK_SEND        6
#define NETSOCK_RECV        7
#define NETSOCK_SHUTDOWN    8
/* 1.1 (sent only when both sides' minor is at least 1): */
#define NETSOCK_SETSOCKOPT  9
#define NETSOCK_BIND        10
#define NETSOCK_SENDTO      13
#define NETSOCK_RECVFROM    14
#define NETSOCK_GETSOCKNAME 15
#define NETSOCK_GETPEERNAME 16
/* 1.2: a transfer id is nonzero, unique across calls. */
#define NETSOCK_DG_SEND     17
#define NETSOCK_DG_RECV     18
#define NETSOCK_DG_ABORT    19          /* no reply; argument: uint64_t id */
#define NETSOCK_FIONREAD    20          /* 1.4: no argument, replies with one uint32_t */

/* 1.2: TCP servers */
#define NETSOCK_LISTEN      11
#define NETSOCK_ACCEPT      12

struct netsock_listen_in {
    uint32_t backlog;                   /* Linux backlog, clamped to SOMAXCONN */
    uint32_t zero;
};                                      /* reply: no body */

struct netsock_accept_in {
    uint64_t sock;                      /* fresh child id; header names the listener */
};

struct netsock_accept_out {
    uint32_t addrlen;                   /* 16 */
    uint32_t mask;                      /* child's readiness at sequence 1 */
    uint8_t addr[NETSOCK_ADDR_MAX];     /* peer sockaddr_in */
};

_Static_assert(sizeof(struct netsock_listen_in) == 8 && sizeof(struct netsock_accept_in) == 8 &&
               sizeof(struct netsock_accept_out) == 24, "1.2 TCP servers");

struct netsock_init_in {                /* INIT's argument: 32 bytes */
    uint32_t major;                     /* NETSOCK_MAJOR_VERSION */
    uint32_t minor;                     /* the kernel's */
    uint32_t max_send;                  /* the most payload bytes of a SEND this kernel sends */
    uint32_t max_recv;                  /* the most bytes it asks of a RECV */
    uint32_t flags;                     /* 0 */
    uint32_t zero[3];
};

struct netsock_socket_in {              /* SOCKET: the header's sock is the new socket's id */
    uint32_t family;                    /* AF_INET (2) */
    uint32_t type;                      /* SOCK_STREAM (1), or from 1.1 SOCK_DGRAM (2); no
                                           SOCK_NONBLOCK or SOCK_CLOEXEC bit */
    uint32_t protocol;                  /* 0, or IPPROTO_TCP (6) for a stream, IPPROTO_UDP (17)
                                           for a datagram socket */
    uint32_t flags;                     /* 0 */
};                                      /* reply: no body */

/* CLOSE: no argument. The id is never named by the kernel again. */

struct netsock_connect_in {
    uint32_t addrlen;                   /* 16 */
    uint32_t flags;                     /* 0 */
    uint8_t addr[NETSOCK_ADDR_MAX];     /* struct sockaddr_in: family (2, host order), port and
                                           address in network order, eight bytes of zero. On a
                                           datagram socket (1.1) the family may be AF_UNSPEC (0):
                                           the peer is forgotten */
};                                      /* reply: no body; 0, -EINPROGRESS (a stream's), or the
                                           refusal */

struct netsock_bind_in {                /* BIND (1.1): the local address */
    uint32_t addrlen;                   /* 16 */
    uint32_t flags;                     /* 0 */
    uint8_t addr[NETSOCK_ADDR_MAX];     /* struct sockaddr_in, family AF_INET */
};                                      /* reply: no body */

struct netsock_getsockopt_in {
    uint32_t level;                     /* SOL_SOCKET (1), or IPPROTO_TCP (6) from 1.3 */
    uint32_t name;                      /* SO_ERROR (4); from 1.1 SO_REUSEADDR (2), SO_BROADCAST (6) */
    uint32_t len;                       /* 4, or from 1.3 linger (8) or timeval (16) */
    uint32_t zero;
};                                      /* reply: exactly `len` bytes; SO_ERROR's are an int32, the
                                           pending errno (positive, 0 for none), which the daemon
                                           clears as it answers; SO_REUSEADDR's and SO_BROADCAST's
                                           0 or 1 */

#define NETSOCK_OPT_MAX 16              /* the most bytes of a SETSOCKOPT's value: IFNAMSIZ */

struct netsock_setsockopt_in {          /* SETSOCKOPT (1.1) */
    uint32_t level;                     /* SOL_SOCKET (1), or IPPROTO_TCP (6) from 1.3 */
    uint32_t name;                      /* SO_REUSEADDR (2), SO_BROADCAST (6): an int32, len 4;
                                           SO_BINDTODEVICE (25): a name, len 0..16, its bytes to
                                           the first NUL */
    uint32_t len;                       /* the value's bytes, 0..NETSOCK_OPT_MAX */
    uint32_t zero;
    uint8_t val[NETSOCK_OPT_MAX];       /* the value, zero past len */
};                                      /* reply: no body */

struct netsock_send_in {
    uint32_t flags;                     /* 0 */
    uint32_t zero;
    /* then 1..max_send bytes of payload: header.len - 48 of them */
};
struct netsock_send_out {               /* SEND's reply: 8 bytes */
    uint32_t count;                     /* the bytes taken, 1..the payload's length */
    uint32_t zero;
};

struct netsock_recv_in {
    uint32_t max;                       /* the most bytes wanted, 1..max_recv */
    uint32_t flags;                     /* 0, or NETSOCK_RECV_PEEK from 1.3 */
};                                      /* reply: 0..max bytes, the payload alone; none with error 0
                                           is the stream's end */

struct netsock_sendto_in {              /* SENDTO (1.1): one datagram */
    uint32_t flags;                     /* 0 */
    uint32_t addrlen;                   /* 0: to the connected peer; 16: to addr */
    uint8_t addr[NETSOCK_ADDR_MAX];     /* struct sockaddr_in, family AF_INET; zero with none */
    /* then 0..max_send bytes of payload: header.len - 64 of them, the whole datagram */
};                                      /* reply: netsock_send_out, count the payload's length */

#define NETSOCK_RECV_PEEK 0x2           /* leave the bytes queued */
struct netsock_recvfrom_in {            /* RECVFROM (1.1): one datagram */
    uint32_t max;                       /* the most bytes wanted, 0..max_recv */
    uint32_t flags;                     /* 0 or NETSOCK_RECV_PEEK */
};
struct netsock_recvfrom_out {           /* RECVFROM's reply: 24 bytes, then 0..max payload bytes */
    uint32_t len;                       /* the datagram's whole length; more than the payload's
                                           when it was cut to max */
    uint32_t addrlen;                   /* 16, or 0 for a source with no address */
    uint8_t addr[NETSOCK_ADDR_MAX];     /* the source, struct sockaddr_in */
};

struct netsock_dg_in {                  /* DG_SEND or DG_RECV (1.2) */
    uint64_t id;
    uint32_t off;                       /* consecutive payload offset, starting at zero */
    uint32_t size;                      /* SEND: total length; RECV: room in this reply for data */
    uint32_t flags;                     /* SEND: 0; RECV: 0 or NETSOCK_RECV_PEEK */
    uint32_t zero;                      /* 0 */
    /* SEND: then netsock_sendto_in and data; reply empty until final netsock_send_out.
       RECV: reply netsock_recvfrom_out and data, same header on every part. */
};

_Static_assert(sizeof(struct netsock_dg_in) == 24, "1.2 transfer header");

struct netsock_name_out {               /* GETSOCKNAME's and GETPEERNAME's reply (1.1), no
                                           argument: 24 bytes */
    uint32_t addrlen;                   /* 16 */
    uint32_t zero;
    uint8_t addr[NETSOCK_ADDR_MAX];     /* struct sockaddr_in; 0.0.0.0:0 for an unbound socket's
                                           own name */
};

struct netsock_shutdown_in {
    uint32_t how;                       /* SHUT_RD 0, SHUT_WR 1, SHUT_RDWR 2 */
    uint32_t zero;
};                                      /* reply: no body */

/* --- Notifications (unique 0; the code in `error`) -------------------- */

#define NETSOCK_NOTIFY_INIT   1
#define NETSOCK_NOTIFY_READY  2

struct netsock_notify_init {            /* the daemon's answer to INIT: 16 bytes */
    uint32_t major;                     /* must be the kernel's */
    uint32_t minor;                     /* the daemon's */
    uint32_t flags;                     /* 0 */
    uint32_t zero;
};

struct netsock_notify_ready {           /* a socket's readiness: 24 bytes */
    uint64_t sock;
    uint64_t seq;                       /* 1..NETSOCK_SEQ_MAX: greater than that of every earlier
                                           notification the daemon made for this socket */
    uint32_t mask;                      /* the socket's whole mask when seq was drawn: NETSOCK_EV_* */
    uint32_t zero;
};

/* The mask's bits: Linux's poll(2) values (and gVisor's waiter's). */
#define NETSOCK_EV_IN     0x0001
#define NETSOCK_EV_OUT    0x0004
#define NETSOCK_EV_ERR    0x0008
#define NETSOCK_EV_HUP    0x0010
#define NETSOCK_EV_RDHUP  0x2000
#define NETSOCK_EV_ALL    0x201d

_Static_assert(sizeof(struct netsock_bind_in) == 24 && sizeof(struct netsock_setsockopt_in) == 32 &&
               sizeof(struct netsock_sendto_in) == 24 && sizeof(struct netsock_recvfrom_out) == 24 &&
               sizeof(struct netsock_name_out) == 24, "1.1's structures");
