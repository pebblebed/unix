The wire between the kernel's socket layer and the network daemon
(PLAN.md, n2b; doc/sock-survey.md is the design this follows).

Version 1.0, for the first cut: AF_INET stream sockets as a client
(socket, connect, send, recv, SO_ERROR, shutdown, close). Version
1.1 (n2c) adds datagram sockets and names (section 9). Version 1.2
adds TCP servers (section 4) and full IPv4 UDP payloads (section 10).
Daemon version 1.3 adds options and stream peek (section 11).
Version 1.4 adds FIONREAD (section 12). The
numbers and structures are files/netsock.h, which includes <stdint.h>
alone;
this file says what each message means, what the daemon must do and
what the kernel does with what it is given. The kernel holds no
protocol: it forwards calls and keeps, per socket, one word of
readiness that the daemon's notifications write.

Changing this file: it is the contract between two halves built
apart (the kernel's, files/sock*; the daemon's, user/go/netd/
netsock.go). A change is told to the coordinating session first.


1. The descriptor
-----------------

/dev/netsock is a character device, major 10 minor 230. One process
has it open at a time: a second open answers EBUSY while the first
open file lives. The open makes a connection (the proved connection
of /dev/fuse, files/fuse.lean, unchanged: 64 requests in flight at
most) and queues INIT on it. The last close of the open file, or
the daemon's death, ends the connection (section 7).

Reading. One read(2) or readv(2) takes one whole request: a struct
netsock_in_header (40 bytes) and the opcode's argument. The call's
buffers must hold NETSOCK_READ_MIN (8192) bytes or the read is
EINVAL; no request of this major version is longer. With none
queued a blocking read sleeps and a non-blocking one answers
EAGAIN; poll and epoll report POLLIN while a request is queued.
Requests are not read in the order they were queued (the
connection's rule: the lowest slot first). Several threads may
read at once; each request goes to one of them.

Writing. One write(2) or writev(2) is one whole message: a struct
netsock_out_header (16 bytes) whose `len` is the call's count, and
a body. A message of up to NETSOCK_WRITE_PLAIN (4096) bytes may be
a write(2). A longer message, up to 4112 bytes including the reply
header, must be one writev(2). Several threads
may write at once. The answers:

    the count     the message was taken
    EINVAL        malformed: shorter than a header, `len` not the
                  count, an error outside -511..0 in a reply, an
                  unknown notification code, a notification's body
                  of the wrong length or with a field out of range;
                  or a reply longer than its request has room for,
                  or with both an error and a body (the request is
                  then answered EIO to its caller)
    ENOENT        a reply whose unique names no request awaited
                  (answered already, expecting none, or its caller
                  was killed: not the daemon's error, drop it); a
                  READY notification for a socket that does not
                  exist (closed already: drop it)
    EPROTO        NOTIFY_INIT with another major version

Nothing the daemon writes, omits or delays makes the kernel read or
write outside its buffers, loop without bound, panic or leak: a
malformed message is an error to the daemon's write and EIO to the
caller it concerned; a missing reply or notification is a wait its
caller can be killed out of.


2. INIT and versions
--------------------

The first request of a connection is NETSOCK_INIT (sock 0, no
reply): the kernel's major and minor version, max_send and max_recv
(the payload bounds this kernel uses, each at most NETSOCK_IO_MAX),
flags 0. The daemon answers with the notification NOTIFY_INIT: its
major, its minor, flags 0. The kernel takes it once (a second is
EINVAL), and only with its own major (else EPROTO, and the
connection never serves a socket). Until it is taken, socket(2)
answers EAFNOSUPPORT, as with no daemon at all.

A minor version may add opcodes and keeps the layout of every
earlier minor. A daemon answers -ENOSYS to an opcode it does not
know; a kernel sends no opcode above the lesser of the two minors'.
Fields named `zero` and unused flag bits are written 0. A nonzero
one in a 1.0 notification gives EINVAL.

This kernel's 1.0 values: max_send 2040 (the connection's argument
bound, FUSE_ARG_MAX, less SEND's 8 bytes; it grows to 4096 when
that bound is raised), max_recv 4080 (so that every reply fits
write(2)).


3. Sockets and their ids
------------------------

A socket's id is the `sock` of every request about it: 64 bits,
never 0, chosen by the kernel, never used for two sockets (not on
one connection and not across connections), opaque to the daemon.

NETSOCK_SOCKET carries a new id with the family, type (no
SOCK_NONBLOCK or SOCK_CLOEXEC bit: those are the kernel's) and
protocol. Error 0 makes the socket; an error makes none and the id
is dead. A 1.0 kernel sends only AF_INET, SOCK_STREAM, protocol 0
or IPPROTO_TCP (a 1.1 kernel also SOCK_DGRAM, protocol 0 or
IPPROTO_UDP: section 9), and answers every other combination itself
(AF_INET6 and AF_NETLINK EAFNOSUPPORT, another type
ESOCKTNOSUPPORT, another protocol EPROTONOSUPPORT).

NETSOCK_CLOSE takes no reply. The daemon closes the socket with
the endpoint's linger setting and forgets the id. The kernel sends
no further requests for that id. Later notifications get ENOENT.
A reply to a request read before CLOSE is harmless.

Two rules for a daemon's table follow from callers being killable:
- A CLOSE for an id the daemon does not hold is not an error: drop
  it. The kernel sends CLOSE for an id whose SOCKET it sent and
  whose answer it never saw (the caller was killed), whether or not
  the daemon read that SOCKET.
- If the daemon read that SOCKET, it read it before the CLOSE was
  queued. A daemon that enters a SOCKET's id in its table before it
  reads its next request therefore never leaks one; a daemon that
  hands requests to several threads before entering ids must
  itself order a CLOSE after the SOCKET it follows.
A CLOSE may also come late (after other requests' closes), and is
not sent at all once the connection has ended.

A request naming an id the daemon does not hold (other than CLOSE
or DG_ABORT)
is answered -EBADF.


4. The requests
---------------

Every request except INIT, CLOSE and DG_ABORT gets an immediate reply
(section 6). The header's uid, gid and pid are the calling
process's. A reply's error is 0 or a negative Linux errno
(x86_64's numbers), and an error has no body. Unless said below, an
error is passed to the calling program as its errno, so the daemon
answers what Linux would.

    opcode       argument               reply's body on error 0
    SOCKET       netsock_socket_in      none
    CONNECT      netsock_connect_in     none
    LISTEN (11)  netsock_listen_in      none
    ACCEPT (12)  netsock_accept_in      netsock_accept_out
    GETSOCKOPT   netsock_getsockopt_in  exactly `len` bytes
    SEND         netsock_send_in, then  netsock_send_out
                 the payload
    RECV         netsock_recv_in        the payload, 0..max bytes
    SHUTDOWN     netsock_shutdown_in    none

The kernel checks every reply against its request: a body of
another length than the table's (or over `max`, or a SEND count of
0 or over the payload's length, or an SO_ERROR outside 0..4095) is
EIO to the caller, and the socket is otherwise untouched.

CONNECT. The address is a struct sockaddr_in (the kernel has
checked the length and the family). The daemon starts the connect
and answers: 0 if it is already complete; -EINPROGRESS if it has
started, which is the usual answer; or the refusal (-EISCONN,
-EALREADY, -ENETUNREACH, ...). It never waits for the handshake.
The outcome is told by the socket's readiness (section 5) and
fetched by GETSOCKOPT SO_ERROR. What the kernel does: a
non-blocking connect(2) returns the daemon's answer; a blocking one
that was answered -EINPROGRESS sleeps until the socket's word shows
OUT, ERR or HUP, then sends GETSOCKOPT SO_ERROR and returns 0 or
that error.

LISTEN and ACCEPT require minor 2 on both sides and SOCK_STREAM.
Otherwise the kernel returns EOPNOTSUPP locally. An earlier daemon
that implements only the UDP part of 1.2 can answer -ENOSYS.

LISTEN takes an eight-byte argument with the backlog clamped as
an unsigned int to 4096 and a zero word. It starts listening on
the bound address or implicitly binds using the listener rule in
route.go. A repeated LISTEN updates the backlog. The listener's
mask is IN while the accept queue has connections and zero when
empty. The daemon updates it before replying to an ACCEPT that
drains the queue. SHUT_WR leaves the listener running. SHUT_RD
and SHUT_RDWR discard queued connections and publish OUT and HUP,
so a blocked accept wakes and gets EINVAL. Closing the listener
also releases the queue. Already accepted sockets remain independent.

ACCEPT names the listener in the header. The eight-byte argument
is a fresh child id reserved by the kernel on that same connection.
The daemon dequeues at most one peer without waiting. On -EAGAIN
(empty queue) or another error neither side retains the id and
the kernel sends no CLOSE. On success the daemon registers the
child before replying. The 24-byte reply carries addrlen 16,
the child's initial mask at sequence 1 and the peer sockaddr_in.
Subsequent notifications start at sequence 2 so a notification
overtaking the reply wins. If the kernel refuses the reply the
daemon releases the child. Once the reply succeeds, failure to
install the file or copy out the address closes the child normally.

accept and accept4 on a stream that never listened return EINVAL.
Both wait for IN, ERR or HUP on the listener's word as in section 5,
retrying after stale IN. O_NONBLOCK on the listener gives EAGAIN
instead of waiting. A caught signal interrupts the wait with EINTR.
Only accept4's SOCK_NONBLOCK and SOCK_CLOEXEC flags set those
properties of the returned file and descriptor.

GETSOCKOPT. A 1.0 kernel sends only SOL_SOCKET, SO_ERROR, len 4:
the reply is the pending error as a positive errno in an int32 (0
for none), and the daemon clears it in answering, as Linux does.
Other options are answered by the kernel or refused there
(ENOPROTOOPT) until a later minor.

SEND. 1..max_send payload bytes of a stream. The reply's count is
the bytes the daemon took, at least 1; if it can take none now it
answers -EAGAIN; on a socket whose sending side is closed -EPIPE
(the kernel raises SIGPIPE as for a pipe); not connected, -EPIPE or
-ENOTCONN as Linux. The kernel cuts a longer write(2) into SENDs
and, on a blocking socket, waits for OUT after a short count or
-EAGAIN and sends the rest; a non-blocking write returns the bytes
taken so far, or EAGAIN with none.

RECV. The reply is up to `max` bytes of the stream, removed from
the receive buffer unless peeking (section 11). An empty success
means the peer has closed and everything was read. Subsequent
receives also return EOF. Nothing to read now gives -EAGAIN.
The daemon returns a pending error once. An unconnected socket
gives -ENOTCONN.

SHUTDOWN takes SHUT_RD (0), SHUT_WR (1) or SHUT_RDWR (2). On a
connected stream, shutting down reads reports IN and RDHUP. A write
shutdown sends FIN and subsequent sends fail with EPIPE. With both
directions shut the mask includes HUP. Listener behavior is above.


5. Readiness
------------

The kernel keeps one word per socket: a sequence number and a mask
of NETSOCK_EV_IN, _OUT, _ERR, _HUP and _RDHUP (Linux's poll bits).
It starts as sequence 0, mask 0. NOTIFY_READY, the initial ACCEPT
mask and the connection's end update it. poll, select and epoll on a
socket read the word and never ask the daemon; every blocking call
sleeps on it. So the daemon's part is to keep it true.

For a stream client (including an accepted child as connected),
the mask is
- 0 before connection or acceptance, and 0 again while a
  connect is in progress (from the daemon's -EINPROGRESS to the
  outcome);
- otherwise what Linux's poll would report for it: IN when a RECV
  would not answer -EAGAIN (bytes, the stream's end, or a pending
  error); OUT when a SEND would not answer -EAGAIN; ERR when an
  error is pending (SO_ERROR is not 0); RDHUP when the peer has
  closed its sending side; HUP when both sides are closed. A
  connect that succeeded shows OUT without ERR; one that failed
  shows ERR (with IN, OUT and HUP, as Linux).

NOTIFY_READY carries the id, the whole mask, and a sequence number.
The rules:
- Per socket the daemon draws sequence numbers 1, 2, 3, ... (any
  increasing numbers up to NETSOCK_SEQ_MAX), and draws one together
  with the mask it describes: under one lock, so that a greater
  number always carries a later mask.
- The kernel keeps the notification with the greatest sequence
  number it has seen and ignores every other: one that arrives late
  or twice changes nothing and is answered with its count like any
  other. So notifications may be written by any thread in any order.
- The duty: whenever a socket's mask is not the one in the last
  notification drawn for it (or not 0, if none was drawn), a
  notification with the new mask is drawn and written without
  waiting on anything. That includes changes the daemon's own
  answers cause: a RECV that empties the buffer clears IN, a SEND
  that fills it clears OUT, an -EINPROGRESS clears everything.
- When an answer changes the mask, write the notification before
  the reply. This is advice, not a rule the kernel depends on: it
  saves the caller a second round trip on a stale bit.

What the kernel does with the word, which is what the duty keeps
live:
- A non-blocking recv with none of IN, ERR, HUP, RDHUP in the word
  answers EAGAIN without a request; a blocking one sleeps until one
  of them shows. Then RECV is sent. If the daemon answers -EAGAIN
  (the bit was stale), a non-blocking call returns EAGAIN and a
  blocking one sleeps until the word is no longer what it was
  before the request, and looks again.
- Send likewise with OUT, ERR, HUP.
- On a stream that has neither sent CONNECT nor been accepted,
  RECV and SEND are sent without looking at the word (the daemon
  answers -ENOTCONN, -EPIPE).
- A stale bit therefore costs one round trip and an EAGAIN, never a
  wrong byte. A bit the daemon never sets is a caller that sleeps
  until it is killed; a daemon that answers -EAGAIN and changes
  nothing leaves a blocking caller asleep the same way.
- epoll's edge-triggered registrations see an edge at every
  notification that changes the word.


6. At once
----------

The daemon never holds a request. Each is answered from what the
stack knows when it is handled: -EAGAIN or -EINPROGRESS where the
operation cannot finish now. The connection has 64 slots for
requests in flight, for every socket of the system together; a
request held for a peer would be a slot lost to everyone, and a
65th caller sleeps a tick at a time until a slot frees. Waiting is
the kernel's, on the readiness word.

A handler must also not need the kernel's socket layer itself: a
socket(2) made by the process that holds /dev/netsock answers
EAFNOSUPPORT, so the daemon cannot wait on its own service.


7. The connection's end
-----------------------

The last close of the daemon's open file (its exit or death
included) ends the connection: every request queued or awaited
answers ENOTCONN to its caller; every socket of the connection is
dead from then on: its word shows IN, OUT, ERR and HUP for good,
every sleeper on it wakes, and every later call on it fails
(ECONNRESET after CONNECT or on an accepted stream, ENOTCONN
otherwise; close succeeds, and sends nothing). The kernel sends
nothing more. A daemon started again opens a new connection and
starts with no sockets; ids of the old one are never seen again.


8. What a 1.0 kernel sends, call by call
----------------------------------------

    socket(AF_INET, SOCK_STREAM, 0|6)   SOCKET
    connect                             CONNECT; if blocking and
                                        -EINPROGRESS: a wait on the
                                        word, then GETSOCKOPT
    getsockopt(SOL_SOCKET, SO_ERROR)    GETSOCKOPT
    read, readv, recvfrom with no       RECV, after the word (5)
      address
    write, writev, sendto with no       SEND, one per max_send
      address                           bytes, after the word (5)
    shutdown                            SHUTDOWN
    the last close                      CLOSE
    poll, select, epoll, fcntl, dup,    nothing
      fork, fstat

Version 1.1 adds datagrams, bind and names (section 9).
Version 1.2 adds listen, accept and accept4 (section 4).
Section 11 lists the additional socket options.


9. Version 1.1: datagrams and names
-----------------------------------

A kernel of minor 1 says so in INIT; it sends 1.1's requests only
when NOTIFY_INIT's minor is at least 1 too (with a 1.0 daemon,
socket(SOCK_DGRAM) answers ESOCKTNOSUPPORT and bind, getsockname,
getpeername and setsockopt are answered as in 1.0, by the kernel).
Nothing of 1.0 changes for a stream socket but what is said here.

    opcode       argument               reply's body on error 0
    SETSOCKOPT   netsock_setsockopt_in  none
    BIND         netsock_bind_in        none
    SENDTO       netsock_sendto_in,     netsock_send_out
                 then the payload
    RECVFROM     netsock_recvfrom_in    netsock_recvfrom_out, then
                                        0..max payload bytes
    GETSOCKNAME  none                   netsock_name_out
    GETPEERNAME  none                   netsock_name_out

SOCKET of SOCK_DGRAM (protocol 0 or IPPROTO_UDP) makes a UDP socket.
Its endpoint and network are the daemon's to make at its first
BIND, CONNECT or SENDTO (route.go's rule).

A UDP BIND to INADDR_ANY with a nonzero port and no SO_BINDTODEVICE
keeps one endpoint for the life of the socket (PEB-1113). With
Nebula up it receives only on the overlay. Otherwise netd calls
SetBindToDevice with the loopback NIC before binding the wildcard
on the outer stack. A missing loopback NIC fails the bind. The NIC
restriction keeps traffic from unauthenticated eth0 out even if
eth0 acquires an address later, and clearing SO_BINDTODEVICE keeps
loopback confinement. GETSOCKNAME still reports 0.0.0.0 and the
requested port before CONNECT. Serving on eth0 requires an explicit
address or device.

A BIND to INADDR_ANY port 0 draws a port at the bind, as Linux
does: the endpoint is made at once on the named device or, without
one, on the overlay when it is up and policy allows it (route.go's
rules 1 and 3). Datagrams can then arrive before the socket's first
send. The port is kept out of the other stack's draws. The endpoint
follows the network of its first CONNECT or SENDTO, keeping the
drawn port, and stays on that network afterwards. That endpoint
handles later requests even when their destinations would normally
select another stack. With neither a device binding nor an overlay,
or on a policy refusal, only the port is reserved. A later device
binding, CONNECT or SENDTO can create the endpoint and enable
receive.

Datagram sockets' readiness. The mask is live from SOCKET: Linux's
poll mask of the socket at every moment (OUT when a SENDTO would
not answer -EAGAIN, which on a fresh socket is at once; IN when a
datagram is queued or an error is pending; ERR while one is), so
the daemon draws one with OUT before it answers the SOCKET. The
kernel waits on the word for a datagram socket's every receive
(IN, ERR or HUP) and send (OUT, ERR or HUP), as section 5 says,
with no exception for a socket without CONNECT.

BIND. The kernel has checked the length (16 or more, else EINVAL)
and the family (AF_INET; AF_UNSPEC with INADDR_ANY is sent as
AF_INET, as Linux takes it; another family is EAFNOSUPPORT). The
daemon answers as Linux's bind: -EINVAL for a socket already bound,
-EADDRINUSE, -EADDRNOTAVAIL for an address of no network it has.
On a stream socket BIND is sent too (the endpoint is then made by
it under route.go's rule 2 or 3, subject to the port 0 case above).

CONNECT on a datagram socket sets or replaces the peer and is
answered 0 or the refusal at once (never -EINPROGRESS); with
AF_UNSPEC the peer is forgotten. The kernel checks the length and
the family as for a stream (AF_UNSPEC allowed here).

SENDTO is one whole datagram: the payload is 0..max_send bytes (an
empty datagram is one), taken whole or not at all; the reply's
count is its length. With addrlen 0 it goes to the connected peer
(-EDESTADDRREQ with none); with 16, to addr, whose family is
AF_INET (the kernel sends AF_UNSPEC as AF_INET, as Linux's UDP
takes it, and refuses a short address, EINVAL, and another family,
EAFNOSUPPORT, itself). -EAGAIN when it cannot be queued now; the
kernel waits on OUT, as for SEND. With a 1.1 daemon the kernel
limits SENDTO to 2024 payload bytes (2048 less the 24-byte argument
header) and returns EMSGSIZE above that.

RECVFROM answers with the oldest datagram's source, whole length
and at most max bytes, even when max is zero. With flags zero it
removes the datagram, discarding any tail. NETSOCK_RECV_PEEK (0x2,
MSG_PEEK) leaves the whole datagram queued and IN set. Unknown flag
bits give -EINVAL. The kernel sets MSG_TRUNC in recvmsg's msg_flags
when the datagram was cut short. With MSG_TRUNC on input it returns
the whole length after copying the prefix. No wire flag is needed
for this. A pending error is reported once (-ECONNREFUSED after
an ICMP refusal on a connected socket, as Linux). With no datagram
or error queued the answer is -EAGAIN. In 1.1 every datagram
read(2), recv(2) and recvmsg(2) is one RECVFROM; in 1.2 a receive
whose caller room is at most 2048 bytes still uses RECVFROM.

GETSOCKNAME and GETPEERNAME answer the socket's local address and
its peer's, as Linux's: 0.0.0.0:0 for an unbound socket's own;
-ENOTCONN for the peer of a socket with none. Both kinds of socket.

SETSOCKOPT and GETSOCKOPT, level SOL_SOCKET: SO_REUSEADDR and
SO_BROADCAST, an int each (the kernel refuses a value shorter than
4 bytes, EINVAL, and sends 4); SO_BINDTODEVICE (set only), a name
of 0..16 bytes to its first NUL. "lo" and "eth0" select the outer
loopback and wire NICs respectively, "nebula1" the overlay NIC.
An empty name clears the NIC restriction. UDP sends and receives
use the selected NIC even for a wildcard bind. Changing the NIC
re-registers the UDP port and discards queued datagrams. A missing
or unknown device gives -ENODEV, an incompatible local address
-EADDRNOTAVAIL, and an otherwise valid device on another stack
-EINVAL once an endpoint exists.
With a 1.1 daemon other options give ENOPROTOOPT locally.

What a 1.1 kernel sends besides section 8's:

    socket(AF_INET, SOCK_DGRAM, 0|17)   SOCKET
    bind                                BIND
    connect on a datagram socket        CONNECT
    sendto, sendmsg, write, writev on   SENDTO, one per datagram
      a datagram socket                   (one per call), after
                                          the word
    recvfrom, recvmsg, read, readv on   RECVFROM, one per call,
      a datagram socket                   after the word
    getsockname, getpeername            GETSOCKNAME, GETPEERNAME
    setsockopt(SOL_SOCKET, SO_REUSEADDR SETSOCKOPT
      | SO_BROADCAST | SO_BINDTODEVICE)
    getsockopt(SOL_SOCKET, SO_REUSEADDR GETSOCKOPT
      | SO_BROADCAST)

getsockopt(SO_TYPE) is the kernel's. MSG_DONTWAIT makes one call
non-blocking and MSG_NOSIGNAL keeps SIGPIPE from an EPIPE; both
are the kernel's and are not sent.


10. Version 1.2 — large IPv4 UDP datagrams
------------------------------------------

Both INIT and NOTIFY_INIT must advertise minor 2 or higher. The
earlier messages keep their formats and bounds. With minor 1 the
kernel uses section 9 alone, with minor 0 it offers only streams.
The 1.2 limit is NETSOCK_DGRAM_MAX, 65507 payload bytes (65535
less 20 for IPv4 and 8 for UDP). A larger send fails with EMSGSIZE
before any request. The kernel still sends 0..2024 bytes by SENDTO.

    opcode       argument                         successful reply
    DG_SEND  17  dg_in, sendto_in, payload        empty or send_out
    DG_RECV  18  dg_in                            recvfrom_out, payload
    DG_ABORT 19  uint64_t id                      no reply

The structures have the netsock_ prefix in files/netsock.h. The
24-byte dg_in has a uint64_t transfer id, uint32_t off, uint32_t
size, uint32_t flags and uint32_t zero in that order. The kernel
chooses a fresh nonzero id per attempt. A transfer belongs to one
socket and one direction. Its first offset is zero and each next
offset is the number of payload bytes already acknowledged. The
kernel waits for each reply before sending the next part. Every
request has its own header and unique. Different calls on the same
socket may interleave.

DG_SEND. size is the total payload length; flags and zero must be 0.
Each part repeats the same destination (section 9) and carries at
least one byte, at most max_send and no more than the bytes
remaining. This kernel sends up to 2000 bytes per part (2048 less
24 and 24). The daemon copies each prefix and answers immediately
with an empty body. Only the part that completes the datagram calls
the endpoint, once, with all the bytes. Its reply is the 8-byte
send_out with count equal to size and zero reserved word. On
-EAGAIN the daemon discards the assembly. A blocking sender waits
as for SENDTO and retries from offset zero under a fresh id. A
nonblocking sender returns EAGAIN.

DG_RECV. size is the payload room in this reply, 1..max_recv and at
most NETSOCK_IO_MAX less 24. flags is 0 or NETSOCK_RECV_PEEK (same
on every part of the transfer; zero must be 0). This kernel requests
2048 bytes per part when the caller's room exceeds 2048. Offset zero
takes (or with NETSOCK_RECV_PEEK peeks) the oldest datagram once, or
returns -EAGAIN or the pending error as for RECVFROM. The daemon
retains any remainder. Each reply repeats the 24-byte recvfrom_out
with the whole length and source, then exactly min(size, length -
off) bytes. An empty datagram has one header-only reply. The last
reply releases the transfer. Later parts of the same datagram
require no new readiness event, even if taking the datagram cleared
IN. The kernel checks the length bound, source length (0 or 16),
consistency of the source and total, and the exact payload count
before copying. It checks send replies just as strictly. A malformed
reply or -EAGAIN on a receive continuation gives EIO. The kernel
validates the complete record before delivering its prefix to the
caller. A short buffer discards the tail.

Section 6 applies to each part. The daemon retains bytes between
requests and never waits for another request or for the network.
A missing prefix, a gap, a repeated offset or a changed direction,
size of a send or destination gives -EINVAL. An oversized send gives
-EMSGSIZE. Errors end the transfer. DG_ABORT drops any unfinished
transfer with that id, silently ignoring unknown sockets and ids.
The kernel attempts it after an interrupted or failed exchange that
may have left state. It cannot undo a final send or restore a dequeued
datagram. A daemon must also release the bytes on CLOSE and connection
loss. netd drops state on a failed reply write and sweeps transfers
idle for over a minute in case a dying caller lost its abort.

11. Daemon version 1.3 — socket options and stream peek
------------------------------------------------------

Version 1.3 uses the 1.2 opcode set. NOTIFY_INIT
minor 3 or later tells the kernel that the daemon understands
additional values in existing fields. There are no new opcodes.
With an older daemon these options give ENOPROTOOPT and a stream
peek gives EOPNOTSUPP before RECV can consume any data.

RECV flags may carry NETSOCK_RECV_PEEK (0x2). The daemon copies
the stream prefix without advancing the read position. IN remains
set while data is queued. An empty open stream gives -EAGAIN and
an exhausted stream gives zero bytes, as for an ordinary RECV.
MSG_DONTWAIT controls the kernel's retry alone.

GETSOCKOPT and SETSOCKOPT use Linux levels and names. The length
is the full value size even when the caller has less output room.
A scalar is a 4-byte int. IPPROTO_TCP (6) on streams accepts
TCP_NODELAY (1), TCP_KEEPIDLE (4), TCP_KEEPINTVL (5) and TCP_KEEPCNT
(6). Idle and interval are 1..32767 seconds and count is 1..127.
SOL_SOCKET (1) adds SO_SNDBUF (7), SO_RCVBUF (8), SO_KEEPALIVE (9)
and SO_REUSEPORT (15). SO_LINGER (13) has two 32-bit ints, enable
and seconds. SO_RCVTIMEO (20) and SO_SNDTIMEO (21) have two signed
64-bit fields, seconds and microseconds. All use little endian.

The daemon stores the timeouts. On the first readiness wait after
a timeout has been set, the kernel requests the relevant timeval.
The resulting deadline covers subsequent waits in the call. A zero
value disables the deadline. This bounds waits for network readiness
only. A request awaiting the daemon's reply follows section 1.

12. Version 1.4 — FIONREAD
--------------------------

Both INIT and NOTIFY_INIT must advertise minor 4 or higher.
With an older daemon the kernel returns ENOTTY locally.

    FIONREAD 20  no argument    reply uint32_t bytes

The result is one little-endian count. A TCP stream reports all
readable bytes at the daemon, UDP the first datagram's payload
length. An empty queue or a socket without an endpoint gives zero.
A listening TCP socket gives -EINVAL. The query consumes nothing.

The kernel adds the unread TCP prefix retained after a user copy
fault. It returns EIO for a malformed reply, a total above INT_MAX
or a UDP count above NETSOCK_DGRAM_MAX.
