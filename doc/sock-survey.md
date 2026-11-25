The socket survey (PLAN.md, n2a).

The owner's question of 2026-11-16, about 14:30 UTC, on how programs
other than the network daemon reach the network: "For the network
stuff, can we just keep the kernel API? socket(2) and all?" Until now
the plan was a C client library speaking to netd over local sockets
(doc/netd.md, the last section; PLAN.md, n1a's Q1). The decisions
that still bind: TCP/IP stays in user space (user/go/netd: gVisor's
netstack over /dev/net0, with Nebula), and the kernel carries
Ethernet frames only: no TCP, UDP or IP in it. So the shape surveyed
is a kernel socket layer that holds no protocol: a socket is a
kernel object whose operations become requests to netd and whose
readiness comes from netd, the way a FUSE file's operations become
requests to its daemon. A survey, measured on 2026-11-16, with no
kernel change.

How it was measured. Every probe ran on the reference kernel
(Alpine linux-virt 6.12.115 under QEMU -cpu max -smp 2 -m 512M) in
an initramfs test/sock/survey/survey.sh builds; its init is
test/sock/survey/sinit.c, which loads the virtio-net modules
(test/netd/refmods.py takes them out of Alpine's netboot initramfs,
as for netd's judge) and runs survey.rc. QEMU's user network gives
the guest 10.0.2.15/24 and the host as 10.0.2.2; on the host's
127.0.0.1 the script runs Python's http.server on 8080 (one page,
index.txt, 21 bytes) and test/netd/serve.py on 7001 (one line, then
close). Names come from dnsone (survey/go/dnsone, untraced) on the
guest's 127.0.0.1:53, which answers web.sock.test with 10.0.2.2 as
test/netd/dns.py answers (busybox's dnsd answers AAAA with NOTIMP,
which musl takes as the whole lookup failing: the first run's
wget by name said "bad address"). Each case ran under this
machine's strace 6.8 (`strace -f -s 96`; glibc, dynamic, carried in
with its libraries, as doc/fuse-survey.md did); calls.py reduces a
trace to the calls tabulated here, the interrupted calls of
threads joined to their resumptions. The probes:

    busybox   1.36.1 with its network applets (survey.sh builds it
              from allnoconfig: the shell, ifconfig, route, ip,
              netstat, nslookup, ping, wget, nc with -l, telnet),
              musl, static; user/bin/busybox has none of them
    t_resolv  test/sock/survey/t_resolv.c: getaddrinfo (musl's
              resolver), connect, an HTTP/1.0 GET, read to the end
    httpget   survey/go/httpget: net/http's Get, Go's own resolver
    httpserve survey/go/httpserve: net/http's server on :8080,
              one request (wget from the guest, untraced), then
              Shutdown
    t_unixfd  test/sock/survey/t_unixfd.c: AF_UNIX stream at a
              path, a forked client, SO_PEERCRED, a pipe's read end
              passed by SCM_RIGHTS and read; then the same over a
              socketpair of SOCK_DGRAM

Go is go1.27.4 from the module proxy, static, cgo off (doc/
net-survey.md). The probes and the script are outside the gate:
nothing in make, test/boot or test/diff names test/sock. On the
reference kernel every case did what it was asked: each page
fetched (21 bytes, 208 with the headers), each line delivered, the
ping answered (slirp answers ICMP for 10.0.2.2), the descriptor
passed and its pipe read. The same image was then booted on this
kernel (survey.sh OUTDIR KERNEL; the tree at 0c86ccc, `make
NOCHECK=1`): section 1.6.


1. Measured
-----------

1.1 The calls, by whom. Columns: if ifconfig (both forms), ip (addr,
route, link), rt route -n and netstat -tun, ns nslookup, pg ping, wg
wget (by address and by name), nc nc, tn telnet, nl nc -l, mr
t_resolv (musl), gc httpget, gs httpserve, ux t_unixfd. x: made;
the "on a socket" rows count only calls whose descriptor is one.

| call             | if ip rt ns pg wg nc tn nl mr gc gs ux |
|------------------|----------------------------------------|
| socket           | x  x  .  x  x  x  x  x  x  x  x  x  x  |
| socketpair       | .  .  .  .  .  .  .  .  .  .  .  .  x  |
| bind             | .  x  .  x  .  x  .  .  x  x  .  x  x  |
| connect          | .  .  .  x  .  x  x  x  .  x  x  .  x  |
| listen           | .  .  .  .  .  .  .  .  x  .  .  x  x  |
| accept           | .  .  .  .  .  .  .  .  x  .  .  .  .  |
| accept4          | .  .  .  .  .  .  .  .  .  .  .  x  x  |
| getsockname      | .  x  .  .  .  .  .  .  .  .  x  x  .  |
| getpeername      | .  .  .  .  .  .  .  .  .  .  x  .  .  |
| setsockopt       | .  .  .  .  x  .  x  x  x  .  x  x  .  |
| getsockopt       | .  .  .  .  .  .  .  .  .  .  x  .  x  |
| sendto           | .  .  .  .  x  x  .  .  .  x  .  .  .  |
| recvfrom         | .  .  .  .  x  .  .  .  .  .  .  .  .  |
| sendmsg          | .  .  .  .  .  .  .  .  .  .  .  .  x  |
| recvmsg          | .  x  .  .  .  x  .  .  .  x  .  .  x  |
| shutdown         | .  .  .  .  .  .  x  .  x  .  .  .  .  |
| ioctl SIOCGIF*   | x  x  .  .  .  .  .  .  .  .  .  .  .  |
| read on a socket | .  .  .  x  .  x  x  x  x  x  x  x  x  |
| write on one     | .  x  .  x  .  .  .  .  .  x  x  x  .  |
| writev on one    | .  .  .  .  .  x  .  .  .  .  .  .  .  |
| poll on one      | .  .  .  x  .  x  x  x  x  x  .  .  .  |
| epoll on one     | .  .  .  .  .  .  .  .  .  .  x  x  .  |
| fcntl O_NONBLOCK | .  .  .  x  .  x  .  .  .  .  .  .  .  |
| SOCK_NONBLOCK    | .  .  .  .  .  x  .  .  .  x  x  x  .  |
| SOCK_CLOEXEC     | .  .  .  .  .  x  .  .  .  x  x  x  x  |
| dup2 of one      | .  .  .  .  x  .  .  .  .  .  .  .  .  |
| fork holding one | .  .  .  .  .  .  .  .  .  .  .  .  x  |
| /proc/net files  | x  .  x  .  .  .  .  .  .  .  .  .  .  |

wg's bind, sendto, recvmsg, poll, SOCK_NONBLOCK and SOCK_CLOEXEC
are its resolver's (musl's getaddrinfo, by name only); by address
wget makes socket, connect, writev, read, fcntl and close and
nothing else of the socket family. No program made recvmmsg,
sendmmsg, sendfile, splice or a zero-copy call; none used MSG_PEEK,
MSG_WAITALL, MSG_DONTWAIT, SO_LINGER, SO_RCVTIMEO or SO_SNDTIMEO,
select, or out-of-band data.

1.2 Families, types and protocols:

| socket(family, type, protocol)        | who                    |
|---------------------------------------|------------------------|
| AF_INET, SOCK_STREAM, 0 or IPPROTO_TCP| wg nc tn mr gc gs; ip  |
|                                       | (an ioctl's handle)    |
| AF_INET, SOCK_DGRAM, 0                | if ns mr gc (and wg's  |
|                                       | resolver)              |
| AF_INET, SOCK_RAW, IPPROTO_ICMP       | pg                     |
| AF_INET6, SOCK_STREAM, 0 or TCP       | nl gs                  |
| AF_INET and AF_INET6, SOCK_STREAM,    | gs: a probe, then the  |
| IPPROTO_MPTCP (262)                   | listener itself        |
| AF_NETLINK, SOCK_RAW, NETLINK_ROUTE   | ip                     |
| AF_UNIX, SOCK_STREAM and SOCK_DGRAM   | ux                     |

Three of these are a program's own choice that it gives up when the
kernel refuses, read in the source: busybox's xsocket_type (libbb/
xconnect.c) tries AF_INET6 for nc -l and falls back to AF_INET on
any failure; Go's ipStackCapabilities (net/ipsock_posix.go) probes
AF_INET and AF_INET6 sockets and listens on IPv4 alone when AF_INET6
is EAFNOSUPPORT; Go's listeners use Multipath TCP by default since
1.24 (net/dial.go, defaultMPTCPEnabledListen), and
initMPTCPavailable (net/mptcpsock_linux.go) takes EPROTONOSUPPORT or
EINVAL to a socket of IPPROTO_MPTCP as "not supported" and makes
plain TCP sockets. httpserve on the reference kernel listened on an
AF_INET6 MPTCP socket at [::]:8080 with IPV6_V6ONLY 0.

1.3 Options, flags and ioctls, each as made:

| what                              | who         | value         |
|-----------------------------------|-------------|---------------|
| SO_REUSEADDR                      | nc tn nl gs | 1; nc, tn on  |
|                                   |             | a client      |
| SO_KEEPALIVE                      | tn gc gs    | 1             |
| TCP_NODELAY                       | gc gs       | 1             |
| TCP_KEEPIDLE, _KEEPINTVL, _KEEPCNT| gc gs       | 30/15, 15, 9  |
| IPV6_V6ONLY                       | gs          | 1 on a probe, |
|                                   |             | then 0        |
| SO_BROADCAST                      | pg gc       | 1 (Go: every  |
|                                   |             | UDP socket)   |
| SO_RCVBUF                         | pg          | 7280          |
| getsockopt SO_ERROR               | gc          | after connect |
|                                   |             | EINPROGRESS   |
| getsockopt SO_PEERCRED            | ux          | pid, uid, gid |
| sendto MSG_NOSIGNAL               | mr          | DNS queries   |
| recvmsg MSG_CMSG_CLOEXEC          | ux          | SCM_RIGHTS    |
| accept4 SOCK_CLOEXEC|SOCK_NONBLOCK| gs (ux the  |               |
|                                   | first only) |               |
| listen backlog                    | nl gs ux    | 1, 4096, 4    |
| SIOCGIFCONF FLAGS HWADDR MTU      | if          | each interface|
| METRIC MAP TXQLEN ADDR DSTADDR    |             | /proc/net/dev |
| BRDADDR NETMASK (SIOCGIF*)        |             | names         |
| SIOCGIFTXQLEN                     | ip          | each link     |
| TIOCGWINSZ on a socket            | wg          | ENOTTY        |

1.4 What they rely on of a descriptor:

- Blocking calls with no timeout: wget's connect and read, telnet's
  and nc's connect, accept of nc -l, t_resolv's connect and reads
  (to the end: read 0 at the peer's close), t_unixfd's accept4,
  recvmsg and read. A signal: wget arms setitimer (ITIMER_REAL, 900
  s, its -T) around each blocking step so that SIGALRM ends it.
- poll for readiness, blocking: nc and telnet poll {stdin, socket}
  for POLLIN with no timeout and read 1024 or 128 bytes at a time;
  nslookup and musl's resolver poll the UDP socket with a timeout
  (2500 ms, then what is left), musl's with two entries of fd -1 (its
  TCP fallback's places). wget polls only when a non-blocking read
  of the body finds nothing (here the body came in the first read).
- Non-blocking: by fcntl F_GETFL then F_SETFL |O_NONBLOCK (nslookup;
  wget around the body, F_SETFL back after), or SOCK_NONBLOCK at
  socket and accept4 (musl's resolver, Go). EAGAIN from read and
  accept4 (Go's first read of a fresh connection, its accept before
  a client), EINPROGRESS from connect (Go), then SO_ERROR.
- epoll (Go): every socket added with EPOLLIN|EPOLLOUT|EPOLLRDHUP|
  EPOLLET at once, then never modified; deleted before close. Events
  seen: EPOLLOUT when a connect completed, EPOLLIN on a listener,
  EPOLLIN|EPOLLOUT|EPOLLRDHUP at the peer's close. The runtime's
  eventfd on the same epoll (n1a's).
- read and write on a socket as on a pipe (nslookup's connected
  UDP, Go's connected UDP DNS, every stream); writev once (wget's
  request, two iovecs, the second empty); send and recv are never
  called by name (musl's are sendto and recvfrom: mr's resolver).
- shutdown(SHUT_WR) at stdin's end (nc, nc -l), then reading to the
  peer's close; close of every socket, no SO_LINGER.
- dup2 of the socket onto 0 (ping, busybox's xmove_fd); a fork with
  the listener open (t_unixfd's client inherits it, closes nothing);
  F_DUPFD_CLOEXEC and FD_CLOEXEC on descriptors around them.
- recvmsg with a msg_name (musl's resolver checks the answer came
  from the server it asked), getsockname after connect (Go, both
  UDP and TCP) and getpeername after connect (Go).

1.5 Files read for the network:

| file                          | who   | if absent             |
|-------------------------------|-------|-----------------------|
| /etc/hosts, /etc/resolv.conf  | mr wg | musl: no DNS server,  |
|                               | gc    | 127.0.0.1 assumed     |
| /etc/nsswitch.conf            | gc    | ENOENT; Go: files,dns |
| /proc/net/dev                 | if    | ifconfig exits 1      |
| /proc/net/if_inet6            | if    | no inet6 lines        |
| /proc/net/route               | rt    | route exits 1         |
| /proc/net/{tcp,udp}{,6}       | rt    | netstat prints none   |
| /proc/sys/net/core/somaxconn  | gs    | Go: 128 (SOMAXCONN)   |

1.6 On this kernel today (survey.sh OUTDIR KERNEL, the same image
less strace and the modules, init=/bin/sinit): every socket call is
ENOSYS (the dispatcher's line "syscall: 41 is not implemented",
socket), and each program stops at its first: ifconfig, route,
nslookup, wget, nc, telnet: "socket(AF_INET,...): Function not
implemented"; ip: the same for AF_NETLINK; ping: "can't create raw
socket"; t_resolv: getaddrinfo's "System error" (EAI_SYSTEM: musl's
resolver socket refused); httpget: "dial udp 127.0.0.1:53: socket:
function not implemented"; httpserve: "listen tcp :8080: socket";
t_unixfd: unlink (87) and bind ENOSYS; route and ifconfig also find
no /proc. setitimer (38) is ENOSYS too: wget's timeout would not
fire here. No kernel message but the dispatcher's ENOSYS lines. A
finding on the way, outside this grain: this kernel panics at boot
on an image with no /etc/motd ("panic: mount selftest: the lookups
before a mount", arch/x86_64/boot/start.c's mount_selftest, which
walks /etc/../etc/motd); the survey's image carries one.

1.7 The smallest set. One real program doing one real thing, by
address (no resolver): busybox wget of the host's page needs socket
(AF_INET, SOCK_STREAM, 0), a blocking connect, writev, read (and
poll once its body is longer than one read), fcntl O_NONBLOCK on the
socket, ioctl answering ENOTTY, close. Add UDP and recvmsg with a
msg_name, bind, sendto with MSG_NOSIGNAL and poll with a timeout,
and every lookup by name works for musl's programs (wget by name,
t_resolv, nc and telnet by name). Add SOCK_NONBLOCK, EINPROGRESS,
SO_ERROR, getsockname, getpeername and epoll with EPOLLET and
EPOLLRDHUP, and Go's net/http client works. Add bind, listen and
accept4, and Go's server and nc -l. What none of the network
programs needs: AF_UNIX, AF_NETLINK (ip only), raw sockets (ping
only), the SIOCGIF ioctls and /proc/net (ifconfig, route, netstat),
the multi-message calls.


2. The design space
-------------------

The shape: a socket is a file (files/vfs.h's struct file, its ops a
new file_ops table), so read, write, readv, writev, close, dup, fork,
fcntl's status flags, poll and epoll reach it through the descriptor
table as they reach a pipe; the socket calls (41 to 55, 288 accept4)
are new arms of syscall/dispatch.lean that find the file and call
socket ops. Each op that needs the stack becomes a request to netd;
the kernel holds, per socket, an id, its family and type, a status
word of flags and the readiness word below, and nothing of TCP.

(a) The transport between the kernel and netd.

Reuse the fuse connection. files/fuse.lean's connection (PLAN.md,
u1c, u1c2) carries bytes and knows no opcode: a sender's request
(opcode, a 64-bit node id, at most FUSE_ARG_MAX bytes) waits in one
of FUSE_REQ_MAX slots, a reader takes it whole, a reply names it by
its unique id, the abort answers every waiter; proved of every
state, any number of CPUs, under SC and x86-TSO (no plain store):
take_once, reply_once, reply_exact, no_orphan, abort_covers,
no_lost_wakeup_sender and _reader, a fatal signal ending a wait.
That is the request and reply half of a socket's transport as it
is. Recommended: a second device, /dev/netsock (the misc major, a
minor of this kernel's own), whose open makes a connection by the
same program and marks it mounted at once; one open at a time
(EBUSY to a second while the first lives), the kernel keeping the
one connection as the network's; requests framed as FUSE's (the
40-byte in header: opcode, unique, the socket id in nodeid, uid,
gid, pid; the 16-byte out header), opcodes of netsock's own. The
emitted program and its theorems serve unchanged: what is new is a
connection's kind (fuse or netsock), read by the glue at open, and
the opcodes, which the connection never reads. A new queue is not
worth its proof: it would be u1c again.

Unsolicited events. The fuse queue is request and reply only; a
socket's readiness changes (data arrives, the send buffer drains, a
connection completes or is accepted, the peer closes, a reset) at
netd's moment, not the kernel's. Three ways:

| how                       | kernel text          | cost             |
|---------------------------|----------------------|------------------|
| a notification: a write   | a notify path in the | one write by netd|
| of unique 0 (FUSE's own   | glue before the slot | per change; no   |
| notify form), body: the   | lookup; the readiness| slot held        |
| socket id, a sequence     | word's program (new, |                  |
| number, the event mask    | proved, small)       |                  |
| a standing request per    | none new             | a slot per socket|
| socket that netd answers  |                      | for its life: 64 |
| at a change               |                      | sockets at most  |
| polled: the kernel asks   | none new             | a request in     |
| at each poll              |                      | every poll; a    |
|                           |                      | poll that sleeps |
|                           |                      | must ask again   |

Recommended: the notification. FUSE reserves unique 0 with a notify
code in the error field for the daemon's notifications, and u1c's
glue refuses them today (EINVAL); netsock's glue takes NOTIFY_READY
(the id, a sequence number netd increments per socket, the mask:
IN, OUT, RDHUP, HUP, ERR, and for a listener IN meaning a connection
waits) and gives it to the readiness word, refusing (ENOENT) an id
that names no socket of this connection and ignoring a sequence not
newer than the word's. The standing request is out at 64 sockets;
asking in poll is refused by (b).

Data. Copied through the messages with a bound, recommended first:
SOCK_IO_MAX = FUSE_IO_MAX (4096) bytes of payload a message, a send
of more cut into requests of it (a stream send's count is the bytes
netd took; a datagram over it is EMSGSIZE until the bound is
raised), a recv asking for at most it. The argument bound
FUSE_ARG_MAX (2048) is raised to carry a SEND (u1f must raise it for
WRITE in any case, PLAN.md u1c2's (3)). The file layer hands a
stream file chunks of SYS_WRITE_MAX (256 bytes) today (syscall/
ABI.md, read and write); a socket must take the pipe's staged path
instead (files/rw.lean's stage: a frame for the call, pieces of the
file's size through it), or a 4 KB write is sixteen round trips.
Counted, per call, with netd's reader already waiting in its read
(go-fuse's way, several threads reading):

| per call            | copies          | sleeps and wakes        |
|---------------------|-----------------|-------------------------|
| send of n <= 4096   | user to stage;  | the caller's sleep and  |
|                     | stage to netd at| wake; netd's reader     |
|                     | its read; netd's| woken; 4 crossings: the |
|                     | own into its    | call, netd's read       |
|                     | send buffer: 3  | return, its write, the  |
|                     |                 | call's return           |
| recv, data waiting  | netd's out of   | the same, after a       |
|                     | its buffer; its | readiness wait if none  |
|                     | reply into the  | was there               |
|                     | stage; stage to |                         |
|                     | user: 3         |                         |
| Linux, either       | 1               | none on the fast path   |

A received segment also crossed /dev/net0 once before that (a frame
read, n1j: one copy). With netd on another CPU the wakes are
cross-CPU wakes, not switches on the caller's CPU.

A shared ring per socket instead: the caller's bytes copied once
into a ring netd maps, netd reading them in place, a doorbell for
each side. One copy and no round trip for a send that fits; but a
proved ring of the virtqueue's kind (devices/virtio/virtq.lean) per
socket, memory per socket whether used or not, the ring's frames
mapped into netd and never into anyone else's space, and netd's
untrusted indices bounded on every read. Recommended later, if a
measured program is bound by the round trip; the request form is
what the first programs need and what the queue already proves.

(b) Blocking and readiness.

Where the bit lives: in the kernel, a readiness word per socket
(the mask and the sequence of netd's last notification, and a
generation for epoll's edge-triggered registrations, files/vfs.h's
gen op), written only by a notification (and by the abort, which
writes every socket's word ERR|HUP|IN|OUT once). poll, ppoll and
epoll read it through the socket's poll op and never ask netd: a
poll that sent a request would sleep on netd inside the poll scan,
which files/pollscan.lean's loop must not do. netd never holds a
request: every request is answered at once, with EAGAIN or
EINPROGRESS where the operation is not done, so a slot is held for
a round trip only, not for a socket's wait.

| call                   | the kernel's part                         |
|------------------------|-------------------------------------------|
| recv, non-blocking     | IN clear in the word: EAGAIN, no request. |
|                        | Set: RECV; netd's EAGAIN (a stale bit)    |
|                        | is returned as EAGAIN                     |
| recv, blocking         | wait on the word for IN (or RDHUP, HUP,   |
|                        | ERR), then RECV; netd's EAGAIN: wait again|
|                        | for a newer sequence                      |
| send, blocking         | SEND; a short count or EAGAIN: wait for   |
|                        | OUT, send the rest                        |
| connect, blocking      | CONNECT (netd answers EINPROGRESS or 0);  |
|                        | wait for OUT or ERR; GETERR for SO_ERROR  |
| connect, non-blocking  | CONNECT's answer, EINPROGRESS returned    |
| accept                 | wait for IN on the listener (blocking) or |
|                        | EAGAIN; ACCEPT with a new socket's id the |
|                        | kernel made; netd's EAGAIN as for recv    |
| poll, epoll            | the word; epoll's edge by its generation  |

The no-lost-wakeup statement. eventfd's (files/eventfd_inv.lean:
no_lost_wakeup_reader and _writer, owe_paid) and netdev's are of a
word the kernel's own writers change; here the writer is the
notification's handler, running in netd's write. The statement
carries over with netd as the source: in every reachable state, a
thread blocked on a socket's word, its wait word the value it read
unchanged, has no event of its mask in the word unless a
notification or the abort is between its store and its wake (an
owed wake that will be paid); and epoll's no_lost_wakeup (files/
epoll_wake.lean) holds for a socket as for any file with a gen.
What it cannot say: that netd notifies. If netd never sets IN, a
blocked reader waits; that is netd's to get right, as a FUSE
daemon's answers are its own.

What the kernel may assume of netd: nothing. Every reply is checked
against its request (the length the opcode's, a count at most what
was asked, an error in (-512, 0], a new socket's id one the kernel
gave, an address's family and length the socket's); a notification
names a socket of this connection or is refused; a check that fails
is EIO to the caller, never a panic and never a write outside the
caller's buffer (the fuse layer's cap is checked already: u1c's
"what a misbehaving daemon cannot do"). A wrong answer is an error
or a wait, each killable, none holding a lock; a stale readiness
bit costs one round trip and an EAGAIN, which Linux allows too (a
poll's readiness is a hint: a read after it may still be EAGAIN on
a socket whose data another reader took).

(c) netd's side.

The server loop: several goroutines reading /dev/netsock with
blocking reads (go-fuse's shape), each request answered by a
handler that never blocks. Per socket, gVisor's tcpip.Endpoint
directly (pkg/tcpip: Read, Write, Connect, Bind, Listen, Accept,
SetSockOpt, all non-blocking, with a waiter.Queue whose entries fire
on readiness); a waiter entry per socket writes the notification.
This is the layer gVisor's own sentry puts its socket system calls
on (pkg/sentry/socket/netstack), not gonet, whose net.Conn is
blocking and would need a goroutine per socket held in a read.

Which stack a socket reaches. netd has two (doc/netd.md): the outer
one on the wire (the DHCP lease, unauthenticated), the inner one
the overlay's (Nebula's certificates). Recommended: connect and
sendto choose by destination (the overlay's network, from the
node's certificate, to the inner stack; anything else to the
outer); bind to a given address picks the stack that holds it; bind
to INADDR_ANY, and a listener on it, binds the inner stack only (a
service is not offered on the underlay unless a program names the
outer address); SO_BINDTODEVICE with netd's names for the two
("eth0", "nebula1") picks one, anything else ENODEV. Loopback: the
outer stack gains gVisor's loopback NIC so 127.0.0.1 between two
programs works (nc -l and its client, the resolver's 127.0.0.1 when
resolv.conf names none); and netd answers DNS on 127.0.0.1:53
itself, forwarding to the lease's servers (dns.go has the client),
so musl and Go read an /etc/resolv.conf of "nameserver 127.0.0.1"
whatever the lease says.

netd dying with sockets open: its last close of /dev/netsock aborts
the connection (fuse_abort: every queued and every read request
answered ENOTCONN, abort_covers), and the abort sets every socket's
word dead; every waiter on a word wakes; every later call on an old
socket fails, ECONNRESET for a connected stream, ENOTCONN otherwise,
close succeeds. A netd started again opens a new connection; old
sockets stay dead (their ids are the old connection's). With no
netd, socket(AF_INET) is EAFNOSUPPORT, as a kernel without the
family answers.

netd's own network must not go through the layer it serves: it
reads frames from /dev/net0 and its stacks are in its process
(doc/netd.md: "there is no socket of the kernel's anywhere in it"),
but a Go call in netd that reached the kernel's socket (a net.Dial
not over gonet, a library's lookup) would be a request to itself.
Recommended: socket(AF_INET or AF_INET6) from the process holding
/dev/netsock is EAFNOSUPPORT, so such a call fails at once instead
of waiting on its own server.

(d) AF_UNIX, AF_NETLINK and raw sockets.

AF_UNIX needs no daemon and no protocol: a stream socketpair is two
of the proved pipe's rings (files/pipe2.lean) in one object, a
datagram socketpair a record ring (FILE_RECORD's shape), and
SCM_RIGHTS moves file references from one process's table to a
message and into another's (the descriptor table's install,
files/fdg.lean). It is native in the kernel or nowhere: a daemon
would add a round trip for nothing. Names in the filesystem need a
socket inode on a writable filesystem (none here but FUSE's, PLAN.md
u1a's question (5)); Linux's abstract names ("\0name", no inode)
need none. Descriptor passing brings Linux's one hard part, a cycle
of sockets in flight holding each other (net/unix/garbage.c):
refusing to pass an AF_UNIX socket at first (the cycle's only way)
removes it, at the cost of programs that pass sockets (rare; none
measured). Wanted in the first cut: no. None of the network
programs measured made one; the demand is local (below, section 5).

AF_NETLINK (busybox ip; Go's net.Interfaces, which Nebula's
lighthouse code calls on Linux, doc/net-survey.md): answered by
nothing at first, EAFNOSUPPORT, the reference kernel's error for a
family it was built without; ip then prints "Cannot open netlink
socket". Later, read-only NETLINK_ROUTE dumps (RTM_GETLINK,
GETADDR, GETROUTE) could be requests to netd, which knows its
stacks' NICs, addresses and routes. Raw sockets: a type not served
is ESOCKTNOSUPPORT and a protocol not served EPROTONOSUPPORT, the
reference kernel's answers (net/ipv4/af_inet.c, inet_create) when
no handler is registered, so a program falls back where it can;
ping is the one user (raw ICMP only, busybox has no ping-socket
path); gVisor serves ICMP endpoints, so a later grain can forward
SOCK_RAW IPPROTO_ICMP and SOCK_DGRAM IPPROTO_ICMP (Linux's ping
sockets) to netd. The SIOCGIF ioctls likewise (netd answers from
its NICs), with ifconfig still stopped by /proc/net/dev's absence.

(e) What "just keep the kernel API" cannot mean.

The numbers, the structures, the errors and the descriptor's
behaviour can be Linux's; the stack is gVisor's, in netd, so what a
program sees differs where the stack shows through:

- Socket options with no meaning or another meaning in netstack:
  SO_RCVBUF and SO_SNDBUF (gVisor's own limits and doubling rule),
  SO_PRIORITY, SO_MARK, IP_TOS beyond its value, TCP_CONGESTION
  (gVisor's reno and cubic only), TCP_INFO's fields (gVisor fills
  some), SO_REUSEPORT (gVisor balances by its own hash, not
  Linux's), IP_TRANSPARENT, IP_FREEBIND. Accepted and stored, or
  ENOPROTOOPT, each decided by netd and listed in syscall/ABI.md.
- /proc/net (ifconfig, route, netstat read it): absent, there is no
  /proc; and if made, its numbers would be netd's.
- The SIOC ioctls: none at first; read-only from netd later;
  SIOCSIF* (configuration) never through a socket: netd's
  configuration is its own file.
- Interfaces: a program sees no eth0 or lo in the kernel; their
  names are netd's, and the overlay's is the inner stack's.
- Timing: every call is a round trip to a process, so latency per
  call is a scheduler's, and a busy netd delays every program.
  Retransmission and keepalive timers are gVisor's.
- IPv6, multicast, MPTCP, SCTP, AF_PACKET, zero-copy (MSG_ZEROCOPY,
  sendfile, splice into a socket): absent at first, each its error.
- Ephemeral ports, initial sequence numbers, window sizes: netd's.
- SO_PEERCRED, SCM_CREDENTIALS on AF_INET: not Linux's either; on
  AF_UNIX the kernel's.

What the differential test can compare (test/diff's way, with QEMU's
user network and a host-side peer as test/netd/run.sh has, the
reference kernel's own stack on its eth0 against netd here): each
call's result and errno, the bytes a stream carries in order, the
datagrams a DNS exchange carries, a connection refused (ECONNREFUSED)
and a peer's close (read 0, EPOLLRDHUP), the readiness a poll
reports once a state has settled. What it cannot: timing, which
ports and sequence numbers were chosen, how a stream is cut into
reads (a read's count is the stack's: a judge must read to the end
and compare the bytes, not the counts), window and buffer sizes,
the options' effects, anything under /proc. A judge prints what a
program would act on and nothing the stack chooses.

(f) Security.

Every process may open a socket, as on Linux; there is one user
today (root), so nothing narrows it. netd sees every program's
traffic in the clear before Nebula encrypts it and every name it
looks up: it is trusted by every program as Linux's stack is, and
it runs as an ordinary process the kernel does not trust (b). Who
may bind a port under 1024: on Linux, CAP_NET_BIND_SERVICE; here
every caller is root, so anyone; the request's header carries the
caller's uid, gid and pid (FUSE's in header has them), and netd can
apply a rule when credentials exist. The pid is the kernel's, so
netd may log or refuse by it, but a pid is reused and is no
credential. Who may be netd: the open of /dev/netsock, root only
once there are users (its mode 0600 in the manifest), and one at a
time. A socket's data never passes through another program: the
kernel delivers a reply only to the request's own sender (reply_
exact), and a notification only to the socket it names.

(g) What each choice costs in kernel text. Yardsticks from the tree:
files/fuse.lean is 219 instructions (fuse_inv.lean 970 lines,
fuse_step.lean 1195), files/eventfd.lean 89, files/epoll.lean 237;
trusted files/fuse_glue.c is 705 lines, files/netdev_glue.c 386;
u1d's mount and umount2 were two dispatch cases and five copy
sites. Estimates, not measurements:

| choice                  | proved (emitted)      | trusted C        |
|-------------------------|-----------------------|------------------|
| transport: the fuse     | none new: fuse.lean   | a kind at open,  |
| connection again        | as it is              | a minor: ~30     |
| transport: a new queue  | u1c again: ~200       | ~700, its glue   |
|                         | instructions and its  |                  |
|                         | ~2000 lines of proof  |                  |
| readiness word, notify  | sock.lean: ~100 to 150| the notify's     |
|                         | instructions, of      | decoding: ~100   |
|                         | eventfd's kind        |                  |
| socket table (id, epoch)| ~100 instructions, of | alloc, free: ~80 |
|                         | the fd table's kind   |                  |
| the socket file and ops | none                  | sock_glue.c:     |
|                         |                       | ~800 to 1200     |
| the calls (41..55, 288) | dispatch.lean: ~15    | ~200 of argument |
|                         | cases, a copy site per| decoding         |
|                         | address and option    |                  |
| a ring per socket       | a ring of virtq.lean's| the mapping into |
| instead of copies       | kind (404 lines) and  | netd, the frames:|
|                         | its indices' checks   | ~300             |
| AF_UNIX native          | the pipe's rings      | ~400: names, the |
|                         | reused; descriptors in| cmsg's decoding  |
|                         | flight: ~150 new      |                  |
| asking netd in poll     | none, and refused (b) | -                |

So the recommended layer is about 250 to 400 new proved
instructions and 1200 to 1600 lines of trusted C, against the
reference kernel's net/core, net/ipv4 and net/unix (well over
100000 lines, all of which this kernel leaves to netd or does
without). netd's side (netsock.go, the server loop) is Go outside
the kernel: an estimated 600 to 900 lines.


3. The grains
-------------

Smallest useful first; each a session's work, its judge a program
that agrees with the reference kernel. test/netd/run.sh is the
harness for every network grain (it already boots this kernel with
netd first, and the reference kernel with an AF_PACKET stand-in,
behind QEMU's user network with host-side peers); it gains an init
that starts netd and then the probe, and a case per grain.

n2b (larger model; two sessions, the kernel's part first) TCP, one
real program: busybox wget of the host's page by address. Kernel:
/dev/netsock as a second connection of files/fuse.lean's program
(the emitted fuse.c unchanged; its kind chosen at open); files/
sock.lean -> sock.c, the readiness word (a notification's store
under a sequence check, the generation, the wake, the abort's dead
word; proved: no lost wakeup for a reader of the word, owe_paid, a
stale sequence changes nothing, the abort covers every socket,
under SC and TSO by the fuse program's way of no plain store), and
the socket table (an id to a socket, the id's epoch so a reused
slot's old id is refused); trusted sock_glue.c: the socket file's
ops (read, write by the pipe's stage, poll, gen, release sending
CLOSE with no reply, ioctl ENOTTY), the opcodes' encoding, every
reply's check; syscall/dispatch.lean's arms for socket (AF_INET,
SOCK_STREAM, protocol 0 or IPPROTO_TCP; SOCK_CLOEXEC and
SOCK_NONBLOCK), connect (blocking and not) and getsockopt SO_ERROR,
each address copied in with its site. netd: user/go/netd/netsock.go,
the server loop on the outer stack's TCP, its loopback NIC. Judge:
test/netd/run.sh's new case, busybox wget -O - of a page from the
host's http.server at 10.0.2.2, the bytes compared with the
reference kernel's run (which wgets over its own stack); and test/
boot, a C stand-in for netd (user/t_netsock.c over /dev/netsock, a
forked child connecting) as t_fusedev is for FUSE, judging the
kernel's half alone: a request and its reply, a notification
waking a blocked reader, a stale one ignored, netd's close waking
every waiter with ECONNRESET. Emitted and proved: sock.c; fuse.c
reused. Trusted: sock_glue.c, the new dispatch glue. Waits on
nothing.

n2c (smaller model) UDP and names: SOCK_DGRAM, bind, sendto,
recvfrom, sendmsg and recvmsg with msg_name (one iovec at first),
connect on UDP, getsockname, getpeername, MSG_NOSIGNAL; SO_BROADCAST
and SO_REUSEADDR accepted (netd's answer); netd's DNS on
127.0.0.1:53. Judge: wget by name, t_resolv (moved to user/ as a
judge then), nslookup, against the reference kernel with a resolver
of the judge's on both sides. Waits on n2b.

n2d (smaller model) Go's net/http client: SOCK_NONBLOCK throughout,
EINPROGRESS and SO_ERROR, epoll with EPOLLET and EPOLLRDHUP on a
socket (gen), TCP_NODELAY and the keepalive options passed to netd;
AF_INET6 EAFNOSUPPORT and IPPROTO_MPTCP EPROTONOSUPPORT, so Go
takes IPv4 and plain TCP (measured above to be its fallbacks).
Judge: httpget of the host's page. Waits on n2c (Go resolves
localhost and names through UDP).

n2e (smaller model) Servers: bind, listen, accept and accept4, a
listener's IN, shutdown; the stack chosen by (c)'s rule. Judge:
httpserve and nc -l, each reached from the host's Nebula over the
overlay (test/netd/fetch.py's way), and nc's shutdown at stdin's
end. Waits on n2d.

n2f (larger model) AF_UNIX: socketpair (stream and datagram) and
SCM_RIGHTS of any file but an AF_UNIX socket, SO_PEERCRED, MSG_
CMSG_CLOEXEC; then abstract names (bind, listen, connect, accept on
"\0name"); paths when a writable filesystem exists. Proved: the
pair's rings (the pipe's theorems), a descriptor in flight held
once and installed once or released at the last close. Judge:
test/diff (no network: the reference kernel and this one agree
line by line), t_unixfd moved to user/ with its path case behind a
writable filesystem. Waits on nothing; wanted by fusermount and
syslog (section 5), not by the network programs.

n2g (smaller model) What is left of section 1: SIOCGIF ioctls and
read-only NETLINK_ROUTE dumps answered by netd (ip, Go's
net.Interfaces), raw and datagram ICMP for ping, IPv6 when netd
has it. Judges: ip addr, ping. Waits on n2e.


4. Questions for the owner
--------------------------

(1) The transport: /dev/netsock as a second instance of the proved
fuse connection, readiness by netd's notifications into a kernel
word, data copied through messages of 4096 bytes (recommended: no
new queue to prove, the readiness word a program of eventfd's size,
three copies a call where Linux makes one), or a shared ring per
socket (one copy, a new ring proof per socket's memory).

(2) netd never holds a request: every wait is on the kernel's
readiness word, so a slot is held only for a round trip and 64
slots serve any number of sockets (recommended), or netd holds a
blocking call's request until it can answer (a simpler netd, at
most 64 blocked calls in the whole system).

(3) Which network a socket reaches: connect by destination (the
overlay's network to Nebula, the rest to the underlay), a listener
on INADDR_ANY on the overlay only, the underlay by naming its
address or SO_BINDTODEVICE (recommended: nothing is served on the
unauthenticated underlay unless a program asks for it), or every
listener on both.

(4) The first cut's families: AF_INET stream and datagram only;
AF_INET6 EAFNOSUPPORT, IPPROTO_MPTCP EPROTONOSUPPORT, AF_NETLINK
EAFNOSUPPORT, raw EPROTONOSUPPORT, each the reference kernel's
answer when it lacks the thing and each one Go or busybox falls
back from where it can (recommended).

(5) AF_UNIX: native in the kernel (no daemon), after the network
grains, socketpair and SCM_RIGHTS first (what fusermount and a
local helper's hand-back need), abstract names next, paths when a
writable filesystem lands (recommended), or before them.

(6) Policy: none in the kernel at first: any process opens sockets
and binds any port (one user, root), netd sees the uid, gid and pid
of every request and may refuse (recommended), or a kernel rule now
(low ports to uid 0) ahead of users existing.


5. The client library, and AF_UNIX for its own sake
---------------------------------------------------

The C client library of n1a's Q1 (doc/netd.md, the last section) is
not needed: with socket(2) in the kernel, musl's own socket,
connect, getaddrinfo and the rest run unchanged, busybox is not
rebuilt, and Go's net package (which never calls libc) works, which
no library could have given it. The daemon side planned for it (an
AF_UNIX listener at /run/netd.sock, a socketpair handed back per
connection, a goroutine pair copying) is replaced by (c)'s server
loop. doc/netd.md's section is superseded by this survey's design
once a grain lands; until then it stands as the record of the plan.

AF_UNIX with SCM_RIGHTS is still wanted, for other programs:
go-fuse's default mount runs fusermount, which hands /dev/fuse back
over a socketpair by SCM_RIGHTS (doc/fuse-survey.md 1.1, measured:
gofusermount stopped at the missing helper); musl's syslog(3) writes
SOCK_DGRAM to /dev/log; Nebula as shipped has a control socket
(configurable away); and any local daemon (an ssh-agent, a service
manager's notify socket) speaks over one. None is in the first
network cut; n2f is that grain, judged by test/diff with no network
at all.
