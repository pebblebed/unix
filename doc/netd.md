netd, this system's network (PLAN.md, n1k; DHCP and DNS, n1m; the
kernel's sockets, n2b; datagrams, names and DNS for programs, n2c).

One Go program, user/go/netd, that owns the frame device and is a
Nebula node. The kernel gives it Ethernet frames (/dev/net0, n1j);
everything above the frame is netd's:

    /dev/net0 (one frame a read, one a write; files/netdev*)
      -> the outer stack: gVisor's netstack on fdbased, an IPv4
         address and default route from a DHCP lease or given, ARP
         and ICMP (outer.go, dhcp.go), a resolver (dns.go), TCP and
         a loopback NIC (127.0.0.1/8) for the kernel's sockets
      -> Nebula's outside: a udp.Conn on that stack's UDP (gonet),
         made by the listener factory nebula.patch adds (udpconn.go)
      -> Nebula v1.12.0, the noise handshake, the tunnels
      -> Nebula's inside: its `service` package, a second netstack
         holding the overlay address (main.go)

    /dev/netsock (the kernel's socket layer, files/sock*; the wire
    is doc/netsock.md)
      -> netsock.go: every socket(2) call of every other program,
         answered on the outer stack or the inner one, as route.go's
         rule chooses

On the overlay the daemon answers ping (the inner stack's own
echo), serves a line on a TCP port, and can be asked to fetch a
line from a peer's port and print it. Its own traffic (Nebula's UDP,
DHCP, DNS) is made on the stacks directly, never through a socket of
the kernel's: a socket(2) of the process that holds /dev/netsock is
refused (EAFNOSUPPORT) so that it cannot wait on its own service.


Building
--------

    user/go/netd/build.sh [OUT]       default build/netd/netd

The Go toolchain is the module proxy's (HACKING.md, "Go programs"):
go1.27.4 by GOTOOLCHAIN, static, linux/amd64, cgo off. build.sh asks
the proxy for Nebula's module at NEBULA_VERSION (v1.12.0, the version
nebula.patch applies to), copies it to build/netd/nebula, applies the
patch there, and builds; go.mod's `replace` names that directory, and
go.sum pins every other module. Nothing of Nebula's or gVisor's
source is in this repository, and nothing built is committed.

The build is Go's default: the image's 4382 file-backed pages are
under this kernel's EXEC_MAX_PAGES since n1k2 (8192). NETD_GCFLAGS,
if set, passes -gcflags (all=-l, inlining off, was the default while
the bound was 4096: PLAN.md, n1k, the first stop).

The patch (user/go/netd/nebula.patch, 143 lines, 56 of them changed,
six files; written to be offered upstream, no behaviour change
without a factory):

- udp/conn.go: `ListenerFactory`, the type of udp.NewListener, and
  `LocalAddrsLister`, an optional interface of a Conn that knows its
  own network's addresses.
- main.go: `MainWithListener`, Main with a ListenerFactory; Main is
  MainWithListener with nil, which is udp.NewListener as before.
- lighthouse.go: the addresses advertised to the lighthouse come
  from the Conn when it is a LocalAddrsLister, else from the host's
  interfaces (netlink) as before.
- nicfinder/nicfinder.go: `FilterAddrs`, the same loopback,
  link-local and allow-list filtering for a list of addresses.
- service/service.go: `Service.Stack`, the overlay's netstack, so
  that a socket the kernel forwards is a tcpip.Endpoint there with
  its waiter queue (gonet's net.Conn blocks; n2b added it).
- udp/udp_linux.go: NewUDPStatsEmitter's `.(*StdConn)` assertion
  checked, so a factory's Conn gives no SO_MEMINFO gauges instead of
  a panic when stats are on.


Starting
--------

netd is meant to be the first thing that runs: the judge boots this
kernel with `init=/bin/ninit` in an image of its own (test/netd/
run.sh writes build/netd-judge/manifest and netd.cpio), and ninit
starts netd and then the programs that use its sockets, since this
system has no service manager and the gate's image does not carry
netd (the gate has no Go toolchain). With no arguments it reads
/etc/netd/netd.conf. It never exits on its own; an error before
Nebula is up ends it. It serves /dev/netsock once Nebula is up, so
the overlay's network is known before the first connect; until then
socket(2) answers EAFNOSUPPORT, as with no daemon.

The configuration is flags, or the same names one a line in the
-config file ("name value", # comments), the command line winning:

| flag    | default              | what                              |
|---------|----------------------|-----------------------------------|
| config  | /etc/netd/netd.conf  | the file of flags                 |
| dev     | /dev/net0            | the frame device, or packet:IFNAME|
|         |                      | (an AF_PACKET socket, Linux only),|
|         |                      | or none: the loopback alone       |
| addr    | (none: DHCP)         | the outer stack's address, static |
| gw      | (none)               | its gateway, with addr only       |
| dns     | (none: the lease's)  | DNS servers, addr[:port], commas; |
|         |                      | used over the lease's when given  |
| dhcp-lease | 0 (the server's)  | the longest lease kept: a longer  |
|         |                      | one is renewed as if this long    |
| nebula  | /etc/netd/nebula.yml | Nebula's own configuration; none: |
|         |                      | no Nebula, sockets at once        |
| dns-serve | 127.0.0.1:53       | where the kernel's sockets are    |
|         |                      | answered DNS (the outer stack);   |
|         |                      | "" nowhere                        |
| serve   | 7000                 | overlay TCP port of the line, 0 no|
| line    | hello from netd      | the line served                   |
| fetch   | (none)               | overlay host:port to read a line  |
|         |                      | from and print                    |
| netsock | /dev/netsock         | the kernel's socket device; ""    |
|         |                      | serves none                       |

Nebula's file is its usual YAML, read by Nebula's config package,
with what this outside implies: `tun` is ignored (the inside is the
service package's user device); `listen.host` is 0.0.0.0 or an IPv4
address of the outer stack (it is IPv4 only); `static_host_map`
names peers by outer addresses or names, which the outer stack
routes through the gateway and resolves (below); `pki` names files
in the image. netd prints the time it reads at start: certificates
are checked against it (s2a's clock).

QEMU's user network, as the judge uses it: QEMU's DHCP server gives
netd 10.0.2.15/24, the router 10.0.2.2 and the DNS server 10.0.2.3,
a lease of a day (fixed in QEMU's slirp, no option sets it; the
judge's -dhcp-lease 20s makes netd renew at 10 s). A UDP datagram
to 10.0.2.2:P leaves QEMU from the host's loopback to 127.0.0.1:P,
where the host's Nebula listens (P 4242) or the judge's DNS
responder (P 10053), and the answer comes back through slirp's
mapping of that flow. So the guest dials out and is reached only
through the tunnel it made. QEMU's DNS at 10.0.2.3 serves no name
of its own: it forwards every query to the host's resolver, so the
judge does not use it.


The address and names
---------------------

With no -addr netd asks for a lease (dhcp.go, RFC 2131, small and
plain; no library: none in Go is maintained for a gonet connection,
and the client is the four messages and three timers). DISCOVER and
REQUEST go from 0.0.0.0:68 to 255.255.255.255:67 with the broadcast
flag, on a UDP endpoint of the outer stack with broadcast on; the
stack holds 0.0.0.0 meanwhile (gVisor routes a broadcast only from
an address its NIC has). The ACK's address and mask, its router and
DNS servers are applied: the address replaces 0.0.0.0, the routes
are the subnet's and the default through the router. Then, at T1
(the lease's, or half of it), a REQUEST unicast to the server
(RENEWING), sent again at half the time left; at T2 (or seven
eighths) broadcast (REBINDING); at the lease's end the address is
dropped, 0.0.0.0 again, and discovery begins again. A NAK drops it
at once. Not done: INIT-REBOOT (no address is remembered across
boots), DECLINE (no ARP probe of the offered address), RELEASE,
relay agents, and the other options (domain, MTU, static routes).
Nebula runs on through a loss: its listener is the stack's any
address, and its own addresses are read from the stack each time
the lighthouse is told.

The resolver (dns.go) is Go's own (net.Resolver, PreferGo) with a
Dial over the outer stack's UDP to the -dns servers or else the
lease's, in turn; it is net.DefaultResolver, which is what Nebula
uses for a name in static_host_map (again every static_map.cadence,
30 s) and in lighthouse.advertise_addrs. netd looks up the
static_host_map names once itself before Nebula starts, and prints
them. No /etc/resolv.conf or /etc/hosts is read in the image (there
is none). UDP only: an answer too long for a datagram fails.

DNS for programs (n2c). netd answers on the outer stack's
127.0.0.1:53 (-dns-serve), which is where a program's resolver sends
its queries through the kernel's sockets when /etc/resolv.conf says
"nameserver 127.0.0.1": musl's getaddrinfo, busybox's nslookup,
Go's resolver. Each query is forwarded whole to the same servers
the daemon's own resolver uses (-dns, or the lease's), in turn, three
seconds each, and the answer whole back; netd parses only the id,
for the SERVFAIL it answers when no server does (with -dev none
there is none). It caches nothing and serves no name itself.

Ubuntu 24.04 glibc opens a nonblocking UDP socket and sets
IP_RECVERR before connecting to the forwarder. The kernel stores
the option but provides no extended error queue. The Ubuntu and
Debian network boots also set "options single-request" in
/etc/resolv.conf. This sends A and AAAA queries in sequence on
the same socket because sendmmsg is unavailable.


What it trusts
--------------

- The kernel's frame device: a read is one whole received frame, a
  write one whole frame sent (n1j's theorems and its trusted glue),
  and a writev one frame of all its iovecs (n1j2), so netd runs
  fdbased with its default options.
- getrandom for every key and nonce (Nebula's handshake, gVisor's
  TCP sequence numbers): n1g's generator and its RDSEED axiom.
- The clock, for the certificates' dates.
- Nebula v1.12.0 and gVisor at the version Nebula pins, as the
  module proxy serves them and go.sum's checksums (the checksum
  database's) pin them; and nebula.patch, read here.
- The files in the image: the CA's certificate, the node's
  certificate and private key. The image is the boot's, readable by
  the one program in it; the judge makes a new CA and keys at every
  run and keeps none.
- Not the outer network. ARP, ICMP and UDP on the outside are as on
  any host and unauthenticated; what crosses it inside a tunnel is
  Nebula's to protect (noise IX, the CA's certificates, its
  firewall, which the judge leaves open: any port, any host).
- Not the DHCP server, and yet it decides the underlay. Anything on
  the local segment can answer a DISCOVER first and give any
  address, any router and any DNS server; DHCP has no
  authentication here (none in the protocol as deployed). What
  Nebula's certificates protect all the same: a tunnel's peer is
  who the CA says (the handshake proves the key a certificate
  names), and what crosses the tunnel is encrypted and
  authenticated, so a false router or DNS server cannot read or
  change the overlay's traffic, nor be a peer. What they do not:
  the underlay's routing. A false router sees every datagram's
  outer addresses and timing, and can drop, delay or misdirect
  them (the overlay goes down, or slows); a false address or mask
  can cut netd off; a false lease can be ended early by a NAK.
- Not DNS. Answers are unauthenticated (no DNSSEC, no DNS over TLS),
  so whoever answers, or is between netd and the server, chooses
  where a named lighthouse or static host is on the underlay. That
  is the same exposure as a false router: the handshake with a
  wrong address fails, since only the real peer holds the key its
  certificate names; the cost is reachability, not the tunnel's
  secrecy. A name given as an address is not looked up.


The kernel's sockets
--------------------

The owner's question of 2026-11-16 ("can we just keep the kernel
API? socket(2) and all?") and answers ("Underlay by explicit
address, overlay by default"; "Policy is entirely in-daemon"):
unmodified programs call socket(2), the kernel's socket layer
forwards each call to netd over /dev/netsock (doc/netsock.md, the
wire; doc/sock-survey.md, the design), and netd holds every protocol
and every policy decision. The C client library of n1a's Q1, which
this section used to describe, is not needed.

netsock.go, the server (version 1.4 of the wire: AF_INET stream sockets
as client or server, and from n2c datagram sockets, bind, the names and
the options SO_REUSEADDR, SO_BROADCAST and SO_BINDTODEVICE). One
goroutine reads the device a request at a time and answers each at
once: INIT with
NOTIFY_INIT; SOCKET, CONNECT, GETSOCKOPT, SEND, RECV and
SHUTDOWN on gVisor's tcpip.Endpoint, whose calls never block (a connect
answers -EINPROGRESS, a recv or send that cannot proceed -EAGAIN); from
1.1 SETSOCKOPT, BIND, SENDTO, RECVFROM, GETSOCKNAME and GETPEERNAME, a
datagram socket being a UDP endpoint. Version 1.2 adds DG_SEND,
DG_RECV and DG_ABORT (doc/netsock.md section 10). netd keeps partial
datagrams by transfer id under the socket lock and makes one endpoint
call per datagram. CLOSE and DG_ABORT require no reply and ignore
unknown ids. Version 1.4 adds FIONREAD, using gVisor's
ReceiveQueueSizeOption for TCP and UDP. Opcodes above 20 get
-ENOSYS. Other requests for an
unknown id get -EBADF. A socket's endpoint is made at its
first bind, listen, connect or sendto, on the stack the
rule below picks, with the options set so far. A datagram
socket's readiness is live from SOCKET: OUT before it has an endpoint,
the endpoint's readiness after. One reader keeps a SOCKET's id in the
table before the next request is read, so a CLOSE always finds the
SOCKET it follows.

TCP servers use LISTEN (11) and ACCEPT (12) from minor 2. netd
advertises minor 3 to retain the option and peek extensions. LISTEN
uses the stack chosen at bind. An implicit bind or deferred wildcard
bind goes through chooseNetwork as a listener, so an unnamed listener
requires the overlay unless a device was selected. Explicit loopback
binds work without Nebula. Only EventIn contributes to a running
listener's mask. A read shutdown drains the queue and changes the mask
to OUT and HUP. A write shutdown leaves accept available.

ACCEPT takes the child id from the kernel, registers the endpoint's
own waiter queue and samples readiness under the child lock. The reply
carries this first sample along with the peer address. A failed reply
releases the endpoint immediately. A device disconnect stops the
notification workers and closes the remaining sockets and queues.

Readiness. Each endpoint's waiter queue has an entry that queues its
socket; a goroutine takes the queue and, per socket under its lock,
computes the mask (doc/netsock.md, 5). A connecting stream has
mask zero. A connected stream takes gVisor's readiness with ERR
shown only while an error is pending. When the mask changes, netd
draws the next sequence number and writes NOTIFY_READY. An answer
that changes the mask writes it the same way before the reply. Writes
the kernel
answers ENOENT (a socket closed, a caller killed) are dropped.

Which network (route.go, chooseNetwork). SO_BINDTODEVICE selects a
NIC first. The outer stack always has "lo" (NIC 2) and has "eth0"
(NIC 1) only with a frame device. For "nebula1" netd looks up the
NIC holding the certificate's IPv4 address on Nebula's stack. The
two stacks can use the same NIC number. An absent device gives
ENODEV and an incompatible local address gives EADDRNOTAVAIL.

netd sets gVisor's device option before binding the endpoint and
passes the NIC to connect for route selection. UDP registers the
receive NIC at bind or connect. To change or clear it later, netd
recreates the UDP endpoint on the same stack and port and reconnects
the peer if any. Datagrams queued on the old endpoint are lost.
A request to move an existing endpoint to another stack by device
name fails with EINVAL if the local address check passed.

Without a device binding an explicit local address selects its
stack. Listeners default to the overlay. A UDP bind to INADDR_ANY
with a nonzero port takes one endpoint at bind time (PEB-1113):
with Nebula up it receives on the overlay alone; with Nebula down
netd restricts the endpoint to the outer stack's loopback NIC
before binding (and clearing SO_BINDTODEVICE keeps that loopback
confinement). A wildcard must never open a service on the
unauthenticated wire: to serve on eth0 a program must name the
device or bind its address. To serve locally while Nebula is up,
bind 127.0.0.1 explicitly.

A client binding INADDR_ANY port 0 (musl's resolver makes one)
draws a port immediately, with an endpoint on the named device or
on the overlay if up and allowed. Otherwise a later device binding,
connect or sendto creates the endpoint. The first connect or sendto
selects by destination, keeping the port. Destinations in the
certificate's network use the overlay and all others use the outer
stack (doc/netsock.md, 9).

Policy (netsock.go, allow): every request but INIT and CLOSE passes
one function with its caller's uid, gid and pid (the header's), the
opcode and, from the connect on, the network chosen. For now it
allows everything; a refusal is answered with its errno and logged
("netsock: refused ...").

Bounds and pressure. At most nsMaxSocks sockets at once (the next
SOCKET is -ENFILE). Each outer-stack endpoint's send and receive
buffers start at tcpBufFirst and grow to tcpBufMax at most (the
inner stack's are Nebula's service's). A slow reader fills the
receive buffer and closes the TCP window; a full send buffer
answers -EAGAIN with OUT already cleared, and OUT returns as it
drains. Nothing is buffered outside gVisor's endpoints.

Robustness. A client that dies with sockets open: the kernel sends
their CLOSEs, and each endpoint is closed as close(2) would (an
orderly release). netd's death: the kernel ends the connection,
every old socket is dead and every waiter wakes (doc/netsock.md, 7);
a netd started again opens a new connection and begins with no
sockets. A netd with no /dev/netsock (the reference kernel, an
older kernel) logs it and runs on.

A CLOSE that never arrives. The kernel loses one when its sender is
dying while all 64 slots of the connection are taken; the kernel has
freed the id all the same, and ids are never reused. netd finds such
a socket by the kernel's answer: a NOTIFY_READY naming an id the
kernel no longer holds is ENOENT, and netd then releases the socket
as a CLOSE would and logs "netsock: socket ID is gone from the
kernel: released". A socket whose readiness changes is found at its
next change; one that is idle is found by the sweep, which every
nsSweep writes each socket's mask again under a new sequence number
(the kernel takes it as any notification; a blocked reader wakes,
finds the word unchanged but for the number, and sleeps again). So
a lost CLOSE holds its endpoint and its table entry for at most one
sweep, never for the life of the connection. A CLOSE that is late,
not lost, finds no id and is dropped.

The judges. user/go/netd's tests (go test, run by test/netd/run.sh
and on any Linux host): netsock_test.go is the kernel, on one end of
a SOCK_SEQPACKET pair whose other end is the server's device, with
peers on two gVisor stacks over loopback NICs (the outer stack's
setup, and an overlay holding 192.168.100.2/24): every opcode, the
errors of an unconnected socket, a refused connect (ERR with IN,
OUT and HUP; SO_ERROR once), shutdown, a CLOSE releasing the peer,
routing by destination, a flood of 4 MB to a peer that reads late
(-EAGAIN with OUT gone, every byte in order) and a hundred sockets
at once, a restarted server holding no old id, a lost CLOSE found
by the sweep (a device that answers ENOENT for a freed id), the
policy's refusal; every notification
checked (its sequence greater than the socket's last, its mask a
change, sent before the reply it concerns). route_test.go is the
rule, case by case. test/netd/run.sh boots with ninit as init, which
starts netd, waits until socket(2) is served, and runs busybox's
`wget -q -O - http://10.0.2.2:8080/index.txt` (the host's
http.server), `nc 10.0.2.2 7002` (a line from the host's loopback)
and, on this kernel, `nc 192.168.100.1 7001` (the host's overlay
line, through Nebula's inside); each output and exit status is
checked, and wget's and nc's compared with the reference kernel's
run (run.sh -linux, its own stack on a second NIC, kept in
build/netd-probes.linux). The busybox is test/netd/bbnet.sh's (the
survey's configuration, its network applets). On this kernel with
n2b's kernel half (a7a6b99), 2026-11-16: every check ok, PASS; wget's
page, nc's underlay line and the overlay's line through Nebula's
inside, each exit 0, wget's and nc's lines the reference kernel's.

Busybox nc calls shutdown(SHUT_WR) when its stdin (/dev/null) ends.
The socket layer forwards SHUTDOWN to netd, so the peer sees EOF
and nc can still read the reply. TestShutdown exercises that exchange.

The datagram half (n2c). netsock_test.go's TestDatagrams and
TestStreamNames: a fresh datagram socket's OUT before the SOCKET's
reply, its names, RECVFROM and SENDTO unbound (-EAGAIN,
-EDESTADDRREQ), BIND and its refusals (bound already, in use, not
local), the ephemeral bind keeping its port, a datagram cut
to the room asked with its whole length and source, an empty
datagram, CONNECT and the peer's datagrams, AF_UNSPEC forgetting
the peer, the options and their refusals, SO_REUSEADDR sharing a
port, a bind on the overlay's address; a stream socket's names
bound, then connected. TestBindAnyPort checks delivery with and
without Nebula and excludes traffic on a simulated eth0 in both
cases. user/t_udp.c in test/diff runs netd with
-dev none -nebula none on this kernel, the loopback alone, and its
lines are the reference kernel's; test/netd/run.sh's name probes
(t_resolv, nslookup, wget by name) run with the forwarder.

Socket options and stream peek (doc/netsock.md section 11)

sockopts.go keeps each socket's options under its mutex. It applies
them to a new endpoint and updates a live endpoint immediately.
TCP_NODELAY inverts gVisor's delay option. Keepalive timers and
probe count use the TCP endpoint options. The socket options hold
keepalive enable, reuse port, linger and the buffer sizes. Buffer
requests follow the reference kernel's unsigned cap of 212992,
then double with floors of 4608 for send and 2304 for receive.
Before explicit sizing, TCP starts with netd's 128 KiB buffers.
CLOSE remains a one-way request even with linger enabled.

RECV passes peek to the endpoint's ReadOptions. The kernel handles
blocking and deadlines so the server can keep answering requests.
The optional -loop-echo port accepts one TCP connection on 127.0.0.1
and echoes until EOF. Only t_udp enables it, to supply a peer for
the UDP differential test.

TCP server tests
----------------

The boot image runs t_netsock with its scripted daemon. To compare
real loopback connections with Linux, include netd in a separate
image. t_netsock detects /bin/netd and starts it on Punix or brings
up lo on Linux. From the repository root after make, run

    user/go/netd/build.sh
    awk '$1 == "file" && $2 ~ /^bin\/t_/ && $2 != "bin/t_netsock" {next}
         $1 == "link" && $3 ~ /^bin\/t_/ {next}
         {print}' user/initramfs.manifest user/t_udp.manifest \
        > build/tcp.manifest
    python3 -I tools/mkinitrd.py build/tcp.manifest build/tcp.cpio
    INITRD=build/tcp.cpio test/diff/run.sh build/kernel.bin t_netsock
