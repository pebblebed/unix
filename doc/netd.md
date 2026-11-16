netd, this system's network (PLAN.md, n1k; DHCP and DNS, n1m).

One Go program, user/go/netd, that owns the frame device and is a
Nebula node. The kernel gives it Ethernet frames (/dev/net0, n1j);
everything above the frame is netd's:

    /dev/net0 (one frame a read, one a write; files/netdev*)
      -> the outer stack: gVisor's netstack on fdbased, an IPv4
         address and default route from a DHCP lease or given, ARP
         and ICMP (outer.go, dhcp.go), a resolver (dns.go)
      -> Nebula's outside: a udp.Conn on that stack's UDP (gonet),
         made by the listener factory nebula.patch adds (udpconn.go)
      -> Nebula v1.12.0, the noise handshake, the tunnels
      -> Nebula's inside: its `service` package, a second netstack
         holding the overlay address (main.go)

On the overlay the daemon answers ping (the inner stack's own
echo), serves a line on a TCP port, and can be asked to fetch a
line from a peer's port and print it. Nothing else listens: there is
no socket of the kernel's anywhere in it.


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

The patch (user/go/netd/nebula.patch, 127 lines, 51 of them changed,
five files; written to be offered upstream, no behaviour change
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
- udp/udp_linux.go: NewUDPStatsEmitter's `.(*StdConn)` assertion
  checked, so a factory's Conn gives no SO_MEMINFO gauges instead of
  a panic when stats are on.


Starting
--------

netd is meant to be the first thing that runs: the judge boots this
kernel with `init=/bin/netd` in an image of its own (test/netd/
run.sh writes build/netd-judge/manifest and netd.cpio), since this
system has no service manager and the gate's image does not carry
netd (the gate has no Go toolchain). With no arguments it reads
/etc/netd/netd.conf. As pid 1 it never exits on its own; an error
before Nebula is up ends it, and the kernel's "pid 1 exited" line
says so.

The configuration is flags, or the same names one a line in the
-config file ("name value", # comments), the command line winning:

| flag    | default              | what                              |
|---------|----------------------|-----------------------------------|
| config  | /etc/netd/netd.conf  | the file of flags                 |
| dev     | /dev/net0            | the frame device, or packet:IFNAME|
|         |                      | (an AF_PACKET socket, Linux only) |
| addr    | (none: DHCP)         | the outer stack's address, static |
| gw      | (none)               | its gateway, with addr only       |
| dns     | (none: the lease's)  | DNS servers, addr[:port], commas; |
|         |                      | used over the lease's when given  |
| dhcp-lease | 0 (the server's)  | the longest lease kept: a longer  |
|         |                      | one is renewed as if this long    |
| nebula  | /etc/netd/nebula.yml | Nebula's own configuration        |
| serve   | 7000                 | overlay TCP port of the line, 0 no|
| line    | hello from netd      | the line served                   |
| fetch   | (none)               | overlay host:port to read a line  |
|         |                      | from and print                    |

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


How other programs would reach the network
------------------------------------------

The owner's Q1 (PLAN.md, n1a): the daemon alone first, then a C
client library over local sockets. Not built. For that the daemon
would listen on an AF_UNIX stream socket (/run/netd.sock) and speak
a small request protocol: connect (overlay or outer, TCP or UDP, an
address and port), listen and accept, resolve a name, and the
options a program may set (a timeout, no delay). It answers each
connection with one end of a socketpair passed back by SCM_RIGHTS
and copies between the other end and the gonet connection, so the
program's descriptor is an ordinary stream (or, for UDP, a datagram
socketpair with the peer's address in a small header) that read,
write, poll and epoll serve without the library; the library is
musl's socket, connect, bind, listen, accept, getaddrinfo and
setsockopt rebuilt to make those requests. The kernel's part is
AF_UNIX stream and datagram sockets, socketpair and SCM_RIGHTS, none
of which exists yet; the daemon's is the listener, a goroutine pair
per connection and the access rule (which uid may reach which
network).
