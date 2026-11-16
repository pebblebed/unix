netd, this system's network (PLAN.md, n1k).

One Go program, user/go/netd, that owns the frame device and is a
Nebula node. The kernel gives it Ethernet frames (/dev/net0, n1j);
everything above the frame is netd's:

    /dev/net0 (one frame a read, one a write; files/netdev*)
      -> the outer stack: gVisor's netstack on fdbased, a static
         IPv4 address, a default route, ARP and ICMP (outer.go)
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

The build turns inlining off (-gcflags=all=-l): with it the image's
file-backed pages are 4382, past this kernel's EXEC_MAX_PAGES (4096)
and exec answers ENOMEM; without it they are 4013 (PLAN.md, n1k, the
first stop). NETD_GCFLAGS= builds it as Go would by default.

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
| addr    | 10.0.2.15/24         | the outer stack's address         |
| gw      | 10.0.2.2             | its gateway (QEMU's user network) |
| nebula  | /etc/netd/nebula.yml | Nebula's own configuration        |
| serve   | 7000                 | overlay TCP port of the line, 0 no|
| line    | hello from netd      | the line served                   |
| fetch   | (none)               | overlay host:port to read a line  |
|         |                      | from and print                    |

Nebula's file is its usual YAML, read by Nebula's config package,
with what this outside implies: `tun` is ignored (the inside is the
service package's user device); `listen.host` is 0.0.0.0 or an IPv4
address of the outer stack (it is IPv4 only); `static_host_map`
names peers by outer addresses, which the outer stack routes through
the gateway; the stack has no DNS client yet, so names there are not
resolved; `pki` names files in the image. netd prints the time it
reads at start: certificates are checked against it (s2a's clock).

QEMU's user network, as the judge uses it: netd is 10.0.2.15, the
gateway 10.0.2.2; a UDP datagram to 10.0.2.2:P leaves QEMU from the
host's loopback to 127.0.0.1:P, where the host's Nebula listens,
and the answer comes back through slirp's mapping of that flow. So
the guest dials out and is reached only through the tunnel it made.


What it trusts
--------------

- The kernel's frame device: a read is one whole received frame, a
  write one whole frame sent (n1j's theorems and its trusted glue);
  writev is a frame an iovec until n1j2, so netd asks fdbased for
  one iovec a write (MaxSyscallHeaderBytes).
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
