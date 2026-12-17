// Copyright 2026 Pebblebed Management Company, LLC.

// The netsock server (PLAN.md, n2b and n2c; doc/netsock.md is the
// wire, files/netsock.h its numbers, transcribed below). The kernel's
// socket layer holds no protocol: socket(2), connect(2) and the rest
// on an AF_INET socket become requests on /dev/netsock, and this
// file answers them on gVisor's netstack, one tcpip.Endpoint a
// socket, TCP or UDP, made at its first bind, listen, connect or (a
// datagram's) sendto on the stack route.go's rule chooses (the
// underlay's or Nebula's inside).
//
// Every request is answered at once (doc/netsock.md, 6): the
// endpoint calls are gVisor's non-blocking ones, a connect answers
// -EINPROGRESS and its outcome arrives as readiness, a recv or send
// that cannot proceed answers -EAGAIN. Waits are the kernel's, on
// the socket's readiness word, which NOTIFY_READY writes: each
// endpoint's waiter queue has an entry that marks the socket dirty,
// and one goroutine draws a sequence number and the whole mask for
// each dirty socket and writes it if the mask changed. An answer
// that changes the mask writes it itself, before the reply.
//
// One goroutine reads requests and answers them in order, so a
// SOCKET's id is in the table before the next request is read and a
// CLOSE always finds the SOCKET it follows (doc/netsock.md, 3).
// Buffering is gVisor's per endpoint, bounded (tcpBufMax on the
// underlay); a slow reader closes the TCP window, and a full send
// buffer is OUT not reported.
//
// The daemon's own traffic (Nebula's UDP, DHCP, DNS) does not come
// here: it is made on the stacks directly (udpconn.go, outer.go,
// dns.go), and a socket(2) of netd's own is refused by the kernel.
package main

import (
	"bytes"
	"encoding/binary"
	"errors"
	"fmt"
	"math/rand/v2"
	"net/netip"
	"sync"
	"syscall"
	"time"
	"unsafe"

	"gvisor.dev/gvisor/pkg/syserr"
	"gvisor.dev/gvisor/pkg/tcpip"
	"gvisor.dev/gvisor/pkg/tcpip/network/ipv4"
	"gvisor.dev/gvisor/pkg/tcpip/ports"
	"gvisor.dev/gvisor/pkg/tcpip/stack"
	"gvisor.dev/gvisor/pkg/tcpip/transport/tcp"
	"gvisor.dev/gvisor/pkg/tcpip/transport/udp"
	"gvisor.dev/gvisor/pkg/waiter"
)

// files/netsock.h, version 1.4.
const (
	nsMajor = 1
	nsMinor = 4

	nsIOMax      = 4096
	nsReadMin    = 8192
	nsWritePlain = 4096
	nsSeqMax     = 1<<47 - 1

	nsInHdr  = 40
	nsOutHdr = 16

	opInit       = 1
	opSocket     = 2
	opClose      = 3
	opConnect    = 4
	opGetsockopt = 5
	opSend       = 6
	opRecv       = 7
	opShutdown   = 8
	opSetsockopt = 9 // 9, 10 and 13..16: 1.1's
	opBind       = 10
	opListen     = 11 // TCP servers from 1.2
	opAccept     = 12
	opSendto     = 13
	opRecvfrom   = 14
	opSockname   = 15
	opPeername   = 16
	opDGSend     = 17
	opDGRecv     = 18
	opDGAbort    = 19
	opFionread   = 20
	opLast       = opFionread
	nsDgramMax   = 65535 - 20 - 8

	notifyInit  = 1
	notifyReady = 2

	evIn    = 0x0001
	evOut   = 0x0004
	evErr   = 0x0008
	evHup   = 0x0010
	evRdhup = 0x2000
	evAll   = 0x201d

	afUnspec    = 0
	afInet      = 2
	sockStream  = 1
	sockDgram   = 2
	ipprotoTCP  = 6
	ipprotoUDP  = 17
	solSocket   = 1
	soReuseaddr = 2
	soError     = 4
	soBroadcast = 6
	soBindToDev = 25
	nsOptMax    = 16          // a SETSOCKOPT's value, at most
	nsRecvPeek  = 0x2         // RECV and RECVFROM leave data queued
	nsAddrLen   = 16          // struct sockaddr_in
	nsMaxSocks  = 4096        // sockets held at once; the next SOCKET is ENFILE
	nsSweep     = time.Minute // a socket whose CLOSE was lost lives at most this long
	tcpBufMax   = 1 << 20     // an underlay endpoint's send and receive buffers, at most
	tcpBufFirst = 1 << 17     // and at first
)

// msgDev is /dev/netsock: one read a whole request, one write a whole
// message.
type msgDev interface {
	readMsg(buf []byte) (int, error)
	writeMsg(b []byte) error
}

// fdDev is the device on a descriptor: /dev/netsock, or in the tests
// one end of a SOCK_SEQPACKET pair, which keeps messages whole too.
type fdDev struct{ fd int }

func (d fdDev) readMsg(buf []byte) (int, error) {
	for {
		n, err := syscall.Read(d.fd, buf)
		if err == syscall.EINTR {
			continue
		}
		return n, err
	}
}

func (d fdDev) writeMsg(b []byte) error {
	for {
		var err error
		if len(b) <= nsWritePlain {
			_, err = syscall.Write(d.fd, b)
		} else {
			// A message longer than write(2) delivers whole is one writev.
			iov := syscall.Iovec{Base: &b[0]}
			iov.SetLen(len(b))
			_, _, e := syscall.Syscall(syscall.SYS_WRITEV, uintptr(d.fd), uintptr(unsafe.Pointer(&iov)), 1)
			if e != 0 {
				err = e
			}
		}
		if err == syscall.EINTR {
			continue
		}
		return err
	}
}

// cred is the caller of a request, from its header.
type cred struct{ uid, gid, pid uint32 }

// allow is netd's whole policy (the owner's word of 2026-11-16:
// "Policy is entirely in-daemon"): every request but INIT, CLOSE and DG_ABORT
// passes here with its caller and opcode, and the socket's network
// once chosen (CONNECT asks with it). For now everything is allowed;
// a refusal returns the errno the caller sees, and serve logs it.
func allow(c cred, op uint32, k netKind, chosen bool) syscall.Errno {
	_, _, _, _ = c, op, k, chosen
	return 0
}

// networks are the stacks a socket can reach.
type networks struct {
	under   *stack.Stack
	over    *stack.Stack // nil while Nebula is down
	overNet netip.Prefix // the overlay's network, from the node's certificate
}

func (n *networks) view() routeView {
	v := routeView{wire: n.under.HasNIC(outerNIC)}
	if n.over != nil && n.overNet.IsValid() {
		// Nebula owns its NIC numbering. Use the NIC holding the certificate address.
		addr := tcpip.AddrFrom4(n.overNet.Addr().As4())
		v.overlayNIC = n.over.CheckLocalAddress(0, ipv4.ProtocolNumber, addr)
		if v.overlayNIC != 0 {
			v.overlay = n.overNet
		}
	}
	for nic, pas := range n.under.AllAddresses() {
		if nic != outerNIC {
			continue
		}
		for _, pa := range pas {
			if a, ok := netip.AddrFromSlice(pa.AddressWithPrefix.Address.AsSlice()); ok && a.Is4() && a.IsGlobalUnicast() {
				v.underlay = append(v.underlay, a)
			}
		}
	}
	return v
}

func (n *networks) stack(k netKind) *stack.Stack {
	if k == netOver {
		return n.over
	}
	return n.under
}

// sock is one socket of the kernel's.
type sock struct {
	id  uint64
	srv *server
	typ uint32 // sockStream or sockDgram

	mu       sync.Mutex
	ep       tcpip.Endpoint // nil until the first bind, connect or sendto makes it
	net      netKind
	anyBind  bool        // bound to INADDR_ANY port 0 with no endpoint yet: no network chosen
	bindPort uint16      // the port an INADDR_ANY port 0 bind drew (0: none); an endpoint made later binds to it
	settled  bool        // listen, connect or sendto succeeded: its endpoint stays on its network
	holds    []portHold  // port reservations netd made on the stacks, released at close
	nic      tcpip.NICID // device on the chosen stack, zero for any
	device   string      // SO_BINDTODEVICE's name, "" for none
	opts     socketOptions
	reuse    bool                // SO_REUSEADDR, applied to the endpoint when it is made
	bcast    bool                // SO_BROADCAST, likewise
	shut     tcpip.ShutdownFlags // shutdown directions, retained on UDP device changes
	wq       *waiter.Queue
	entry    waiter.Entry
	pendErr  tcpip.Error // a hard error taken from ep, not yet given to the caller
	taken    bool        // ep's hard error has been taken (into pendErr, or by a recv)
	seq      uint64      // the last sequence number drawn
	mask     uint32      // the mask it was drawn with
	closed   bool

	transfers map[uint64]*transfer
}

// portHold is a port netd reserved on one stack, so that no socket
// of that stack's ephemeral draws takes it while this socket holds
// the port (PEB-1113). Released at close.
type portHold struct {
	st  *stack.Stack
	res ports.Reservation
}

type server struct {
	dev   msgDev
	nets  *networks
	logf  func(string, ...any)
	allow func(c cred, op uint32, k netKind, chosen bool) syscall.Errno // the policy: allow, or a test's

	maxSend, maxRecv uint32
	minor            uint32 // the kernel's, from INIT: 1.1's requests come only from a kernel of 1 or more

	tmu   sync.Mutex       // socks: taken alone, or after a sock's mu, never before one
	socks map[uint64]*sock // written by the reading goroutine, and by reclaim
	sweep time.Duration    // the period of the sweep for lost CLOSEs (nsSweep)

	dmu   sync.Mutex
	dirty map[*sock]struct{}
	kick  chan struct{}
	done  chan struct{}
}

func newServer(dev msgDev, nets *networks, logf func(string, ...any)) *server {
	return &server{
		dev:   dev,
		nets:  nets,
		logf:  logf,
		allow: allow,
		socks: map[uint64]*sock{},
		sweep: nsSweep,
		dirty: map[*sock]struct{}{},
		kick:  make(chan struct{}, 1),
		done:  make(chan struct{}),
	}
}

// openNetsock opens the device, or answers why not.
func openNetsock(path string) (msgDev, error) {
	fd, err := syscall.Open(path, syscall.O_RDWR|syscall.O_CLOEXEC, 0)
	if err != nil {
		return nil, fmt.Errorf("open %s: %w", path, err)
	}
	return fdDev{fd}, nil
}

// serve runs the server until the device fails: it answers INIT,
// then every request. It starts with no sockets, so a netd started
// again after a death serves the new connection only (the old
// sockets died with the old one, doc/netsock.md, 7).
func (s *server) serve() error {
	defer func() {
		close(s.done)
		for _, so := range s.snapshot() {
			s.close(so.id)
		}
	}()
	go s.notifier()
	go s.sweeper()
	buf := make([]byte, nsReadMin)
	for {
		n, err := s.dev.readMsg(buf)
		if err != nil {
			return fmt.Errorf("read: %w", err)
		}
		if n == 0 {
			return errors.New("the device's end")
		}
		s.handle(buf[:n])
	}
}

type inHeader struct {
	len, opcode uint32
	unique, id  uint64
	c           cred
}

func parseIn(b []byte) (inHeader, bool) {
	if len(b) < nsInHdr {
		return inHeader{}, false
	}
	le := binary.LittleEndian
	h := inHeader{
		len:    le.Uint32(b[0:]),
		opcode: le.Uint32(b[4:]),
		unique: le.Uint64(b[8:]),
		id:     le.Uint64(b[16:]),
		c:      cred{le.Uint32(b[24:]), le.Uint32(b[28:]), le.Uint32(b[32:])},
	}
	return h, int(h.len) == len(b)
}

// message is a struct netsock_out_header and a body.
func message(code int32, unique uint64, body []byte) []byte {
	m := make([]byte, nsOutHdr+len(body))
	le := binary.LittleEndian
	le.PutUint32(m[0:], uint32(len(m)))
	le.PutUint32(m[4:], uint32(code))
	le.PutUint64(m[8:], unique)
	copy(m[nsOutHdr:], body)
	return m
}

// write writes one message. ENOENT is answered for a reply whose
// caller was killed (the kernel's to drop) and for a notification of
// a socket the kernel no longer holds (notifyLocked's to act on); it
// is returned, and any other error is logged.
func (s *server) write(m []byte) error {
	err := s.dev.writeMsg(m)
	if err != nil && !errors.Is(err, syscall.ENOENT) {
		s.logf("netsock: write: %v", err)
	}
	return err
}

func (s *server) reply(h inHeader, errno syscall.Errno, body []byte) error {
	if errno != 0 {
		body = nil
	}
	return s.write(message(-int32(errno), h.unique, body))
}

// handle answers one request.
func (s *server) handle(b []byte) {
	h, ok := parseIn(b)
	if !ok {
		s.logf("netsock: a request of %d bytes, its header says %d", len(b), h.len)
		if len(b) < nsInHdr || h.opcode == opInit || h.opcode == opClose || h.opcode == opDGAbort {
			return
		}
		s.reply(h, syscall.EINVAL, nil)
		return
	}
	arg := b[nsInHdr:]
	switch h.opcode {
	case opInit:
		s.init(arg)
		return
	case opClose:
		s.close(h.id)
		return
	case opSocket:
		s.reply(h, s.socket(h, arg), nil)
		return
	}
	if h.opcode > opLast || h.opcode == opFionread && s.minor < 4 ||
		s.minor < 2 && (h.opcode >= opDGSend || h.opcode == opListen || h.opcode == opAccept) {
		s.reply(h, syscall.ENOSYS, nil)
		return
	}
	s.tmu.Lock()
	so := s.socks[h.id]
	s.tmu.Unlock()
	if h.opcode == opDGAbort {
		if so != nil && len(arg) == 8 {
			so.mu.Lock()
			delete(so.transfers, binary.LittleEndian.Uint64(arg))
			so.mu.Unlock()
		}
		return
	}
	if so == nil {
		s.reply(h, syscall.EBADF, nil)
		return
	}
	so.mu.Lock()
	defer so.mu.Unlock()
	if e := s.allow(h.c, h.opcode, so.net, so.ep != nil); e != 0 {
		s.refused(h, e)
		s.reply(h, e, nil)
		return
	}
	var errno syscall.Errno
	var body []byte
	switch h.opcode {
	case opConnect:
		errno = so.connect(h, arg)
	case opGetsockopt:
		body, errno = so.getsockopt(arg)
	case opSend:
		body, errno = so.send(arg)
	case opRecv:
		body, errno = so.recv(arg)
	case opShutdown:
		errno = so.shutdown(arg)
	case opSetsockopt:
		errno = so.setsockopt(h, arg)
	case opBind:
		errno = so.bind(h, arg)
	case opListen:
		errno = so.listen(h, arg)
	case opAccept:
		body, errno = so.accept(arg)
	case opSendto:
		body, errno = so.sendto(h, arg)
	case opRecvfrom:
		body, errno = so.recvfrom(arg)
	case opDGSend, opDGRecv:
		body, errno = so.datagram(h, arg)
	case opSockname:
		body, errno = so.name(false)
	case opPeername:
		body, errno = so.name(true)
	case opFionread:
		body, errno = so.fionread(arg)
	default:
		errno = syscall.ENOSYS
	}
	// The notification before the reply (doc/netsock.md, 5's advice).
	so.notifyLocked()
	err := s.reply(h, errno, body)
	if err != nil && errno == 0 && h.opcode == opAccept {
		// The kernel abandoned this request, so no CLOSE will follow.
		s.close(binary.LittleEndian.Uint64(arg))
	}
	if (err != nil || errno != 0) && (h.opcode == opDGSend || h.opcode == opDGRecv) && len(arg) >= 8 {
		delete(so.transfers, binary.LittleEndian.Uint64(arg))
	}
}

// refused logs a refusal of the policy's; the caller answers it.
func (s *server) refused(h inHeader, e syscall.Errno) {
	s.logf("netsock: refused opcode %d on socket %#x for uid %d gid %d pid %d: %v",
		h.opcode, h.id, h.c.uid, h.c.gid, h.c.pid, e)
}

func (s *server) init(arg []byte) {
	if len(arg) < 16 {
		s.logf("netsock: INIT of %d bytes", len(arg))
		return
	}
	le := binary.LittleEndian
	major, minor := le.Uint32(arg[0:]), le.Uint32(arg[4:])
	s.maxSend = min(le.Uint32(arg[8:]), nsIOMax)
	s.maxRecv = min(le.Uint32(arg[12:]), nsIOMax)
	s.minor = minor
	if major != nsMajor {
		s.logf("netsock: the kernel's version %d.%d, netd's %d.%d: refused", major, minor, nsMajor, nsMinor)
	} else {
		s.logf("netsock: kernel %d.%d, max_send %d, max_recv %d", major, minor, s.maxSend, s.maxRecv)
	}
	body := make([]byte, 16)
	le.PutUint32(body[0:], nsMajor)
	le.PutUint32(body[4:], nsMinor)
	s.write(message(notifyInit, 0, body))
}

func (s *server) socket(h inHeader, arg []byte) syscall.Errno {
	if len(arg) < 16 {
		return syscall.EINVAL
	}
	le := binary.LittleEndian
	family, typ, proto := le.Uint32(arg[0:]), le.Uint32(arg[4:]), le.Uint32(arg[8:])
	switch {
	case family != afInet:
		return syscall.EAFNOSUPPORT
	case typ != sockStream && typ != sockDgram:
		return syscall.ESOCKTNOSUPPORT
	case typ == sockStream && proto != 0 && proto != ipprotoTCP,
		typ == sockDgram && proto != 0 && proto != ipprotoUDP:
		return syscall.EPROTONOSUPPORT
	}
	s.tmu.Lock()
	defer s.tmu.Unlock()
	switch {
	case h.id == 0 || s.socks[h.id] != nil:
		return syscall.EINVAL
	case len(s.socks) >= nsMaxSocks:
		return syscall.ENFILE
	}
	if e := s.allow(h.c, opSocket, netUnder, false); e != 0 {
		s.refused(h, e)
		return e
	}
	so := &sock{id: h.id, srv: s, typ: typ, opts: defaultOptions()}
	so.entry = waiter.NewFunctionEntry(waiter.EventMask(evAll), func(waiter.EventMask) { s.markDirty(so) })
	s.socks[h.id] = so
	if typ == sockDgram {
		// A datagram socket's mask is live from SOCKET (doc/netsock.md,
		// 9): OUT at once, written before the reply.
		so.mu.Lock()
		so.notifyLocked()
		so.mu.Unlock()
	}
	return 0
}

// close releases the endpoint with its configured linger option.
// An id not held is dropped (doc/netsock.md, 3).
func (s *server) close(id uint64) {
	s.tmu.Lock()
	so := s.socks[id]
	delete(s.socks, id)
	s.tmu.Unlock()
	if so == nil {
		return
	}
	so.mu.Lock()
	defer so.mu.Unlock()
	so.releaseLocked()
}

func (so *sock) releaseLocked() {
	if so.closed {
		return
	}
	so.closed = true
	so.transfers = nil
	if so.ep != nil {
		so.wq.EventUnregister(&so.entry)
		so.ep.Close()
	}
	for _, hd := range so.holds {
		hd.st.ReleasePort(hd.res)
	}
	so.holds = nil
}

// reclaimLocked releases a socket the kernel no longer holds: its
// NOTIFY_READY was answered ENOENT, so its id was freed, and the
// CLOSE the kernel sends first was lost (its sender died while every
// slot of the connection was taken) or is still queued (then it finds
// no id and is dropped). Ids are never reused, so the answer is final.
func (so *sock) reclaimLocked() {
	if so.closed {
		return
	}
	so.releaseLocked()
	s := so.srv
	s.tmu.Lock()
	if s.socks[so.id] == so {
		delete(s.socks, so.id)
	}
	s.tmu.Unlock()
	s.logf("netsock: socket %#x is gone from the kernel: released", so.id)
}

// errnoOf is gVisor's own translation (its sentry's), EIO for one it
// has none for.
func errnoOf(e tcpip.Error) (errno syscall.Errno) {
	defer func() {
		if recover() != nil {
			errno = syscall.EIO
		}
	}()
	if se := syserr.TranslateNetstackError(e); se != nil {
		return syscall.Errno(se.ToLinux())
	}
	return 0
}

func (so *sock) connect(h inHeader, arg []byte) syscall.Errno {
	if len(arg) < 8+16 {
		return syscall.EINVAL
	}
	le := binary.LittleEndian
	sa := arg[8:24]
	if so.typ == sockDgram {
		return so.connectDgram(h, arg)
	}
	if le.Uint32(arg[0:]) != 16 || le.Uint16(sa[0:]) != afInet {
		return syscall.EINVAL
	}
	port := binary.BigEndian.Uint16(sa[2:])
	addr := netip.AddrFrom4([4]byte(sa[4:8]))
	made := false
	if so.ep == nil || (so.bindPort != 0 && !so.settled) {
		var errno syscall.Errno
		made, errno = so.useEp(h, opConnect, addr)
		if errno != 0 {
			return errno
		}
	}
	if !made && connectedState(tcp.EndpointState(so.ep.State())) {
		return syscall.EISCONN // gVisor answers 0 again; Linux does not
	}
	e := so.ep.Connect(tcpip.FullAddress{NIC: so.bindNIC(so.net), Addr: tcpip.AddrFrom4(addr.As4()), Port: port})
	switch e.(type) {
	case nil:
		so.settled = true
		return 0
	case *tcpip.ErrConnectStarted:
		so.settled = true
		return syscall.EINPROGRESS
	}
	if made && tcp.EndpointState(so.ep.State()) == tcp.StateInitial {
		// Refused before it started (no route): the socket is as it
		// was, and may connect again.
		so.dropEp()
	}
	return errnoOf(e)
}

func (so *sock) listen(h inHeader, arg []byte) syscall.Errno {
	if so.typ != sockStream {
		return syscall.EOPNOTSUPP
	}
	if len(arg) != 8 || binary.LittleEndian.Uint32(arg[4:]) != 0 {
		return syscall.EINVAL
	}
	if so.ep == nil {
		if _, errno := so.useEp(h, opListen, netip.Addr{}); errno != 0 {
			return errno
		}
	}
	// Linux admits one connection even with a zero backlog.
	backlog := min(binary.LittleEndian.Uint32(arg), 4096)
	if e := so.ep.Listen(int(backlog) + 1); e != nil {
		return errnoOf(e)
	}
	so.settled = true
	so.shut = 0
	return 0
}

func (so *sock) accept(arg []byte) ([]byte, syscall.Errno) {
	if so.typ != sockStream {
		return nil, syscall.EOPNOTSUPP
	}
	if len(arg) != 8 || so.ep == nil || tcp.EndpointState(so.ep.State()) != tcp.StateListen || so.shut&tcpip.ShutdownRead != 0 {
		return nil, syscall.EINVAL
	}
	id := binary.LittleEndian.Uint64(arg)
	s := so.srv
	// Only the request reader inserts ids. Check before consuming the peer.
	s.tmu.Lock()
	duplicate, full := s.socks[id] != nil, len(s.socks) >= nsMaxSocks
	s.tmu.Unlock()
	if id == 0 || duplicate {
		return nil, syscall.EINVAL
	}
	if full {
		return nil, syscall.ENFILE
	}
	var peer tcpip.FullAddress
	ep, q, e := so.ep.Accept(&peer)
	if e != nil {
		return nil, errnoOf(e)
	}
	child := &sock{id: id, srv: s, typ: sockStream, ep: ep, wq: q, net: so.net, settled: true,
		nic: so.nic, device: so.device, opts: so.opts, reuse: so.reuse, bcast: so.bcast}
	if e := child.opts.apply(ep, true); e != nil {
		ep.Close()
		return nil, errnoOf(e)
	}
	child.mu.Lock()
	defer child.mu.Unlock()
	child.entry = waiter.NewFunctionEntry(waiter.EventMask(evAll), func(waiter.EventMask) { s.markDirty(child) })
	q.EventRegister(&child.entry)
	// Sequence one travels in the reply. A later READY may arrive first.
	child.seq, child.mask = 1, child.maskLocked()
	s.tmu.Lock()
	s.socks[id] = child
	s.tmu.Unlock()
	out := make([]byte, 24)
	binary.LittleEndian.PutUint32(out, nsAddrLen)
	binary.LittleEndian.PutUint32(out[4:], child.mask)
	putSockaddr(out[8:], peer)
	return out, 0
}

// bindNIC is the NIC applied to an endpoint on network k: an explicit
// SO_BINDTODEVICE wins; otherwise a netLoop wildcard bind stays
// confined to the outer stack's loopback NIC so eth0 stays excluded.
func (so *sock) bindNIC(k netKind) tcpip.NICID {
	if so.nic != 0 {
		return so.nic
	}
	if k == netLoop {
		return loopNIC
	}
	return 0
}

// makeEp makes the socket's endpoint on network k, with the options
// set so far, and registers its waiter entry.
func (so *sock) makeEp(k netKind) syscall.Errno {
	st := so.srv.nets.stack(k)
	if st == nil {
		return syscall.ENETUNREACH
	}
	proto := tcp.ProtocolNumber
	if so.typ == sockDgram {
		proto = udp.ProtocolNumber
	}
	so.wq = &waiter.Queue{}
	ep, e := st.NewEndpoint(proto, ipv4.ProtocolNumber, so.wq)
	if e != nil {
		return errnoOf(e)
	}
	if e := ep.SocketOptions().SetBindToDevice(int32(so.bindNIC(k))); e != nil {
		ep.Close()
		return errnoOf(e)
	}
	ep.SocketOptions().SetReuseAddress(so.reuse)
	ep.SocketOptions().SetBroadcast(so.bcast)
	if e := so.opts.apply(ep, so.typ == sockStream); e != nil {
		ep.Close()
		return errnoOf(e)
	}
	so.ep, so.net = ep, k
	so.wq.EventRegister(&so.entry)
	return 0
}

// dropEp closes an endpoint just made whose first use failed: the
// socket is as it was before.
func (so *sock) dropEp() {
	so.wq.EventUnregister(&so.entry)
	so.ep.Close()
	so.ep = nil
}

// sockaddr reads a struct sockaddr_in: the family, the address and
// the port.
func sockaddr(sa []byte) (uint16, netip.Addr, uint16) {
	return binary.LittleEndian.Uint16(sa[0:]), netip.AddrFrom4([4]byte(sa[4:8])), binary.BigEndian.Uint16(sa[2:])
}

// putSockaddr writes a as a struct sockaddr_in into b's 16 bytes.
func putSockaddr(b []byte, a tcpip.FullAddress) {
	binary.LittleEndian.PutUint16(b[0:], afInet)
	binary.BigEndian.PutUint16(b[2:], a.Port)
	if a.Addr.Len() == 4 {
		copy(b[4:8], a.Addr.AsSlice())
	}
}

func fullAddr(a netip.Addr, port uint16) tcpip.FullAddress {
	f := tcpip.FullAddress{Port: port}
	if !a.IsUnspecified() {
		f.Addr = tcpip.AddrFrom4(a.As4())
	}
	return f
}

// connectDgram sets a datagram socket's peer, or forgets it
// (AF_UNSPEC): answered at once (doc/netsock.md, 9).
func (so *sock) connectDgram(h inHeader, arg []byte) syscall.Errno {
	family, addr, port := sockaddr(arg[8:24])
	if family == afUnspec {
		if so.ep != nil {
			return errnoOf(so.ep.Disconnect())
		}
		return 0
	}
	if family != afInet {
		return syscall.EAFNOSUPPORT
	}
	made := false
	if so.ep == nil || (so.bindPort != 0 && !so.settled) {
		var errno syscall.Errno
		made, errno = so.useEp(h, opConnect, addr)
		if errno != 0 {
			return errno
		}
	}
	peer := fullAddr(addr, port)
	peer.NIC = so.bindNIC(so.net)
	if e := so.ep.Connect(peer); e != nil {
		if made {
			so.dropEp()
		}
		return errnoOf(e)
	}
	so.anyBind = false
	so.settled = true
	return 0
}

// bind names the socket's local address (doc/netsock.md, 9). A bind
// to INADDR_ANY port 0 draws a port at the bind, as Linux does
// (PEB-1113): drawAny.
func (so *sock) bind(h inHeader, arg []byte) syscall.Errno {
	if len(arg) < 8+nsAddrLen {
		return syscall.EINVAL
	}
	family, addr, port := sockaddr(arg[8:24])
	if binary.LittleEndian.Uint32(arg[0:]) != nsAddrLen || family != afInet {
		return syscall.EINVAL
	}
	if so.ep != nil || so.anyBind {
		return syscall.EINVAL // bound already, as Linux
	}
	if addr.IsUnspecified() && port == 0 {
		return so.drawAny(h)
	}
	k, errno := chooseNetwork(so.srv.nets.view(), routeReq{
		listen: true, device: so.device, local: addr, fixedUDP: so.typ == sockDgram && port != 0,
	})
	if errno != 0 {
		return errno
	}
	if e := so.srv.allow(h.c, opBind, k, true); e != 0 {
		so.srv.refused(h, e)
		return e
	}
	if errno := so.makeEp(k); errno != 0 {
		return errno
	}
	if e := so.ep.Bind(fullAddr(addr, port)); e != nil {
		so.dropEp()
		return errnoOf(e)
	}
	return 0
}

// drawAny is a bind to INADDR_ANY port 0, which draws a port at the
// bind, as Linux does (PEB-1113; doc/netsock.md, 9). The endpoint is
// made now on the overlay when it is up and the policy allows it
// (route.go's rule 3: a bind that names no address is the overlay's,
// so nothing is served on the unauthenticated underlay for it), and
// gVisor draws the port: datagrams to it are received before the
// socket's first send. The port is reserved on the other stack too,
// so no socket of it draws the port while this socket holds it.
// With no overlay, or a refusal, the port is drawn here and kept, and
// the endpoint is made by the first connect or sendto bound to it:
// nothing is received before the first send in that case.
func (so *sock) drawAny(h inHeader) syscall.Errno {
	if k, errno := chooseNetwork(so.srv.nets.view(), routeReq{listen: true, device: so.device}); errno == 0 {
		if so.srv.allow(h.c, opBind, k, true) == 0 {
			if errno := so.makeEp(k); errno != 0 {
				return errno
			}
			if errno := so.bindDrawn(); errno != 0 {
				return errno
			}
			return 0
		}
		// The policy refuses the overlay endpoint. The bind falls
		// back to drawing the port with no endpoint and succeeds, so
		// nothing is recorded of the refusal: the old any:0 bind
		// consulted no policy at all.
	}
	p := so.drawPort()
	if p == 0 {
		return syscall.EADDRINUSE
	}
	so.anyBind = true
	so.bindPort = p
	return 0
}

// bindDrawn binds the endpoint just made to port 0, lets gVisor draw
// the port, keeps it, and reserves it on the stack the endpoint is
// not on. On any failure the endpoint is dropped and the error said,
// for drawAny to fall back to drawing the port itself.
func (so *sock) bindDrawn() syscall.Errno {
	if e := so.ep.Bind(fullAddr(netip.AddrFrom4([4]byte{}), 0)); e != nil {
		so.dropEp()
		return errnoOf(e)
	}
	a, e := so.ep.GetLocalAddress()
	if e != nil {
		so.dropEp()
		return errnoOf(e)
	}
	if a.Port == 0 {
		so.dropEp()
		return syscall.EIO // gVisor drew no port: never
	}
	so.bindPort = a.Port
	other := netOver
	if so.net == netOver {
		other = netUnder
	}
	so.rehold(other)
	return 0
}

// drawPort draws an ephemeral port for a socket whose endpoint is not
// made (no overlay, or a refusal): in Linux's default range, reserved
// on every stack that exists, so that no stack's allocator hands the
// port to another socket. 0 when 64 tries draw a taken port.
func (so *sock) drawPort() uint16 {
	const lo, hi = 32768, 60999
	for range 64 {
		res := ports.Reservation{
			Networks:  []tcpip.NetworkProtocolNumber{ipv4.ProtocolNumber},
			Transport: so.proto(),
			Port:      uint16(lo + rand.IntN(hi-lo+1)),
		}
		var held []portHold
		ok := true
		for _, k := range []netKind{netUnder, netOver} {
			st := so.srv.nets.stack(k)
			if st == nil {
				continue
			}
			if !st.ReserveTuple(res) {
				ok = false
				break
			}
			held = append(held, portHold{st, res})
		}
		if !ok {
			for _, hd := range held {
				hd.st.ReleasePort(hd.res)
			}
			continue
		}
		so.holds = append(so.holds, held...)
		return res.Port
	}
	return 0
}

// rehold reserves the drawn port on stack k, so that no socket of it
// draws the port while this socket holds it: Linux has one port
// space, and netd's two stacks keep the port out of each other's
// binds and ephemeral draws. A stack that already holds the tuple is
// left as it is.
func (so *sock) rehold(k netKind) {
	st := so.srv.nets.stack(k)
	if st == nil {
		return
	}
	for _, hd := range so.holds {
		if hd.st == st {
			return // netd already holds the port on this stack
		}
	}
	res := ports.Reservation{
		Networks:  []tcpip.NetworkProtocolNumber{ipv4.ProtocolNumber},
		Transport: so.proto(),
		Port:      so.bindPort,
	}
	if st.ReserveTuple(res) {
		so.holds = append(so.holds, portHold{st, res})
	}
}

// reholdBoth covers the drawn port on every stack that exists: with
// no endpoint alive, netd's holds are all that keep the port out of
// the stacks' binds and draws.
func (so *sock) reholdBoth() {
	so.rehold(netUnder)
	so.rehold(netOver)
}

// unhold releases netd's reservation of the drawn port on stack k,
// for the endpoint about to be made there to register the port for
// itself.
func (so *sock) unhold(k netKind) {
	st := so.srv.nets.stack(k)
	if st == nil {
		return
	}
	kept := so.holds[:0]
	for _, hd := range so.holds {
		if hd.st == st {
			hd.st.ReleasePort(hd.res)
			continue
		}
		kept = append(kept, hd)
	}
	so.holds = kept
}

// proto is the socket's transport protocol, for a port reservation.
func (so *sock) proto() tcpip.TransportProtocolNumber {
	if so.typ == sockDgram {
		return udp.ProtocolNumber
	}
	return tcp.ProtocolNumber
}

// useEp chooses the listener's network (rule 3) or the destination's
// network (rule 4). An endpoint an INADDR_ANY port
// 0 bind drew (so.bindPort) follows the first traffic's network,
// keeping the drawn port, until the socket is settled (so.settled:
// its first connect or sendto succeeded, and the endpoint stays on
// its network as an explicit bind's always does); an endpoint an
// explicit bind made stays where it is. It says whether a new
// endpoint was made, whose first use's failure then drops it.
func (so *sock) useEp(h inHeader, op uint32, remote netip.Addr) (made bool, errno syscall.Errno) {
	k, errno := chooseNetwork(so.srv.nets.view(), routeReq{listen: op == opListen, remote: remote, device: so.device})
	if errno != 0 {
		return false, errno
	}
	if e := so.srv.allow(h.c, op, k, true); e != 0 {
		so.srv.refused(h, e)
		return false, e
	}
	var moved netKind
	var hasMoved bool
	switch {
	case so.ep == nil:
		if errno := so.makeEp(k); errno != 0 {
			return false, errno
		}
		made = true
	case so.bindPort != 0 && !so.settled && so.net != k:
		// The move: the socket's first use, nothing sent yet, so
		// nothing is lost but datagrams that had arrived on the
		// stack it leaves (a decided window, doc/netsock.md, 9).
		moved, hasMoved = so.net, true
		so.dropEp()
		if errno := so.makeEp(k); errno != 0 {
			// The endpoint is gone and nothing covers the port:
			// the covers are taken back over both stacks.
			so.reholdBoth()
			return false, errno
		}
		made = true
	default:
		return false, 0
	}
	if so.bindPort != 0 {
		// The bind below registers the port for itself on k, and
		// gVisor's own bind of an explicit port consults the
		// PortManager: netd's hold there would refuse it. It is
		// released now; every failure below takes the covers back.
		so.unhold(k)
		if e := so.ep.Bind(fullAddr(netip.AddrFrom4([4]byte{}), so.bindPort)); e != nil {
			so.dropEp()
			so.reholdBoth()
			return false, errnoOf(e)
		}
	}
	if hasMoved {
		// The stack it leaves no longer holds the port through the
		// endpoint: hold it there too, until close.
		so.rehold(moved)
	}
	return made, 0
}

// sendto sends one whole datagram, to the address given or to the
// peer.
func (so *sock) sendto(h inHeader, arg []byte) ([]byte, syscall.Errno) {
	if len(arg) < 8+nsAddrLen || len(arg)-8-nsAddrLen > int(so.srv.maxSend) || so.typ != sockDgram {
		return nil, syscall.EINVAL
	}
	return so.writeDatagram(h, arg[:24], arg[24:])
}

func (so *sock) writeDatagram(h inHeader, arg, payload []byte) ([]byte, syscall.Errno) {
	alen := binary.LittleEndian.Uint32(arg[4:])
	family, addr, port := sockaddr(arg[8:24])
	var to *tcpip.FullAddress
	switch {
	case alen == nsAddrLen && family == afInet:
		f := fullAddr(addr, port)
		to = &f
	case alen != 0:
		return nil, syscall.EINVAL
	}
	switch {
	case so.ep == nil && to == nil:
		return nil, syscall.EDESTADDRREQ
	case so.ep == nil || (so.bindPort != 0 && !so.settled && to != nil):
		if _, errno := so.useEp(h, opSendto, addr); errno != 0 {
			return nil, errno
		}
		so.anyBind = false
	}
	n, e := so.ep.Write(bytes.NewReader(payload), tcpip.WriteOptions{To: to})
	if e != nil {
		return nil, errnoOf(e)
	}
	so.settled = true
	out := make([]byte, 8)
	binary.LittleEndian.PutUint32(out, uint32(n))
	return out, 0
}

// recvfrom takes the oldest datagram: its whole length, its source,
// and at most max of its bytes. A peek leaves it queued.
func (so *sock) recvfrom(arg []byte) ([]byte, syscall.Errno) {
	if len(arg) < 8 || so.typ != sockDgram {
		return nil, syscall.EINVAL
	}
	max := binary.LittleEndian.Uint32(arg)
	flags := binary.LittleEndian.Uint32(arg[4:8])
	if max > so.srv.maxRecv || flags&^nsRecvPeek != 0 {
		return nil, syscall.EINVAL
	}
	return so.readDatagram(max, flags)
}

func (so *sock) readDatagram(max, flags uint32) ([]byte, syscall.Errno) {
	if so.ep == nil {
		return nil, syscall.EAGAIN // nothing can come before a bind or a send
	}
	var buf bytes.Buffer
	w := tcpip.LimitedWriter{W: &buf, N: int64(max)}
	res, e := so.ep.Read(&w, tcpip.ReadOptions{NeedRemoteAddr: true, Peek: flags&nsRecvPeek != 0})
	if _, bad := e.(*tcpip.ErrBadBuffer); bad && max == 0 {
		e = nil // UDP supplies Total and RemoteAddr even when the writer has no room
	}
	if e != nil {
		return nil, errnoOf(e)
	}
	out := make([]byte, 24, 24+buf.Len())
	binary.LittleEndian.PutUint32(out[0:], uint32(res.Total))
	binary.LittleEndian.PutUint32(out[4:], nsAddrLen)
	putSockaddr(out[8:24], res.RemoteAddr)
	return append(out, buf.Bytes()...), 0
}

// One entry per incomplete 1.2 call, under so.mu. The device read
// buffer is reused, so no slice of a request may escape handle.
type transfer struct {
	op      uint32
	flags   uint32
	header  [24]byte
	data    []byte
	off     int
	touched time.Time
}

func (so *sock) datagram(h inHeader, arg []byte) ([]byte, syscall.Errno) {
	if len(arg) < 24 || so.typ != sockDgram {
		return nil, syscall.EINVAL
	}
	le := binary.LittleEndian
	id := le.Uint64(arg)
	off, size := int(le.Uint32(arg[8:])), int(le.Uint32(arg[12:]))
	flags, zero := le.Uint32(arg[16:]), le.Uint32(arg[20:])
	t := so.transfers[id]
	if id == 0 || size == 0 || zero != 0 || (t == nil && off != 0) || (t != nil && (t.op != h.opcode || off != t.off)) {
		return nil, syscall.EINVAL
	}
	if t == nil {
		t = &transfer{op: h.opcode, flags: flags}
	}
	var reply []byte
	switch h.opcode {
	case opDGSend:
		if flags != 0 {
			return nil, syscall.EINVAL
		}
		if size > nsDgramMax {
			return nil, syscall.EMSGSIZE
		}
		if len(arg) <= 48 || len(arg)-48 > int(so.srv.maxSend) || len(arg)-48 > size-off {
			return nil, syscall.EINVAL
		}
		if off == 0 {
			copy(t.header[:], arg[24:48])
			t.data = make([]byte, size)
		} else if size != len(t.data) || !bytes.Equal(t.header[:], arg[24:48]) {
			return nil, syscall.EINVAL
		}
		t.off += copy(t.data[off:], arg[48:])
		if t.off == size {
			delete(so.transfers, id)
			return so.writeDatagram(h, t.header[:], t.data)
		}
	case opDGRecv:
		if len(arg) != 24 || flags&^nsRecvPeek != 0 || flags != t.flags || size > int(so.srv.maxRecv) || size+24 > nsIOMax {
			return nil, syscall.EINVAL
		}
		if off == 0 {
			b, e := so.readDatagram(nsDgramMax, flags)
			if e != 0 {
				return nil, e
			}
			copy(t.header[:], b[:24])
			t.data = b[24:]
		}
		t.off = min(off+size, len(t.data))
		reply = append(t.header[:], t.data[off:t.off]...)
		if t.off == len(t.data) {
			delete(so.transfers, id)
			return reply, 0
		}
	}
	if so.transfers == nil {
		so.transfers = make(map[uint64]*transfer)
	}
	t.touched = time.Now()
	so.transfers[id] = t
	return reply, 0
}

// name answers the socket's own address or its peer's.
func (so *sock) name(peer bool) ([]byte, syscall.Errno) {
	var a tcpip.FullAddress
	switch {
	case so.ep == nil && peer:
		return nil, syscall.ENOTCONN
	case so.ep == nil && so.bindPort != 0:
		a = tcpip.FullAddress{Port: so.bindPort}
	case so.ep == nil:
	case peer:
		var e tcpip.Error
		if a, e = so.ep.GetRemoteAddress(); e != nil {
			return nil, errnoOf(e)
		}
	default:
		var e tcpip.Error
		if a, e = so.ep.GetLocalAddress(); e != nil {
			return nil, errnoOf(e)
		}
	}
	out := make([]byte, 24)
	binary.LittleEndian.PutUint32(out[0:], nsAddrLen)
	putSockaddr(out[8:24], a)
	return out, 0
}

// setsockopt sets SO_REUSEADDR, SO_BROADCAST or SO_BINDTODEVICE
// (doc/netsock.md, 9): kept, and applied to the endpoint if it is
// made.
func (so *sock) setsockopt(h inHeader, arg []byte) syscall.Errno {
	if len(arg) < 16+nsOptMax {
		return syscall.EINVAL
	}
	le := binary.LittleEndian
	level, opt, n := le.Uint32(arg[0:]), le.Uint32(arg[4:]), le.Uint32(arg[8:])
	val := arg[16 : 16+nsOptMax]
	if n > nsOptMax {
		return syscall.ENOPROTOOPT
	}
	if level != solSocket || (opt != soReuseaddr && opt != soBroadcast && opt != soBindToDev) {
		return so.setOption(level, opt, val[:n])
	}
	switch opt {
	case soReuseaddr, soBroadcast:
		if n != 4 {
			return syscall.EINVAL
		}
		on := le.Uint32(val) != 0
		if opt == soReuseaddr {
			so.reuse = on
			if so.ep != nil {
				so.ep.SocketOptions().SetReuseAddress(on)
			}
		} else {
			so.bcast = on
			if so.ep != nil {
				so.ep.SocketOptions().SetBroadcast(on)
			}
		}
		return 0
	case soBindToDev:
		name := string(val[:n])
		if i := bytes.IndexByte(val[:n], 0); i >= 0 {
			name = string(val[:i])
		}
		return so.bindDevice(h, name)
	}
	return syscall.ENOPROTOOPT
}

// bindDevice validates the stack before changing either the endpoint
// or the saved option. NIC numbers are local to a stack.
func (so *sock) bindDevice(h inHeader, name string) syscall.Errno {
	var local tcpip.FullAddress
	if so.ep != nil {
		var e tcpip.Error
		local, e = so.ep.GetLocalAddress()
		if e != nil {
			return errnoOf(e)
		}
	}
	var nic tcpip.NICID
	if name != "" {
		addr, _ := netip.AddrFromSlice(local.Addr.AsSlice())
		v := so.srv.nets.view()
		k, errno := chooseNetwork(v, routeReq{device: name, local: addr})
		if errno != 0 {
			return errno
		}
		if so.ep != nil && (so.net == netOver) != (k == netOver) {
			return syscall.EINVAL
		}
		if so.ep != nil && so.net == netLoop && name == underlayDev {
			if e := so.srv.allow(h.c, opSetsockopt, netUnder, true); e != 0 {
				so.srv.refused(h, e)
				return e
			}
		}
		switch name {
		case loopDev:
			nic = loopNIC
		case underlayDev:
			nic = outerNIC
		case overlayDev:
			nic = v.overlayNIC
		}
	}
	if name == so.device {
		return 0
	}
	oldName, oldNIC := so.device, so.nic
	if so.ep != nil {
		effNIC := nic
		if effNIC == 0 && so.net == netLoop {
			effNIC = loopNIC
		}
		if e := so.ep.SocketOptions().SetBindToDevice(int32(effNIC)); e != nil {
			return errnoOf(e)
		}
	}
	so.device, so.nic = name, nic
	switch {
	case so.ep == nil && so.anyBind && name != "":
		// A deferred any:0 bind now names a network and can receive.
		if _, errno := so.useEp(h, opBind, netip.Addr{}); errno != 0 {
			so.device, so.nic = oldName, oldNIC
			return errno
		}
		so.anyBind = false
	case so.ep != nil && so.typ == sockDgram && local.Port != 0:
		// UDP snapshots the NIC at registration. Changing the option
		// alone affects sendto but leaves the old receive filter and
		// connected route. Re-register on the same port and stack.
		// GetLocalAddress reports the route's source when connected.
		// Retain the original wildcard bind across a later disconnect.
		info := so.ep.Info().(*stack.TransportEndpointInfo)
		local.Addr = info.BindAddr
		peer := tcpip.FullAddress{Addr: info.ID.RemoteAddress, Port: info.ID.RemotePort}
		so.dropEp()
		if errno := so.rebindUDP(local, peer); errno != 0 {
			so.device, so.nic = oldName, oldNIC
			if restore := so.rebindUDP(local, peer); restore != 0 {
				return restore
			}
			return errno
		}
	}
	return 0
}

func (so *sock) rebindUDP(local, peer tcpip.FullAddress) syscall.Errno {
	if errno := so.makeEp(so.net); errno != 0 {
		return errno
	}
	local.NIC = 0
	if e := so.ep.Bind(local); e != nil {
		so.dropEp()
		return errnoOf(e)
	}
	if peer.Addr.Len() != 0 {
		peer.NIC = so.bindNIC(so.net)
		if e := so.ep.Connect(peer); e != nil {
			so.dropEp()
			return errnoOf(e)
		}
	}
	if so.shut != 0 {
		// On an unconnected socket gVisor applies shutdown then reports ENOTCONN.
		so.ep.Shutdown(so.shut)
	}
	return 0
}

// connectedState is gVisor's unexported EndpointState.connected.
func connectedState(s tcp.EndpointState) bool {
	switch s {
	case tcp.StateEstablished, tcp.StateFinWait1, tcp.StateFinWait2, tcp.StateTimeWait,
		tcp.StateCloseWait, tcp.StateLastAck, tcp.StateClosing:
		return true
	}
	return false
}

func b2u(b bool) uint32 {
	if b {
		return 1
	}
	return 0
}

// takeErr is the error SO_ERROR would give, cleared as it is given.
func (so *sock) takeErr() tcpip.Error {
	if e := so.pendErr; e != nil {
		so.pendErr = nil
		return e
	}
	if so.ep == nil || so.taken {
		// gVisor keeps a hard error as its last error too: once
		// taken, the error state has no other to give.
		return nil
	}
	if so.typ == sockDgram {
		return so.ep.LastError() // an ICMP refusal's, taken once
	}
	e := so.ep.LastError()
	if tcp.EndpointState(so.ep.State()) == tcp.StateError {
		so.taken = true
	}
	return e
}

func (so *sock) getsockopt(arg []byte) ([]byte, syscall.Errno) {
	if len(arg) < 16 {
		return nil, syscall.EINVAL
	}
	le := binary.LittleEndian
	level, opt, n := le.Uint32(arg), le.Uint32(arg[4:]), le.Uint32(arg[8:])
	if level != solSocket || (opt != soError && opt != soReuseaddr && opt != soBroadcast) {
		return so.getOption(level, opt, n)
	}
	if n != 4 {
		return nil, syscall.ENOPROTOOPT
	}
	v := make([]byte, 4)
	switch le.Uint32(arg[4:]) {
	case soError:
		le.PutUint32(v, uint32(errnoOf(so.takeErr())))
	case soReuseaddr:
		le.PutUint32(v, b2u(so.reuse))
	case soBroadcast:
		le.PutUint32(v, b2u(so.bcast))
	default:
		return nil, syscall.ENOPROTOOPT
	}
	return v, 0
}

func (so *sock) send(arg []byte) ([]byte, syscall.Errno) {
	if len(arg) <= 8 || len(arg)-8 > int(so.srv.maxSend) {
		return nil, syscall.EINVAL
	}
	if so.ep == nil {
		return nil, syscall.EPIPE
	}
	if e := so.pendErr; e != nil {
		so.pendErr = nil
		return nil, errnoOf(e)
	}
	n, e := so.ep.Write(bytes.NewReader(arg[8:]), tcpip.WriteOptions{})
	if e != nil {
		return nil, errnoOf(e)
	}
	if n == 0 {
		return nil, syscall.EAGAIN
	}
	out := make([]byte, 8)
	binary.LittleEndian.PutUint32(out, uint32(n))
	return out, 0
}

// ReceiveQueueSizeOption counts readable TCP bytes or the first
// UDP payload. A socket with no endpoint has no queued data.
func (so *sock) fionread(arg []byte) ([]byte, syscall.Errno) {
	if len(arg) != 0 {
		return nil, syscall.EINVAL
	}
	body := make([]byte, 4)
	if so.ep != nil {
		n, err := so.ep.GetSockOptInt(tcpip.ReceiveQueueSizeOption)
		if err != nil {
			return nil, errnoOf(err)
		}
		binary.LittleEndian.PutUint32(body, uint32(n))
	}
	return body, 0
}

func (so *sock) recv(arg []byte) ([]byte, syscall.Errno) {
	if len(arg) < 8 {
		return nil, syscall.EINVAL
	}
	max := binary.LittleEndian.Uint32(arg)
	flags := binary.LittleEndian.Uint32(arg[4:])
	if flags&^nsRecvPeek != 0 || flags != 0 && so.srv.minor < 2 || max == 0 || max > so.srv.maxRecv {
		return nil, syscall.EINVAL
	}
	if so.ep == nil {
		return nil, syscall.ENOTCONN
	}
	buf := make([]byte, max)
	w := tcpip.SliceWriter(buf)
	res, e := so.ep.Read(&w, tcpip.ReadOptions{Peek: flags&nsRecvPeek != 0})
	if res.Count > 0 {
		// Bytes first, as Linux: an error waits behind them.
		return buf[:res.Count], 0
	}
	if pe := so.pendErr; pe != nil {
		so.pendErr = nil
		return nil, errnoOf(pe)
	}
	switch e.(type) {
	case nil:
		return nil, syscall.EAGAIN
	case *tcpip.ErrClosedForReceive:
		return []byte{}, 0 // the stream's end, every time from now
	}
	if tcp.EndpointState(so.ep.State()) == tcp.StateError {
		so.taken = true // Read gave the hard error itself
	}
	return nil, errnoOf(e)
}

func (so *sock) shutdown(arg []byte) syscall.Errno {
	if len(arg) < 8 {
		return syscall.EINVAL
	}
	var f tcpip.ShutdownFlags
	switch binary.LittleEndian.Uint32(arg) {
	case syscall.SHUT_RD:
		f = tcpip.ShutdownRead
	case syscall.SHUT_WR:
		f = tcpip.ShutdownWrite
	case syscall.SHUT_RDWR:
		f = tcpip.ShutdownRead | tcpip.ShutdownWrite
	default:
		return syscall.EINVAL
	}
	if so.ep == nil {
		return syscall.ENOTCONN
	}
	e := so.ep.Shutdown(f)
	if e == nil || so.typ == sockDgram {
		so.shut |= f
	}
	return errnoOf(e)
}

// maskLocked is the socket's mask by doc/netsock.md, 5: 0 with no
// connect or while one is in progress; else gVisor's readiness, with
// ERR exactly while an error is pending (gVisor shows ERR on every
// closed endpoint; Linux, and the spec, only until SO_ERROR or a call
// has given it).
func (so *sock) maskLocked() uint32 {
	if so.typ == sockDgram {
		// Live from SOCKET (doc/netsock.md, 9): writable until an
		// endpoint says otherwise; ERR while an error is pending.
		if so.ep == nil {
			return evOut
		}
		return uint32(so.ep.Readiness(waiter.EventMask(evAll))) & evAll
	}
	if so.ep == nil {
		return 0
	}
	switch tcp.EndpointState(so.ep.State()) {
	case tcp.StateListen:
		if so.shut&tcpip.ShutdownRead != 0 {
			return evOut | evHup
		}
		return uint32(so.ep.Readiness(waiter.EventIn)) & evIn
	case tcp.StateInitial, tcp.StateBound, tcp.StateConnecting, tcp.StateSynSent, tcp.StateSynRecv:
		return 0
	case tcp.StateError:
		if !so.taken {
			so.pendErr = so.ep.LastError()
			so.taken = true
		}
	}
	m := uint32(so.ep.Readiness(waiter.EventMask(evAll))) & evAll &^ evErr
	// gVisor can drop RDHUP once both directions have closed.
	if so.shut&tcpip.ShutdownRead != 0 {
		m |= evIn | evRdhup
	}
	if so.shut&tcpip.ShutdownWrite != 0 && m&evRdhup != 0 {
		m |= evHup
	}
	if so.pendErr != nil {
		m |= evErr
	}
	return m
}

// notifyLocked keeps the kernel's word true: a new sequence number
// and the mask, drawn together under so.mu, written if the mask is
// not the last one drawn.
func (so *sock) notifyLocked() {
	if so.closed {
		return
	}
	m := so.maskLocked()
	if m == so.mask {
		return
	}
	so.drawLocked(m)
}

// drawLocked draws the next sequence number with mask m and writes
// them. A socket at NETSOCK_SEQ_MAX (2^47 notifications) gets no more.
func (so *sock) drawLocked(m uint32) {
	if so.seq >= nsSeqMax {
		return
	}
	so.seq++
	so.mask = m
	b := make([]byte, 24)
	le := binary.LittleEndian
	le.PutUint64(b[0:], so.id)
	le.PutUint64(b[8:], so.seq)
	le.PutUint32(b[16:], m)
	if errors.Is(so.srv.write(message(notifyReady, 0, b)), syscall.ENOENT) {
		so.reclaimLocked()
	}
}

func (s *server) snapshot() []*sock {
	s.tmu.Lock()
	defer s.tmu.Unlock()
	all := make([]*sock, 0, len(s.socks))
	for _, so := range s.socks {
		all = append(all, so)
	}
	return all
}

// sweeper finds the sockets whose CLOSE was lost and that no change of
// readiness has notified since: every sweep it writes each socket's
// mask again under a new sequence number, which the kernel takes as
// any other (a wake that changes nothing but the number, which a
// reader takes as a stale bit) or answers ENOENT for an id it no
// longer holds.
func (s *server) sweeper() {
	tick := time.NewTicker(s.sweep)
	defer tick.Stop()
	for {
		select {
		case <-s.done:
			return
		case <-tick.C:
		}
		for _, so := range s.snapshot() {
			so.mu.Lock()
			if !so.closed {
				so.drawLocked(so.maskLocked())
				// A dying sender can lose even its no-reply abort.
				for id, t := range so.transfers {
					if time.Since(t.touched) > time.Minute {
						delete(so.transfers, id)
					}
				}
			}
			so.mu.Unlock()
		}
	}
}

// markDirty is the waiter entry's callback: it runs inside the stack
// (possibly under the endpoint's locks), so it only queues the socket.
func (s *server) markDirty(so *sock) {
	s.dmu.Lock()
	s.dirty[so] = struct{}{}
	s.dmu.Unlock()
	select {
	case s.kick <- struct{}{}:
	default:
	}
}

// notifier writes the readiness of every socket marked dirty.
func (s *server) notifier() {
	for {
		select {
		case <-s.done:
			return
		case <-s.kick:
		}
		s.dmu.Lock()
		batch := s.dirty
		s.dirty = map[*sock]struct{}{}
		s.dmu.Unlock()
		for so := range batch {
			so.mu.Lock()
			so.notifyLocked()
			so.mu.Unlock()
		}
	}
}
