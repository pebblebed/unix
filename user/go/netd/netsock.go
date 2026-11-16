// Copyright 2026 Pebblebed Management Company, LLC.

// The netsock server (PLAN.md, n2b; doc/netsock.md is the wire,
// files/netsock.h its numbers, transcribed below). The kernel's
// socket layer holds no protocol: socket(2), connect(2) and the rest
// on an AF_INET socket become requests on /dev/netsock, and this
// file answers them on gVisor's netstack, one tcpip.Endpoint a
// socket, made at its first connect on the stack route.go's rule
// chooses (the underlay's or Nebula's inside).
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
	"net/netip"
	"sync"
	"syscall"
	"time"
	"unsafe"

	"gvisor.dev/gvisor/pkg/syserr"
	"gvisor.dev/gvisor/pkg/tcpip"
	"gvisor.dev/gvisor/pkg/tcpip/network/ipv4"
	"gvisor.dev/gvisor/pkg/tcpip/stack"
	"gvisor.dev/gvisor/pkg/tcpip/transport/tcp"
	"gvisor.dev/gvisor/pkg/waiter"
)

// files/netsock.h, version 1.0.
const (
	nsMajor = 1
	nsMinor = 0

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
	opReservedLo = 9 // 9..16: SETSOCKOPT to GETPEERNAME, later grains
	opReservedHi = 16

	notifyInit  = 1
	notifyReady = 2

	evIn    = 0x0001
	evOut   = 0x0004
	evErr   = 0x0008
	evHup   = 0x0010
	evRdhup = 0x2000
	evAll   = 0x201d

	afInet      = 2
	sockStream  = 1
	ipprotoTCP  = 6
	solSocket   = 1
	soError     = 4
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
// "Policy is entirely in-daemon"): every request but INIT and CLOSE
// passes here with its caller and opcode, and the socket's network
// once chosen (CONNECT asks with it). For now everything is allowed;
// a refusal returns the errno the caller sees, and serve logs it.
func allow(c cred, op uint32, k netKind, chosen bool) syscall.Errno {
	_, _, _, _ = c, op, k, chosen
	return 0
}

// networks are the stacks a socket can reach.
type networks struct {
	under     *stack.Stack
	over      *stack.Stack // nil while Nebula is down
	overNet   netip.Prefix // the overlay's network, from the node's certificate
	underLoop tcpip.NICID  // the underlay's loopback NIC, whose 127/8 is no lease's
}

func (n *networks) view() routeView {
	v := routeView{}
	if n.over != nil {
		v.overlay = n.overNet
	}
	for nic, pas := range n.under.AllAddresses() {
		if nic == n.underLoop {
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

	mu      sync.Mutex
	ep      tcpip.Endpoint // nil until the first connect makes it
	net     netKind
	wq      waiter.Queue
	entry   waiter.Entry
	pendErr tcpip.Error // a hard error taken from ep, not yet given to the caller
	taken   bool        // ep's hard error has been taken (into pendErr, or by a recv)
	seq     uint64      // the last sequence number drawn
	mask    uint32      // the mask it was drawn with
	closed  bool
}

type server struct {
	dev   msgDev
	nets  *networks
	logf  func(string, ...any)
	allow func(c cred, op uint32, k netKind, chosen bool) syscall.Errno // the policy: allow, or a test's

	maxSend, maxRecv uint32

	tmu   sync.Mutex       // socks: taken alone, or after a sock's mu, never before one
	socks map[uint64]*sock // written by the reading goroutine, and by reclaim
	sweep time.Duration    // the period of the sweep for lost CLOSEs (nsSweep)

	dmu   sync.Mutex
	dirty map[*sock]struct{}
	kick  chan struct{}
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

func (s *server) reply(h inHeader, errno syscall.Errno, body []byte) {
	if errno != 0 {
		body = nil
	}
	s.write(message(-int32(errno), h.unique, body))
}

// handle answers one request.
func (s *server) handle(b []byte) {
	h, ok := parseIn(b)
	if !ok {
		s.logf("netsock: a request of %d bytes, its header says %d", len(b), h.len)
		if len(b) < nsInHdr || h.opcode == opInit || h.opcode == opClose {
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
	if h.opcode >= opReservedLo && h.opcode <= opReservedHi || h.opcode > opReservedHi {
		s.reply(h, syscall.ENOSYS, nil)
		return
	}
	s.tmu.Lock()
	so := s.socks[h.id]
	s.tmu.Unlock()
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
	default:
		errno = syscall.ENOSYS
	}
	// The notification before the reply (doc/netsock.md, 5's advice).
	so.notifyLocked()
	s.reply(h, errno, body)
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
	case typ != sockStream:
		return syscall.ESOCKTNOSUPPORT
	case proto != 0 && proto != ipprotoTCP:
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
	so := &sock{id: h.id, srv: s}
	so.entry = waiter.NewFunctionEntry(waiter.EventMask(evAll), func(waiter.EventMask) { s.markDirty(so) })
	s.socks[h.id] = so
	return 0
}

// close ends a socket as close(2) of its last descriptor: an orderly
// release, no linger. An id not held is dropped (doc/netsock.md, 3).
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
	if so.ep != nil {
		so.wq.EventUnregister(&so.entry)
		so.ep.Close()
	}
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
	if le.Uint32(arg[0:]) != 16 || le.Uint16(sa[0:]) != afInet {
		return syscall.EINVAL
	}
	port := binary.BigEndian.Uint16(sa[2:])
	addr := netip.AddrFrom4([4]byte(sa[4:8]))
	made := false
	if so.ep == nil {
		k, errno := chooseNetwork(so.srv.nets.view(), routeReq{remote: addr})
		if errno != 0 {
			return errno
		}
		if e := so.srv.allow(h.c, opConnect, k, true); e != 0 {
			so.srv.refused(h, e)
			return e
		}
		st := so.srv.nets.stack(k)
		if st == nil {
			return syscall.ENETUNREACH
		}
		ep, e := st.NewEndpoint(tcp.ProtocolNumber, ipv4.ProtocolNumber, &so.wq)
		if e != nil {
			return errnoOf(e)
		}
		so.ep, so.net, made = ep, k, true
		so.wq.EventRegister(&so.entry)
	}
	if !made && connectedState(tcp.EndpointState(so.ep.State())) {
		return syscall.EISCONN // gVisor answers 0 again; Linux does not
	}
	e := so.ep.Connect(tcpip.FullAddress{Addr: tcpip.AddrFrom4(addr.As4()), Port: port})
	switch e.(type) {
	case nil:
		return 0
	case *tcpip.ErrConnectStarted:
		return syscall.EINPROGRESS
	}
	if made && tcp.EndpointState(so.ep.State()) == tcp.StateInitial {
		// Refused before it started (no route): the socket is as it
		// was, and may connect again.
		so.wq.EventUnregister(&so.entry)
		so.ep.Close()
		so.ep = nil
	}
	return errnoOf(e)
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
	if le.Uint32(arg[0:]) != solSocket || le.Uint32(arg[4:]) != soError || le.Uint32(arg[8:]) != 4 {
		return nil, syscall.ENOPROTOOPT
	}
	v := make([]byte, 4)
	le.PutUint32(v, uint32(errnoOf(so.takeErr())))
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

func (so *sock) recv(arg []byte) ([]byte, syscall.Errno) {
	if len(arg) < 8 {
		return nil, syscall.EINVAL
	}
	max := binary.LittleEndian.Uint32(arg)
	if max == 0 || max > so.srv.maxRecv {
		return nil, syscall.EINVAL
	}
	if so.ep == nil {
		return nil, syscall.ENOTCONN
	}
	buf := make([]byte, max)
	w := tcpip.SliceWriter(buf)
	res, e := so.ep.Read(&w, tcpip.ReadOptions{})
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
	return errnoOf(so.ep.Shutdown(f))
}

// maskLocked is the socket's mask by doc/netsock.md, 5: 0 with no
// connect or while one is in progress; else gVisor's readiness, with
// ERR exactly while an error is pending (gVisor shows ERR on every
// closed endpoint; Linux, and the spec, only until SO_ERROR or a call
// has given it).
func (so *sock) maskLocked() uint32 {
	if so.ep == nil {
		return 0
	}
	switch tcp.EndpointState(so.ep.State()) {
	case tcp.StateInitial, tcp.StateBound, tcp.StateConnecting, tcp.StateSynSent, tcp.StateSynRecv:
		return 0
	case tcp.StateError:
		if !so.taken {
			so.pendErr = so.ep.LastError()
			so.taken = true
		}
	}
	m := uint32(so.ep.Readiness(waiter.EventMask(evAll))) & evAll &^ evErr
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

// sweeper finds the sockets whose CLOSE was lost and that no change of
// readiness has notified since: every sweep it writes each socket's
// mask again under a new sequence number, which the kernel takes as
// any other (a wake that changes nothing but the number, which a
// reader takes as a stale bit) or answers ENOENT for an id it no
// longer holds.
func (s *server) sweeper() {
	for {
		time.Sleep(s.sweep)
		s.tmu.Lock()
		all := make([]*sock, 0, len(s.socks))
		for _, so := range s.socks {
			all = append(all, so)
		}
		s.tmu.Unlock()
		for _, so := range all {
			so.mu.Lock()
			if !so.closed {
				so.drawLocked(so.maskLocked())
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
	for range s.kick {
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
