// Copyright 2026 Pebblebed Management Company, LLC.

// netsock.go against a fake /dev/netsock: one end of a SOCK_SEQPACKET
// pair (messages kept whole, as the device keeps them) is the
// server's device, and the test is the kernel on the other, speaking
// doc/netsock.md's wire. The peers are gVisor stacks on loopback
// NICs: the underlay's (setupLoopTCP, outer.go's own) and an overlay
// holding 192.168.100.2/24, so route.go's rule is exercised too.
package main

import (
	"bytes"
	"crypto/sha256"
	"encoding/binary"
	"fmt"
	"io"
	"net"
	"net/netip"
	"strings"
	"sync"
	"syscall"
	"testing"
	"time"

	"gvisor.dev/gvisor/pkg/tcpip"
	"gvisor.dev/gvisor/pkg/tcpip/adapters/gonet"
	"gvisor.dev/gvisor/pkg/tcpip/link/loopback"
	"gvisor.dev/gvisor/pkg/tcpip/network/ipv4"
	"gvisor.dev/gvisor/pkg/tcpip/ports"
	"gvisor.dev/gvisor/pkg/tcpip/stack"
	"gvisor.dev/gvisor/pkg/tcpip/transport/tcp"
	"gvisor.dev/gvisor/pkg/tcpip/transport/udp"
)

const (
	kMaxSend = 2040 // this kernel's 1.0 values (doc/netsock.md, 2)
	kMaxRecv = 4080
)

// logBuf keeps the server's log, shown only when a test fails (the
// server's goroutines outlive the test).
type logBuf struct {
	mu sync.Mutex
	b  strings.Builder
}

func (l *logBuf) logf(f string, a ...any) {
	l.mu.Lock()
	fmt.Fprintf(&l.b, f+"\n", a...)
	l.mu.Unlock()
}

type ready struct {
	seq  uint64
	mask uint32
}

// kernel is the test's side of the device.
type kernel struct {
	t      *testing.T
	fd     int
	unique uint64
	nextID uint64
	inits  int
	word   map[uint64]ready // per socket, the last notification taken
	notes  int
	// repeats: a mask may come again under a greater number (the
	// sweep's; allowed by doc/netsock.md, 5, refused by the other
	// tests, where it would be a notification for no change)
	repeats bool
	log     *logBuf
}

type rig struct {
	k           *kernel
	srv         *server
	under, over *stack.Stack
}

func newRig(t *testing.T) *rig { return newRigPolicy(t, nil) }

// rigOpts change the server a rig makes.
type rigOpts struct {
	noOverlay bool
	minor     uint32 // zero selects the current kernel
	policy    func(cred, uint32, netKind, bool) syscall.Errno
	dev       func(msgDev) msgDev // a wrapper of the fake device
	sweep     time.Duration
}

func newRigPolicy(t *testing.T, policy func(cred, uint32, netKind, bool) syscall.Errno) *rig {
	return newRigWith(t, rigOpts{policy: policy})
}

func newRigWith(t *testing.T, o rigOpts) *rig {
	t.Helper()
	under := stack.New(stack.Options{
		NetworkProtocols:   []stack.NetworkProtocolFactory{ipv4.NewProtocol},
		TransportProtocols: []stack.TransportProtocolFactory{tcp.NewProtocol, udp.NewProtocol},
	})
	if err := setupLoopTCP(under); err != nil {
		t.Fatal(err)
	}
	over := stack.New(stack.Options{
		NetworkProtocols:   []stack.NetworkProtocolFactory{ipv4.NewProtocol},
		TransportProtocols: []stack.TransportProtocolFactory{tcp.NewProtocol, udp.NewProtocol},
	})
	if e := over.CreateNIC(1, loopback.New()); e != nil {
		t.Fatal(e)
	}
	ov := tcpip.AddressWithPrefix{Address: tcpip.AddrFrom4([4]byte{192, 168, 100, 2}), PrefixLen: 24}
	if e := over.AddProtocolAddress(1, tcpip.ProtocolAddress{Protocol: ipv4.ProtocolNumber, AddressWithPrefix: ov}, stack.AddressProperties{}); e != nil {
		t.Fatal(e)
	}
	over.SetRouteTable([]tcpip.Route{{Destination: ov.Subnet(), NIC: 1}})
	nets := &networks{under: under, over: over}
	nets.overNet = netip.MustParsePrefix("192.168.100.2/24")
	if o.noOverlay {
		nets.over = nil
	}

	fds, err := syscall.Socketpair(syscall.AF_UNIX, syscall.SOCK_SEQPACKET|syscall.SOCK_CLOEXEC, 0)
	if err != nil {
		t.Fatal(err)
	}
	tv := syscall.Timeval{Sec: 10}
	if err := syscall.SetsockoptTimeval(fds[1], syscall.SOL_SOCKET, syscall.SO_RCVTIMEO, &tv); err != nil {
		t.Fatal(err)
	}
	lb := &logBuf{}
	var dev msgDev = fdDev{fds[0]}
	if o.dev != nil {
		dev = o.dev(dev)
	}
	srv := newServer(dev, nets, lb.logf)
	if o.policy != nil {
		srv.allow = o.policy
	}
	if o.sweep != 0 {
		srv.sweep = o.sweep
	}
	go srv.serve()
	k := &kernel{t: t, fd: fds[1], word: map[uint64]ready{}, log: lb, repeats: o.sweep != 0}
	t.Cleanup(func() {
		syscall.Close(fds[1])
		if t.Failed() {
			lb.mu.Lock()
			t.Logf("server's log:\n%s", lb.b.String())
			lb.mu.Unlock()
		}
	})
	if o.minor == 0 {
		o.minor = nsMinor
	}
	k.init(o.minor)
	return &rig{k: k, srv: srv, under: under, over: over}
}

func (k *kernel) send(op uint32, id uint64, arg []byte) uint64 {
	k.t.Helper()
	k.unique++
	m := make([]byte, nsInHdr+len(arg))
	le := binary.LittleEndian
	le.PutUint32(m[0:], uint32(len(m)))
	le.PutUint32(m[4:], op)
	le.PutUint64(m[8:], k.unique)
	le.PutUint64(m[16:], id)
	le.PutUint32(m[24:], 1000) // uid, gid, pid
	le.PutUint32(m[28:], 1000)
	le.PutUint32(m[32:], 42)
	copy(m[nsInHdr:], arg)
	_, err := syscall.Write(k.fd, m)
	for err == syscall.EINTR {
		_, err = syscall.Write(k.fd, m)
	}
	if err != nil {
		k.t.Fatalf("write: %v", err)
	}
	return k.unique
}

type outMsg struct {
	errno  int32
	unique uint64
	body   []byte
}

// next reads one message; a notification is checked and taken into
// the socket's word, as the kernel does.
func (k *kernel) next() outMsg {
	k.t.Helper()
	buf := make([]byte, nsOutHdr+nsIOMax)
	n, err := syscall.Read(k.fd, buf)
	for err == syscall.EINTR { // Go's preemption signals
		n, err = syscall.Read(k.fd, buf)
	}
	if err != nil {
		k.t.Fatalf("read: %v (words %v)", err, k.word)
	}
	if n < nsOutHdr {
		k.t.Fatalf("a message of %d bytes", n)
	}
	le := binary.LittleEndian
	m := outMsg{int32(le.Uint32(buf[4:])), le.Uint64(buf[8:]), buf[nsOutHdr:n]}
	if int(le.Uint32(buf[0:])) != n {
		k.t.Fatalf("len %d, message %d bytes", le.Uint32(buf[0:]), n)
	}
	if m.unique != 0 {
		if m.errno > 0 || m.errno < -511 || (m.errno != 0 && len(m.body) != 0) {
			k.t.Fatalf("reply %d: error %d with %d bytes", m.unique, m.errno, len(m.body))
		}
		return m
	}
	switch m.errno {
	case notifyInit:
		if len(m.body) != 16 || le.Uint32(m.body[0:]) != nsMajor || le.Uint32(m.body[4:]) != nsMinor || le.Uint32(m.body[8:]) != 0 {
			k.t.Fatalf("NOTIFY_INIT %x", m.body)
		}
		k.inits++
	case notifyReady:
		if len(m.body) != 24 {
			k.t.Fatalf("NOTIFY_READY of %d bytes", len(m.body))
		}
		id, seq, mask := le.Uint64(m.body[0:]), le.Uint64(m.body[8:]), le.Uint32(m.body[16:])
		if mask&^evAll != 0 || le.Uint32(m.body[20:]) != 0 || seq == 0 || seq > nsSeqMax {
			k.t.Fatalf("NOTIFY_READY %#x seq %d mask %#x", id, seq, mask)
		}
		// One writer per socket, under its lock: the numbers arrive in
		// order, each greater than the last.
		if w := k.word[id]; seq <= w.seq {
			k.t.Fatalf("socket %#x: seq %d after %d", id, seq, w.seq)
		}
		if mask == k.word[id].mask && !k.repeats {
			k.t.Fatalf("socket %#x: seq %d repeats mask %#x", id, seq, mask)
		}
		k.word[id] = ready{seq, mask}
		k.notes++
	default:
		k.t.Fatalf("notification code %d", m.errno)
	}
	return m
}

// call sends a request and returns its reply, taking notifications
// on the way.
func (k *kernel) call(op uint32, id uint64, arg []byte) (int32, []byte) {
	k.t.Helper()
	u := k.send(op, id, arg)
	for {
		m := k.next()
		if m.unique == 0 {
			continue
		}
		if m.unique != u {
			k.t.Fatalf("reply to %d, awaiting %d", m.unique, u)
		}
		return m.errno, m.body
	}
}

// waitFor takes notifications until the socket's word satisfies ok.
func (k *kernel) waitFor(id uint64, ok func(uint32) bool) uint32 {
	k.t.Helper()
	for !ok(k.word[id].mask) {
		if m := k.next(); m.unique != 0 {
			k.t.Fatalf("an unawaited reply %d", m.unique)
		}
	}
	return k.word[id].mask
}

func has(bits uint32) func(uint32) bool { return func(m uint32) bool { return m&bits != 0 } }

func (k *kernel) init(minor uint32) {
	arg := make([]byte, 32)
	le := binary.LittleEndian
	le.PutUint32(arg[0:], nsMajor)
	le.PutUint32(arg[4:], minor)
	le.PutUint32(arg[8:], kMaxSend)
	le.PutUint32(arg[12:], kMaxRecv)
	k.send(opInit, 0, arg)
	if m := k.next(); m.unique != 0 || k.inits != 1 {
		k.t.Fatalf("INIT answered %+v", m)
	}
}

func u32s(v ...uint32) []byte {
	b := make([]byte, 4*len(v))
	for i, x := range v {
		binary.LittleEndian.PutUint32(b[4*i:], x)
	}
	return b
}

func (k *kernel) socket() uint64 {
	k.t.Helper()
	k.nextID += 0x101
	if e, _ := k.call(opSocket, k.nextID, u32s(afInet, sockStream, 0, 0)); e != 0 {
		k.t.Fatalf("SOCKET: %d", e)
	}
	return k.nextID
}

func connectArg(ip [4]byte, port uint16) []byte {
	b := make([]byte, 24)
	binary.LittleEndian.PutUint32(b[0:], 16)
	binary.LittleEndian.PutUint16(b[8:], afInet)
	binary.BigEndian.PutUint16(b[10:], port)
	copy(b[12:], ip[:])
	return b
}

// connect makes a connected socket the way a blocking connect(2) does.
func (k *kernel) connect(ip [4]byte, port uint16) uint64 {
	k.t.Helper()
	id := k.socket()
	switch e, _ := k.call(opConnect, id, connectArg(ip, port)); e {
	case 0:
	case -int32(syscall.EINPROGRESS):
		if m := k.word[id].mask; m != 0 {
			k.t.Fatalf("connecting, mask %#x", m)
		}
		k.waitFor(id, has(evOut|evErr|evHup))
	default:
		k.t.Fatalf("CONNECT: %d", e)
	}
	if e, b := k.call(opGetsockopt, id, u32s(solSocket, soError, 4, 0)); e != 0 || binary.LittleEndian.Uint32(b) != 0 {
		k.t.Fatalf("SO_ERROR: %d %x", e, b)
	}
	return id
}

func sendArg(p []byte) []byte { return append(make([]byte, 8), p...) }

// sendAll sends p as the kernel cuts a blocking write: max_send at a
// time, waiting for OUT after -EAGAIN.
func (k *kernel) sendAll(id uint64, p []byte) (eagain int) {
	k.t.Helper()
	for len(p) > 0 {
		c := min(len(p), kMaxSend)
		e, b := k.call(opSend, id, sendArg(p[:c]))
		switch {
		case e == 0:
			n := int(binary.LittleEndian.Uint32(b))
			if len(b) != 8 || n < 1 || n > c {
				k.t.Fatalf("SEND's count %d of %d", n, c)
			}
			p = p[n:]
		case e == -int32(syscall.EAGAIN):
			eagain++
			if k.word[id].mask&evOut != 0 {
				k.t.Fatalf("-EAGAIN with OUT in the word (%#x): the notification did not come first", k.word[id].mask)
			}
			k.waitFor(id, has(evOut|evErr|evHup))
		default:
			k.t.Fatalf("SEND: %d", e)
		}
	}
	return eagain
}

// recvAll reads to the stream's end as a blocking read does.
func (k *kernel) recvAll(id uint64) []byte {
	k.t.Helper()
	var got []byte
	for {
		k.waitFor(id, has(evIn|evErr|evHup|evRdhup))
		e, b := k.call(opRecv, id, u32s(kMaxRecv, 0))
		switch {
		case e == 0 && len(b) == 0:
			return got
		case e == 0:
			got = append(got, b...)
		case e == -int32(syscall.EAGAIN):
			if k.word[id].mask&evIn != 0 {
				k.t.Fatalf("-EAGAIN with IN in the word")
			}
		default:
			k.t.Fatalf("RECV: %d", e)
		}
	}
}

// listen serves fn on each connection to the stack's ip:port.
func listen(t *testing.T, s *stack.Stack, nic tcpip.NICID, ip [4]byte, port uint16, fn func(net.Conn)) {
	t.Helper()
	l, err := gonet.ListenTCP(s, tcpip.FullAddress{NIC: nic, Addr: tcpip.AddrFrom4(ip), Port: port}, ipv4.ProtocolNumber)
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { l.Close() })
	go func() {
		for {
			c, err := l.Accept()
			if err != nil {
				return
			}
			go func() { defer c.Close(); fn(c) }()
		}
	}()
}

var lo = [4]byte{127, 0, 0, 1}

func TestInitAndUnknown(t *testing.T) {
	r := newRig(t)
	k := r.k
	old := newRigWith(t, rigOpts{minor: 1}).k
	for op := uint32(opListen); op <= opAccept; op++ {
		if e, _ := old.call(op, 7, nil); e != -int32(syscall.ENOSYS) {
			t.Errorf("opcode %d: %d, want -ENOSYS", op, e)
		}
	}
	if e, _ := k.call(99, 7, nil); e != -int32(syscall.ENOSYS) {
		t.Errorf("opcode 99: %d", e)
	}
	for _, op := range []uint32{opConnect, opGetsockopt, opSend, opRecv, opShutdown} {
		if e, _ := k.call(op, 0x77, make([]byte, 32)); e != -int32(syscall.EBADF) {
			t.Errorf("opcode %d on no socket: %d, want -EBADF", op, e)
		}
	}
	// A CLOSE of an id not held is dropped: the next reply is the
	// next request's.
	k.send(opClose, 0x77, nil)
	if e, _ := k.call(opSocket, 0x78, u32s(10, sockStream, 0, 0)); e != -int32(syscall.EAFNOSUPPORT) {
		t.Errorf("AF_INET6: %d", e)
	}
	if e, _ := k.call(opSocket, 0x78, u32s(afInet, 3, 0, 0)); e != -int32(syscall.ESOCKTNOSUPPORT) {
		t.Errorf("SOCK_RAW: %d", e)
	}
	if e, _ := k.call(opSocket, 0x78, u32s(afInet, sockStream, 17, 0)); e != -int32(syscall.EPROTONOSUPPORT) {
		t.Errorf("IPPROTO_UDP: %d", e)
	}
	if e, _ := k.call(opSocket, 0x78, u32s(afInet, sockDgram, ipprotoTCP, 0)); e != -int32(syscall.EPROTONOSUPPORT) {
		t.Errorf("SOCK_DGRAM, IPPROTO_TCP: %d", e)
	}
	if e, _ := k.call(opSocket, 0x79, u32s(afInet, sockDgram, ipprotoUDP, 0)); e != 0 {
		t.Errorf("SOCK_DGRAM: %d", e)
	}
	if e, _ := k.call(opSocket, 0x78, u32s(afInet, sockStream, ipprotoTCP, 0)); e != 0 {
		t.Errorf("IPPROTO_TCP: %d", e)
	}
}

func TestUnconnected(t *testing.T) {
	k := newRig(t).k
	id := k.socket()
	if e, _ := k.call(opRecv, id, u32s(100, 0)); e != -int32(syscall.ENOTCONN) {
		t.Errorf("RECV: %d, want -ENOTCONN", e)
	}
	if e, _ := k.call(opSend, id, sendArg([]byte("x"))); e != -int32(syscall.EPIPE) {
		t.Errorf("SEND: %d, want -EPIPE", e)
	}
	if e, _ := k.call(opShutdown, id, u32s(syscall.SHUT_WR, 0)); e != -int32(syscall.ENOTCONN) {
		t.Errorf("SHUTDOWN: %d, want -ENOTCONN", e)
	}
	if e, b := k.call(opGetsockopt, id, u32s(solSocket, soError, 4, 0)); e != 0 || !bytes.Equal(b, []byte{0, 0, 0, 0}) {
		t.Errorf("SO_ERROR: %d %x", e, b)
	}
	if e, _ := k.call(opGetsockopt, id, u32s(solSocket, 999, 4, 0)); e != -int32(syscall.ENOPROTOOPT) {
		t.Errorf("unknown option: %d, want -ENOPROTOOPT", e)
	}
	if e, _ := k.call(opRecv, id, u32s(kMaxRecv+1, 0)); e != -int32(syscall.EINVAL) {
		t.Errorf("RECV over max_recv: %d", e)
	}
	if k.notes != 0 {
		t.Errorf("%d notifications for a socket never connected", k.notes)
	}
}

// A request and its reply, a page each way, the stream's end.
func TestConnectSendRecv(t *testing.T) {
	r := newRig(t)
	k := r.k
	gotReq := make(chan string, 1)
	listen(t, r.under, loopNIC, lo, 8080, func(c net.Conn) {
		b := make([]byte, 64)
		n, _ := c.Read(b)
		gotReq <- string(b[:n])
		c.Write(bytes.Repeat([]byte("page "), 2000))
	})
	id := k.connect(lo, 8080)
	if m := k.word[id].mask; m&evOut == 0 || m&evErr != 0 {
		t.Fatalf("connected: mask %#x", m)
	}
	// Nothing to read yet: -EAGAIN, and no IN in the word.
	if e, _ := k.call(opRecv, id, u32s(kMaxRecv, 0)); e != -int32(syscall.EAGAIN) {
		t.Fatalf("RECV before the reply: %d", e)
	}
	k.sendAll(id, []byte("GET / HTTP/1.0\r\n\r\n"))
	if s := <-gotReq; s != "GET / HTTP/1.0\r\n\r\n" {
		t.Fatalf("the peer read %q", s)
	}
	got := k.recvAll(id)
	if want := bytes.Repeat([]byte("page "), 2000); !bytes.Equal(got, want) {
		t.Fatalf("read %d bytes, want %d", len(got), len(want))
	}
	if m := k.word[id].mask; m&(evIn|evRdhup) != evIn|evRdhup {
		t.Errorf("at the end, mask %#x: want IN and RDHUP", m)
	}
	// The end is answered every time.
	if e, b := k.call(opRecv, id, u32s(10, 0)); e != 0 || len(b) != 0 {
		t.Errorf("RECV after the end: %d, %d bytes", e, len(b))
	}
	if e, _ := k.call(opConnect, id, connectArg(lo, 8080)); e != -int32(syscall.EISCONN) {
		t.Errorf("a second CONNECT: %d, want -EISCONN", e)
	}
	k.send(opClose, id, nil)
	k.send(opClose, id, nil) // a second is dropped
	if e, _ := k.call(opRecv, id, u32s(10, 0)); e != -int32(syscall.EBADF) {
		t.Errorf("RECV after CLOSE: %d", e)
	}
}

// A refused connect: ERR with IN, OUT and HUP; SO_ERROR gives
// ECONNREFUSED once, and ERR leaves the word as it does.
func TestRefused(t *testing.T) {
	k := newRig(t).k
	id := k.socket()
	e, _ := k.call(opConnect, id, connectArg(lo, 9))
	if e != -int32(syscall.EINPROGRESS) && e != -int32(syscall.ECONNREFUSED) {
		t.Fatalf("CONNECT: %d", e)
	}
	if e == -int32(syscall.EINPROGRESS) {
		m := k.waitFor(id, has(evErr))
		if m&(evIn|evOut|evHup) != evIn|evOut|evHup {
			t.Errorf("refused: mask %#x, want IN, OUT, HUP with ERR", m)
		}
		e, b := k.call(opGetsockopt, id, u32s(solSocket, soError, 4, 0))
		if e != 0 || binary.LittleEndian.Uint32(b) != uint32(syscall.ECONNREFUSED) {
			t.Fatalf("SO_ERROR: %d %x", e, b)
		}
		if m := k.word[id].mask; m&evErr != 0 {
			t.Errorf("after SO_ERROR, mask %#x still ERR", m)
		}
		if e, b := k.call(opGetsockopt, id, u32s(solSocket, soError, 4, 0)); e != 0 || binary.LittleEndian.Uint32(b) != 0 {
			t.Errorf("a second SO_ERROR: %d %x", e, b)
		}
	}
	k.send(opClose, id, nil)
}

// Shutdown of the sending side: the peer reads the end, answers, and
// closes.
func TestShutdown(t *testing.T) {
	r := newRig(t)
	k := r.k
	listen(t, r.under, loopNIC, lo, 7001, func(c net.Conn) {
		b, _ := io.ReadAll(c)
		fmt.Fprintf(c, "read %d", len(b))
	})
	id := k.connect(lo, 7001)
	k.sendAll(id, []byte("hello"))
	if e, _ := k.call(opShutdown, id, u32s(syscall.SHUT_WR, 0)); e != 0 {
		t.Fatalf("SHUTDOWN: %d", e)
	}
	if e, _ := k.call(opSend, id, sendArg([]byte("x"))); e != -int32(syscall.EPIPE) {
		t.Errorf("SEND after SHUT_WR: %d, want -EPIPE", e)
	}
	if got := string(k.recvAll(id)); got != "read 5" {
		t.Errorf("the peer answered %q", got)
	}
	if e, _ := k.call(opShutdown, id, u32s(5, 0)); e != -int32(syscall.EINVAL) {
		t.Errorf("SHUTDOWN 5: %d", e)
	}
	k.send(opClose, id, nil)
}

// A client killed with a socket open: the kernel's CLOSE, and the
// peer reads the end.
func TestCloseReleases(t *testing.T) {
	r := newRig(t)
	k := r.k
	done := make(chan error, 1)
	listen(t, r.under, loopNIC, lo, 7002, func(c net.Conn) {
		c.SetReadDeadline(time.Now().Add(10 * time.Second))
		b, err := io.ReadAll(c)
		if err == nil && string(b) != "partial" {
			err = fmt.Errorf("read %q", b)
		}
		done <- err
	})
	id := k.connect(lo, 7002)
	k.sendAll(id, []byte("partial"))
	k.send(opClose, id, nil)
	if err := <-done; err != nil {
		t.Fatalf("the peer: %v", err)
	}
}

// Connect by destination: the overlay's network to the overlay's
// stack, loopback to the underlay's. The same port on each answers
// its own name.
func TestRouteByDestination(t *testing.T) {
	r := newRig(t)
	k := r.k
	listen(t, r.under, loopNIC, lo, 7000, func(c net.Conn) { io.WriteString(c, "underlay") })
	listen(t, r.over, 1, [4]byte{192, 168, 100, 2}, 7000, func(c net.Conn) { io.WriteString(c, "overlay") })
	for _, c := range []struct {
		ip   [4]byte
		want string
	}{{lo, "underlay"}, {[4]byte{192, 168, 100, 2}, "overlay"}} {
		id := k.connect(c.ip, 7000)
		if got := string(k.recvAll(id)); got != c.want {
			t.Errorf("%v: %q, want %q", c.ip, got, c.want)
		}
		k.send(opClose, id, nil)
	}
	// Nothing on the overlay but its own address: 192.168.100.9 is
	// routed there, and has no host.
	id := k.socket()
	e, _ := k.call(opConnect, id, connectArg([4]byte{192, 168, 100, 9}, 7000))
	if e == 0 {
		t.Errorf("CONNECT to an overlay address with no host: 0")
	}
	k.send(opClose, id, nil)
}

// A flood: a megabyte to a peer that reads nothing for a while. The
// send buffer fills, SEND answers -EAGAIN with OUT already gone from
// the word, OUT returns as the peer reads, and every byte arrives in
// order. Then a hundred sockets at once, each echoed.
func TestFlood(t *testing.T) {
	r := newRig(t)
	k := r.k
	sum := make(chan [32]byte, 1)
	listen(t, r.under, loopNIC, lo, 7003, func(c net.Conn) {
		time.Sleep(300 * time.Millisecond)
		h := sha256.New()
		io.Copy(h, c)
		sum <- [32]byte(h.Sum(nil))
	})
	data := make([]byte, 4*tcpBufMax)
	for i := range data {
		data[i] = byte(i*7 + i>>11)
	}
	id := k.connect(lo, 7003)
	eagain := k.sendAll(id, data)
	k.send(opClose, id, nil)
	if got := <-sum; got != sha256.Sum256(data) {
		t.Fatalf("the peer's bytes differ")
	}
	if eagain == 0 {
		t.Errorf("%d bytes sent with no -EAGAIN: the buffer is not bounded", len(data))
	}
	t.Logf("%d bytes, %d -EAGAIN, %d notifications", len(data), eagain, k.notes)

	listen(t, r.under, loopNIC, lo, 7004, func(c net.Conn) { io.Copy(c, c) })
	const many = 100
	ids := make([]uint64, many)
	for i := range ids {
		ids[i] = k.socket()
		if e, _ := k.call(opConnect, ids[i], connectArg(lo, 7004)); e != -int32(syscall.EINPROGRESS) && e != 0 {
			t.Fatalf("CONNECT %d: %d", i, e)
		}
	}
	for i, id := range ids {
		k.waitFor(id, has(evOut|evErr))
		k.sendAll(id, []byte(fmt.Sprintf("socket %d", i)))
		if e, _ := k.call(opShutdown, id, u32s(syscall.SHUT_WR, 0)); e != 0 {
			t.Fatalf("SHUTDOWN %d: %d", i, e)
		}
	}
	for i, id := range ids {
		if got, want := string(k.recvAll(id)), fmt.Sprintf("socket %d", i); got != want {
			t.Errorf("%q, want %q", got, want)
		}
		k.send(opClose, id, nil)
	}
}

// netd restarted: the new server holds none of the old ids.
func TestRestart(t *testing.T) {
	r := newRig(t)
	id := r.k.socket()
	r2 := newRig(t)
	if e, _ := r2.k.call(opRecv, id, u32s(10, 0)); e != -int32(syscall.EBADF) {
		t.Errorf("an old id on a new server: %d, want -EBADF", e)
	}
}

// The policy's one place: a refusal is the caller's errno, answered
// once, and logged with the caller.
func TestPolicyRefuses(t *testing.T) {
	var mu sync.Mutex
	var seen []cred
	r := newRigPolicy(t, func(c cred, op uint32, k netKind, chosen bool) syscall.Errno {
		mu.Lock()
		seen = append(seen, c)
		mu.Unlock()
		if op == opConnect && chosen && k == netOver {
			return syscall.EACCES
		}
		return 0
	})
	k := r.k
	listen(t, r.under, loopNIC, lo, 7005, func(c net.Conn) { io.WriteString(c, "allowed") })
	id := k.connect(lo, 7005)
	if got := string(k.recvAll(id)); got != "allowed" {
		t.Errorf("the underlay: %q", got)
	}
	id = k.socket()
	if e, _ := k.call(opConnect, id, connectArg([4]byte{192, 168, 100, 2}, 7005)); e != -int32(syscall.EACCES) {
		t.Errorf("CONNECT into the overlay: %d, want -EACCES", e)
	}
	// One reply only: the next request's is the next message.
	if e, _ := k.call(opRecv, id, u32s(10, 0)); e != -int32(syscall.ENOTCONN) {
		t.Errorf("RECV after the refusal: %d, want -ENOTCONN", e)
	}
	k.log.mu.Lock()
	logged := k.log.b.String()
	k.log.mu.Unlock()
	if !strings.Contains(logged, "netsock: refused opcode 4 on socket") || !strings.Contains(logged, "uid 1000 gid 1000 pid 42") {
		t.Errorf("no refusal logged: %q", logged)
	}
	mu.Lock()
	defer mu.Unlock()
	for _, c := range seen {
		if c != (cred{1000, 1000, 42}) {
			t.Errorf("the policy saw %+v", c)
		}
	}
}

// goneDev is the kernel's answer for an id it has freed: a
// NOTIFY_READY naming one is ENOENT (doc/netsock.md, 1).
type goneDev struct {
	msgDev
	mu   sync.Mutex
	gone map[uint64]bool
}

func (d *goneDev) writeMsg(b []byte) error {
	le := binary.LittleEndian
	if len(b) == nsOutHdr+24 && le.Uint64(b[8:]) == 0 && int32(le.Uint32(b[4:])) == notifyReady {
		d.mu.Lock()
		g := d.gone[le.Uint64(b[nsOutHdr:])]
		d.mu.Unlock()
		if g {
			return syscall.ENOENT
		}
	}
	return d.msgDev.writeMsg(b)
}

// A CLOSE that never comes (its sender died while every slot was
// taken): the kernel freed the id, so the next notification for it,
// the sweep's at the latest, is ENOENT, and netd releases the socket.
// The peer reads the end, and the id is gone from netd's table.
func TestLostClose(t *testing.T) {
	gd := &goneDev{gone: map[uint64]bool{}}
	r := newRigWith(t, rigOpts{dev: func(d msgDev) msgDev { gd.msgDev = d; return gd }, sweep: 50 * time.Millisecond})
	k := r.k
	done := make(chan error, 1)
	listen(t, r.under, loopNIC, lo, 7006, func(c net.Conn) {
		c.SetReadDeadline(time.Now().Add(10 * time.Second))
		_, err := io.ReadAll(c)
		done <- err
	})
	id := k.connect(lo, 7006)
	keep := k.connect(lo, 7006) // another, still held: the sweep leaves it be
	gd.mu.Lock()
	gd.gone[id] = true
	gd.mu.Unlock()
	if err := <-done; err != nil {
		t.Fatalf("the peer: %v", err)
	}
	if e, _ := k.call(opRecv, id, u32s(10, 0)); e != -int32(syscall.EBADF) {
		t.Errorf("the lost socket's id: %d, want -EBADF", e)
	}
	time.Sleep(150 * time.Millisecond) // three sweeps
	if e, _ := k.call(opRecv, keep, u32s(10, 0)); e != -int32(syscall.EAGAIN) {
		t.Errorf("the kept socket: %d, want -EAGAIN", e)
	}
	if n := k.word[keep].seq; n < 3 {
		t.Errorf("the kept socket's seq is %d after sweeps", n)
	}
	k.log.mu.Lock()
	logged := k.log.b.String()
	k.log.mu.Unlock()
	if !strings.Contains(logged, fmt.Sprintf("netsock: socket %#x is gone from the kernel: released", id)) {
		t.Errorf("no release logged: %q", logged)
	}
}

// The datagram half of the wire (doc/netsock.md, 9).

func (k *kernel) dgram() uint64 {
	k.t.Helper()
	k.nextID += 0x101
	if e, _ := k.call(opSocket, k.nextID, u32s(afInet, sockDgram, 0, 0)); e != 0 {
		k.t.Fatalf("SOCKET: %d", e)
	}
	return k.nextID
}

func sendtoArg(ip [4]byte, port uint16, payload []byte, to bool) []byte {
	b := make([]byte, 24, 24+len(payload))
	if to {
		binary.LittleEndian.PutUint32(b[4:], 16)
		binary.LittleEndian.PutUint16(b[8:], afInet)
		binary.BigEndian.PutUint16(b[10:], port)
		copy(b[12:], ip[:])
	}
	return append(b, payload...)
}

// name is a reply's struct sockaddr_in.
func name(t *testing.T, b []byte, off int) netip.AddrPort {
	t.Helper()
	if binary.LittleEndian.Uint16(b[off:]) != afInet {
		t.Fatalf("family %d", binary.LittleEndian.Uint16(b[off:]))
	}
	return netip.AddrPortFrom(netip.AddrFrom4([4]byte(b[off+4:off+8])), binary.BigEndian.Uint16(b[off+2:]))
}

func (k *kernel) sockname(id uint64, op uint32) (int32, netip.AddrPort) {
	k.t.Helper()
	e, b := k.call(op, id, nil)
	if e != 0 {
		return e, netip.AddrPort{}
	}
	if len(b) != 24 || binary.LittleEndian.Uint32(b) != 16 {
		k.t.Fatalf("a name of %d bytes: %x", len(b), b)
	}
	return 0, name(k.t, b, 8)
}

func optArg(opt uint32, val []byte) []byte {
	b := make([]byte, 32)
	binary.LittleEndian.PutUint32(b[0:], solSocket)
	binary.LittleEndian.PutUint32(b[4:], opt)
	binary.LittleEndian.PutUint32(b[8:], uint32(len(val)))
	copy(b[16:], val)
	return b
}

func TestDatagramPeek(t *testing.T) {
	k := newRig(t).k
	a, b := k.dgram(), k.dgram()
	if e, _ := k.call(opBind, a, connectArg(lo, 40001)); e != 0 {
		t.Fatalf("BIND: %d", e)
	}
	for _, payload := range []string{"ping", ""} {
		if e, _ := k.call(opRecvfrom, a, u32s(0, nsRecvPeek)); e != -int32(syscall.EAGAIN) {
			t.Fatalf("empty queue: %d", e)
		}
		if e, _ := k.call(opSendto, b, sendtoArg(lo, 40001, []byte(payload), true)); e != 0 {
			t.Fatalf("SENDTO: %d", e)
		}
		k.waitFor(a, has(evIn))
		_, src := k.sockname(b, opSockname)
		if e, _ := k.call(opRecvfrom, a, u32s(2, nsRecvPeek|0x20)); e != -int32(syscall.EINVAL) {
			t.Fatalf("unknown RECVFROM flag: %d", e)
		}
		for _, max := range []uint32{0, 2, 100, 0} {
			e, r := k.call(opRecvfrom, a, u32s(max, nsRecvPeek))
			if e != 0 || len(r) < 24 || binary.LittleEndian.Uint32(r) != uint32(len(payload)) ||
				binary.LittleEndian.Uint32(r[4:]) != nsAddrLen || name(t, r, 8) != netip.AddrPortFrom(netip.AddrFrom4(lo), src.Port()) ||
				string(r[24:]) != payload[:min(len(payload), int(max))] || k.word[a].mask&evIn == 0 {
				t.Fatalf("peek %q max %d: %d %x mask %#x", payload, max, e, r, k.word[a].mask)
			}
		}
		if e, r := k.call(opRecvfrom, a, u32s(100, 0)); e != 0 || len(r) < 24 || string(r[24:]) != payload {
			t.Fatalf("after peeks: %d %x", e, r)
		}
		k.waitFor(a, func(m uint32) bool { return m&evIn == 0 })
	}
}

func TestDatagrams(t *testing.T) {
	k := newRig(t).k
	a, b := k.dgram(), k.dgram()
	// Live from SOCKET: OUT, before the reply.
	if m := k.word[a].mask; m != evOut {
		t.Errorf("a fresh datagram socket's mask %#x, want OUT", m)
	}
	if e, n := k.sockname(a, opSockname); e != 0 || n.String() != "0.0.0.0:0" {
		t.Errorf("GETSOCKNAME fresh: %d %v", e, n)
	}
	if e, _ := k.sockname(a, opPeername); e != -int32(syscall.ENOTCONN) {
		t.Errorf("GETPEERNAME fresh: %d", e)
	}
	if e, _ := k.call(opRecvfrom, a, u32s(100, 0)); e != -int32(syscall.EAGAIN) {
		t.Errorf("RECVFROM unbound: %d", e)
	}
	if e, _ := k.call(opSendto, a, sendtoArg(lo, 0, []byte("x"), false)); e != -int32(syscall.EDESTADDRREQ) {
		t.Errorf("SENDTO, no address, no peer: %d", e)
	}
	if e, _ := k.call(opBind, a, connectArg(lo, 40001)); e != 0 {
		t.Fatalf("BIND: %d", e)
	}
	if e, _ := k.call(opBind, a, connectArg(lo, 40002)); e != -int32(syscall.EINVAL) {
		t.Errorf("BIND again: %d", e)
	}
	if e, _ := k.call(opBind, b, connectArg(lo, 40001)); e != -int32(syscall.EADDRINUSE) {
		t.Errorf("BIND in use: %d", e)
	}
	if e, _ := k.call(opBind, b, connectArg([4]byte{10, 9, 9, 9}, 40001)); e != -int32(syscall.EADDRNOTAVAIL) {
		t.Errorf("BIND not local: %d", e)
	}
	if e, n := k.sockname(a, opSockname); e != 0 || n.String() != "127.0.0.1:40001" {
		t.Errorf("GETSOCKNAME bound: %d %v", e, n)
	}
	// An ephemeral bind to INADDR_ANY draws a port at the bind
	// (PEB-1113): on the overlay while it is up, and the send below
	// moves the endpoint to the underlay keeping the port.
	if e, _ := k.call(opBind, b, connectArg([4]byte{}, 0)); e != 0 {
		t.Fatalf("BIND any:0: %d", e)
	}
	e0, bn0 := k.sockname(b, opSockname)
	if e0 != 0 || bn0.Port() == 0 || bn0.Addr().String() != "0.0.0.0" {
		t.Errorf("GETSOCKNAME after any:0: %d %v", e0, bn0)
	}
	if e, r := k.call(opSendto, b, sendtoArg(lo, 40001, []byte("ping"), true)); e != 0 || binary.LittleEndian.Uint32(r) != 4 {
		t.Fatalf("SENDTO: %d %x", e, r)
	}
	_, bn := k.sockname(b, opSockname)
	if bn.Port() != bn0.Port() || bn.Addr().String() != "0.0.0.0" {
		t.Errorf("the port did not survive the move to the underlay: %v then %v", bn0, bn)
	}
	k.waitFor(a, has(evIn))
	e, r := k.call(opRecvfrom, a, u32s(2, 0))
	if e != 0 || len(r) != 24+2 || binary.LittleEndian.Uint32(r) != 4 || string(r[24:]) != "pi" ||
		name(t, r, 8).Port() != bn.Port() {
		t.Fatalf("RECVFROM cut to 2: %d %x", e, r)
	}
	if e, _ := k.call(opRecvfrom, a, u32s(100, 0)); e != -int32(syscall.EAGAIN) {
		t.Errorf("RECVFROM after: %d (the rest is gone)", e)
	}
	k.waitFor(a, func(m uint32) bool { return m&evIn == 0 })
	// An empty datagram, then a connect and the peer's filter.
	k.call(opSendto, b, sendtoArg(lo, 40001, nil, true))
	k.waitFor(a, has(evIn))
	if e, r := k.call(opRecvfrom, a, u32s(100, 0)); e != 0 || len(r) != 24 || binary.LittleEndian.Uint32(r) != 0 {
		t.Errorf("an empty datagram: %d %x", e, r)
	}
	if e, _ := k.call(opConnect, a, connectArg(lo, bn.Port())); e != 0 {
		t.Fatalf("CONNECT: %d", e)
	}
	if e, n := k.sockname(a, opPeername); e != 0 || n != netip.AddrPortFrom(netip.AddrFrom4(lo), bn.Port()) {
		t.Errorf("GETPEERNAME: %d %v", e, n)
	}
	if e, _ := k.call(opSendto, a, sendtoArg(lo, 0, []byte("to the peer"), false)); e != 0 {
		t.Errorf("SENDTO the peer: %d", e)
	}
	k.waitFor(b, has(evIn))
	if e, r := k.call(opRecvfrom, b, u32s(100, 0)); e != 0 || string(r[24:]) != "to the peer" {
		t.Errorf("the peer's datagram: %d %q", e, r)
	}
	// AF_UNSPEC forgets the peer.
	if e, _ := k.call(opConnect, a, make([]byte, 24)); e != 0 {
		t.Errorf("CONNECT AF_UNSPEC: %d", e)
	}
	if e, _ := k.sockname(a, opPeername); e != -int32(syscall.ENOTCONN) {
		t.Errorf("GETPEERNAME after AF_UNSPEC: %d", e)
	}
	// The options.
	one := u32s(1)
	for _, o := range []uint32{soReuseaddr, soBroadcast} {
		if e, _ := k.call(opSetsockopt, a, optArg(o, one)); e != 0 {
			t.Errorf("SETSOCKOPT %d: %d", o, e)
		}
		if e, v := k.call(opGetsockopt, a, u32s(solSocket, o, 4, 0)); e != 0 || !bytes.Equal(v, one) {
			t.Errorf("GETSOCKOPT %d: %d %x", o, e, v)
		}
		if e, _ := k.call(opSetsockopt, a, optArg(o, []byte{1})); e != -int32(syscall.EINVAL) {
			t.Errorf("SETSOCKOPT %d of 1 byte: %d", o, e)
		}
	}
	if e, _ := k.call(opSetsockopt, a, optArg(soBindToDev, []byte("nosuch0"))); e != -int32(syscall.ENODEV) {
		t.Errorf("SO_BINDTODEVICE nosuch0: %d", e)
	}
	for _, d := range []string{"lo", ""} {
		if e, _ := k.call(opSetsockopt, a, optArg(soBindToDev, []byte(d))); e != 0 {
			t.Errorf("SO_BINDTODEVICE %q: %d", d, e)
		}
	}
	if e, _ := k.call(opSetsockopt, a, optArg(99, one)); e != -int32(syscall.ENOPROTOOPT) {
		t.Errorf("an unknown option: %d", e)
	}
	// SO_REUSEADDR on both lets two sockets share a port.
	c, d := k.dgram(), k.dgram()
	k.call(opSetsockopt, c, optArg(soReuseaddr, one))
	k.call(opSetsockopt, d, optArg(soReuseaddr, one))
	if e, _ := k.call(opBind, c, connectArg(lo, 40005)); e != 0 {
		t.Errorf("BIND c: %d", e)
	}
	if e, _ := k.call(opBind, d, connectArg(lo, 40005)); e != 0 {
		t.Errorf("BIND d on c's port with SO_REUSEADDR: %d", e)
	}
	// Overlay by destination, and its own address names the overlay.
	o := k.dgram()
	if e, _ := k.call(opBind, o, connectArg([4]byte{192, 168, 100, 2}, 40006)); e != 0 {
		t.Errorf("BIND on the overlay's address: %d", e)
	}
	if e, n := k.sockname(o, opSockname); e != 0 || n.String() != "192.168.100.2:40006" {
		t.Errorf("GETSOCKNAME on the overlay: %d %v", e, n)
	}
	for _, id := range []uint64{a, b, c, d, o} {
		k.send(opClose, id, nil)
	}
}

// Model eth0 with a separate synchronous link. A successful send to
// its address has already passed through the receiving NIC when we
// check the wildcard socket. Prove the link works with an explicit bind.
func TestBindAnyPort(t *testing.T) {
	for _, tc := range []struct {
		name string
		down bool
	}{
		{"overlay", false},
		{"no overlay", true},
	} {
		t.Run(tc.name, func(t *testing.T) {
			r := newRigWith(t, rigOpts{noOverlay: tc.down})
			k := r.k
			const port = 9000
			any := [4]byte{}
			wire := [4]byte{10, 0, 2, 15}
			dst := [4]byte{192, 168, 100, 2}
			if tc.down {
				dst = lo
			}
			bind := func(id uint64, ip [4]byte, p uint16, want syscall.Errno) {
				t.Helper()
				if e, _ := k.call(opBind, id, connectArg(ip, p)); e != -int32(want) {
					t.Fatalf("bind %v:%d got %d, want %d", ip, p, e, -int32(want))
				}
			}
			send := func(ip [4]byte, p uint16) {
				t.Helper()
				id := k.dgram()
				if e, _ := k.call(opSendto, id, sendtoArg(ip, p, []byte("ping"), true)); e != 0 {
					t.Fatalf("send to %v:%d got %d", ip, p, e)
				}
				k.send(opClose, id, nil)
			}
			receive := func(id uint64, ip [4]byte) {
				t.Helper()
				k.waitFor(id, has(evIn))
				if e, b := k.call(opRecvfrom, id, u32s(16, 0)); e != 0 || string(b[24:]) != "ping" || name(t, b, 8).Addr().As4() != ip {
					t.Fatalf("recv from %v got %d %x", ip, e, b)
				}
			}
			a, b := k.dgram(), k.dgram()
			bind(a, any, port, 0)
			bind(b, any, port, syscall.EADDRINUSE)
			bind(b, dst, port, syscall.EADDRINUSE)

			// Even an eth0 that acquires its address after bind must
			// stay out of the wildcard's receive set.
			if e := r.under.CreateNIC(outerNIC, loopback.New()); e != nil {
				t.Fatal(e)
			}
			o := outerNet{Stack: r.under}
			if err := o.setAddr(netip.PrefixFrom(netip.AddrFrom4(wire), 24), netip.Addr{}); err != nil {
				t.Fatal(err)
			}
			bind(b, wire, port+1, 0)
			send(wire, port+1)
			receive(b, wire)
			send(wire, port)
			if !tc.down {
				send(lo, port)
			}
			if e, data := k.call(opRecvfrom, a, u32s(16, 0)); e != -int32(syscall.EAGAIN) {
				t.Fatalf("unexpected delivery to wildcard: %d %x", e, data)
			}
			send(dst, port)
			receive(a, dst)
			if e, n := k.sockname(a, opSockname); e != 0 || n.String() != "0.0.0.0:9000" {
				t.Fatalf("wildcard name: %d %v", e, n)
			}
			if tc.down {
				// Clearing SO_BINDTODEVICE on a netLoop wildcard must never
				// lift loopback confinement onto eth0. Explicitly naming eth0
				// exposes the wire; clearing it restores loopback confinement.
				if e, _ := k.call(opSetsockopt, a, optArg(soBindToDev, nil)); e != 0 {
					t.Fatalf("clear device on netLoop: %d", e)
				}
				send(wire, port)
				if e, data := k.call(opRecvfrom, a, u32s(16, 0)); e != -int32(syscall.EAGAIN) {
					t.Fatalf("wire leaked after empty SO_BINDTODEVICE: %d %x", e, data)
				}
				if e, _ := k.call(opSetsockopt, a, optArg(soBindToDev, []byte("eth0"))); e != 0 {
					t.Fatalf("bind netLoop to eth0: %d", e)
				}
				send(lo, port)
				if e, data := k.call(opRecvfrom, a, u32s(16, 0)); e != -int32(syscall.EAGAIN) {
					t.Fatalf("loopback leaked while bound to eth0: %d %x", e, data)
				}
				send(wire, port)
				receive(a, wire)
				if e, _ := k.call(opSetsockopt, a, optArg(soBindToDev, nil)); e != 0 {
					t.Fatalf("restore netLoop confinement: %d", e)
				}
				send(wire, port)
				if e, data := k.call(opRecvfrom, a, u32s(16, 0)); e != -int32(syscall.EAGAIN) {
					t.Fatalf("wire leaked after clearing eth0 on netLoop: %d %x", e, data)
				}
				send(lo, port)
				receive(a, lo)
			}
			c, d := k.dgram(), k.dgram()
			for _, id := range []uint64{c, d} {
				if e, _ := k.call(opSetsockopt, id, optArg(soReuseaddr, u32s(1))); e != 0 {
					t.Fatalf("SO_REUSEADDR: %d", e)
				}
				bind(id, any, port+2, 0)
			}
			for _, id := range []uint64{a, b, c, d} {
				k.send(opClose, id, nil)
			}
		})
	}
}

// Losing the NIC must fail the bind, never leave an unrestricted
// wildcard endpoint behind.
func TestBindAnyMissingLoopback(t *testing.T) {
	r := newRigWith(t, rigOpts{noOverlay: true})
	if e := r.under.RemoveNIC(loopNIC); e != nil {
		t.Fatal(e)
	}
	id := r.k.dgram()
	for i := 0; i < 2; i++ {
		if e, _ := r.k.call(opBind, id, connectArg([4]byte{}, 9000)); e != -int32(syscall.ENODEV) {
			t.Fatalf("bind without loopback: %d, want -ENODEV", e)
		}
	}
	r.k.send(opClose, id, nil)
}

// A bind to INADDR_ANY port 0 draws a port at the bind (PEB-1113),
// as Linux does. Path A (the overlay up): the endpoint is on the
// overlay at the bind, so datagrams to the drawn port are received
// before the socket's first send; the first send to the underlay
// moves the endpoint keeping the port; the port is reserved on the
// stack the endpoint is not on, so that stack's allocator does not
// draw it for another socket; the reservations are released at close.
func TestBindPort0(t *testing.T) {
	r := newRig(t)
	k := r.k

	// The draw at the bind, and getsockname says it.
	a := k.dgram()
	if e, _ := k.call(opBind, a, connectArg([4]byte{}, 0)); e != 0 {
		t.Fatalf("BIND any:0: %d", e)
	}
	e0, pa := k.sockname(a, opSockname)
	if e0 != 0 || pa.Port() == 0 || pa.Addr().String() != "0.0.0.0" {
		t.Fatalf("GETSOCKNAME after any:0: %d %v", e0, pa)
	}

	// Received over the overlay before any send: a peer on the
	// overlay sends to the drawn port, and a, having sent nothing,
	// receives it.
	b := k.dgram()
	if e, _ := k.call(opBind, b, connectArg([4]byte{192, 168, 100, 2}, 0)); e != 0 {
		t.Fatalf("BIND overlay: %d", e)
	}
	_, pb := k.sockname(b, opSockname)
	if e, res := k.call(opSendto, b, sendtoArg([4]byte{192, 168, 100, 2}, pa.Port(), []byte("over"), true)); e != 0 || binary.LittleEndian.Uint32(res) != 4 {
		t.Fatalf("SENDTO over the overlay: %d %x", e, res)
	}
	k.waitFor(a, has(evIn))
	if e, res := k.call(opRecvfrom, a, u32s(100, 0)); e != 0 || string(res[24:]) != "over" ||
		name(t, res, 8).Port() != pb.Port() {
		t.Fatalf("RECVFROM before any send: %d %x", e, res)
	}

	// The move: a's first send goes to the underlay, the endpoint
	// moves there keeping the port, a datagram to the drawn port
	// arrives, and a's reply carries the port.
	c := k.dgram()
	if e, _ := k.call(opBind, c, connectArg(lo, 0)); e != 0 {
		t.Fatalf("BIND loopback: %d", e)
	}
	_, pc := k.sockname(c, opSockname)
	if e, _ := k.call(opSendto, a, sendtoArg(lo, pc.Port(), []byte("moved"), true)); e != 0 {
		t.Fatalf("SENDTO the move: %d", e)
	}
	if e, n := k.sockname(a, opSockname); e != 0 || n.Port() != pa.Port() {
		t.Errorf("the port did not survive the move: %v then %v", pa, n)
	}
	k.waitFor(c, has(evIn))
	if e, res := k.call(opRecvfrom, c, u32s(100, 0)); e != 0 || string(res[24:]) != "moved" ||
		name(t, res, 8).Port() != pa.Port() {
		t.Fatalf("the move's datagram, or its source is not the drawn port: %d %x", e, res)
	}
	if e, _ := k.call(opSendto, c, sendtoArg(lo, pa.Port(), []byte("arrived"), true)); e != 0 {
		t.Fatalf("SENDTO the drawn port: %d", e)
	}
	k.waitFor(a, has(evIn))
	if e, res := k.call(opRecvfrom, a, u32s(100, 0)); e != 0 || string(res[24:]) != "arrived" ||
		name(t, res, 8).Port() != pc.Port() {
		t.Fatalf("RECVFROM after the move: %d %x", e, res)
	}
	if e, _ := k.call(opSendto, a, sendtoArg(lo, pc.Port(), []byte("reply"), true)); e != 0 {
		t.Fatalf("SENDTO the reply: %d", e)
	}
	k.waitFor(c, has(evIn))
	if e, res := k.call(opRecvfrom, c, u32s(100, 0)); e != 0 || string(res[24:]) != "reply" ||
		name(t, res, 8).Port() != pa.Port() {
		t.Fatalf("the reply's source is not the drawn port: %d %x", e, res)
	}

	// A second any:0 socket draws a different port, and the drawn
	// port is held on both stacks: neither allocator can hand it out
	// while a holds it.
	d := k.dgram()
	if e, _ := k.call(opBind, d, connectArg([4]byte{}, 0)); e != 0 {
		t.Fatalf("BIND any:0 again: %d", e)
	}
	_, pd := k.sockname(d, opSockname)
	if pd.Port() == pa.Port() {
		t.Errorf("a second any:0 drew the same port: %v", pd)
	}
	res := ports.Reservation{
		Networks:  []tcpip.NetworkProtocolNumber{ipv4.ProtocolNumber},
		Transport: udp.ProtocolNumber,
		Port:      pa.Port(),
	}
	for i, st := range []*stack.Stack{r.under, r.over} {
		if st.ReserveTuple(res) {
			t.Errorf("stack %d does not hold port %d while the socket does", i, pa.Port())
			st.ReleasePort(res)
		}
	}

	// Released at close: once a is closed, either stack may draw the
	// port again. The CLOSE is answered without waiting, so the
	// releases are waited for a moment.
	k.send(opClose, a, nil)
	deadline := time.Now().Add(5 * time.Second)
	for i, st := range []*stack.Stack{r.under, r.over} {
		for !st.ReserveTuple(res) {
			if time.Now().After(deadline) {
				t.Errorf("stack %d still holds port %d after the close", i, pa.Port())
				break
			}
			time.Sleep(10 * time.Millisecond)
		}
		st.ReleasePort(res)
	}
	for _, id := range []uint64{b, c, d} {
		k.send(opClose, id, nil)
	}
}

// A socket settled on its network by its first successful connect or
// sendto stays on it (PEB-1113's review): a later send or connect
// whose destination would route to the other network is answered by
// the endpoint as it stands, as the endpoint of an explicit bind
// always was, and nothing queued on it is lost to a move.
func TestEphemeralSettlesUDP(t *testing.T) {
	r := newRig(t)
	k := r.k
	a := k.dgram()
	if e, _ := k.call(opBind, a, connectArg([4]byte{}, 0)); e != 0 {
		t.Fatalf("BIND any:0: %d", e)
	}
	_, pa := k.sockname(a, opSockname)
	b := k.dgram()
	if e, _ := k.call(opBind, b, connectArg([4]byte{192, 168, 100, 2}, 0)); e != 0 {
		t.Fatalf("BIND overlay: %d", e)
	}
	_, pb := k.sockname(b, opSockname)
	// a sends over the overlay; b's reply is queued at a, unread.
	if e, _ := k.call(opSendto, a, sendtoArg([4]byte{192, 168, 100, 2}, pb.Port(), []byte("first"), true)); e != 0 {
		t.Fatalf("SENDTO the overlay peer: %d", e)
	}
	k.waitFor(b, has(evIn))
	if e, res := k.call(opRecvfrom, b, u32s(100, 0)); e != 0 || string(res[24:]) != "first" {
		t.Fatalf("the peer's first: %d %x", e, res)
	}
	if e, _ := k.call(opSendto, b, sendtoArg([4]byte{192, 168, 100, 2}, pa.Port(), []byte("reply"), true)); e != 0 {
		t.Fatalf("the peer's reply: %d", e)
	}
	// a is settled on the overlay now. A sendto to an underlay
	// address goes out on the endpoint as it stands — the overlay has
	// no route to 127.0.0.1 — and the queued reply is untouched: the
	// endpoint of the first send keeps the socket, and a second send
	// never made a new one.
	c := k.dgram()
	if e, _ := k.call(opBind, c, connectArg(lo, 0)); e != 0 {
		t.Fatalf("BIND loopback: %d", e)
	}
	_, pc := k.sockname(c, opSockname)
	if e, _ := k.call(opSendto, a, sendtoArg(lo, pc.Port(), []byte("elsewhere"), true)); e == 0 {
		t.Errorf("the settled socket moved to the underlay for a second send")
	}
	k.waitFor(a, has(evIn))
	if e, res := k.call(opRecvfrom, a, u32s(100, 0)); e != 0 || string(res[24:]) != "reply" ||
		name(t, res, 8).Port() != pb.Port() {
		t.Fatalf("the queued reply: %d %x", e, res)
	}
	// A connected datagram socket: connect, then a sendto with an
	// address on the other network, then a second connect to it. The
	// old code answered all three from the endpoint as it stood (ep
	// set: no network chosen again), and so must this: the peer is
	// kept, and the endpoint stays on the overlay.
	if e, _ := k.call(opConnect, a, connectArg([4]byte{192, 168, 100, 2}, pb.Port())); e != 0 {
		t.Fatalf("CONNECT the peer: %d", e)
	}
	if e, _ := k.call(opSendto, a, sendtoArg(lo, pc.Port(), []byte("x"), true)); e == 0 {
		t.Errorf("the connected socket moved for a sendto's address")
	}
	if e, _ := k.call(opConnect, a, connectArg(lo, pc.Port())); e == 0 {
		t.Errorf("the connected socket moved for a second connect")
	}
	if e, _ := k.call(opSendto, a, sendtoArg([4]byte{}, 0, []byte("peer"), false)); e != 0 {
		t.Fatalf("SENDTO the peer: %d", e)
	}
	k.waitFor(b, has(evIn))
	if e, res := k.call(opRecvfrom, b, u32s(100, 0)); e != 0 || string(res[24:]) != "peer" ||
		name(t, res, 8).Port() != pa.Port() {
		t.Fatalf("the peer's datagram: %d %x", e, res)
	}
	for _, id := range []uint64{a, b, c} {
		k.send(opClose, id, nil)
	}
}

// The same for a stream socket: a connected socket's second connect,
// to an address on the other network, is refused EISCONN and leaves
// the live connection alone (PEB-1113's review). AF_INET has no
// listen yet (syscall/ABI.md, listen: EOPNOTSUPP until n2e), so
// there is no listening socket to test.
func TestEphemeralSettlesTCP(t *testing.T) {
	r := newRig(t)
	k := r.k
	got := make(chan string, 1)
	listen(t, r.over, 1, [4]byte{192, 168, 100, 2}, 7101, func(c net.Conn) {
		c.SetReadDeadline(time.Now().Add(10 * time.Second))
		b := make([]byte, 32)
		n, _ := c.Read(b)
		got <- string(b[:n])
	})
	s := k.socket()
	if e, _ := k.call(opBind, s, connectArg([4]byte{}, 0)); e != 0 {
		t.Fatalf("BIND any:0: %d", e)
	}
	if _, ps := k.sockname(s, opSockname); ps.Port() == 0 {
		t.Fatalf("GETSOCKNAME after any:0: %v", ps)
	}
	switch e, _ := k.call(opConnect, s, connectArg([4]byte{192, 168, 100, 2}, 7101)); e {
	case 0:
	case -int32(syscall.EINPROGRESS):
		k.waitFor(s, has(evOut|evErr|evHup))
	default:
		t.Fatalf("CONNECT the overlay: %d", e)
	}
	if e, b := k.call(opGetsockopt, s, u32s(solSocket, soError, 4, 0)); e != 0 || binary.LittleEndian.Uint32(b) != 0 {
		t.Fatalf("SO_ERROR: %d %x", e, b)
	}
	if e, _ := k.call(opConnect, s, connectArg(lo, 7102)); e != -int32(syscall.EISCONN) {
		t.Errorf("the second connect: %d, want -EISCONN", e)
	}
	k.sendAll(s, []byte("still here"))
	select {
	case g := <-got:
		if g != "still here" {
			t.Errorf("the listener read %q", g)
		}
	case <-time.After(5 * time.Second):
		t.Error("the listener read nothing: the connection was dropped")
	}
	k.send(opClose, s, nil)
}

// A bind to INADDR_ANY port 0 whose overlay endpoint the policy
// refuses falls back to drawing the port with no endpoint, and the
// bind succeeds: a refusal recorded for a call that succeeded would
// mislead the policy's reader (the serve log) (PEB-1113's review).
// The old any:0 bind consulted no policy at all.
func TestBindRefusalUnrecorded(t *testing.T) {
	r := newRigPolicy(t, func(c cred, op uint32, k netKind, chosen bool) syscall.Errno {
		if op == opBind && chosen && k == netOver {
			return syscall.EACCES
		}
		return 0
	})
	k := r.k
	a := k.dgram()
	if e, _ := k.call(opBind, a, connectArg([4]byte{}, 0)); e != 0 {
		t.Fatalf("BIND any:0 with the overlay refused: %d", e)
	}
	if e, n := k.sockname(a, opSockname); e != 0 || n.Port() == 0 {
		t.Fatalf("GETSOCKNAME after the fallback: %d %v", e, n)
	}
	if e, _ := k.call(opRecvfrom, a, u32s(100, 0)); e != -int32(syscall.EAGAIN) {
		t.Errorf("RECVFROM before the first send: %d, want -EAGAIN", e)
	}
	k.log.mu.Lock()
	logged := k.log.b.String()
	k.log.mu.Unlock()
	if strings.Contains(logged, fmt.Sprintf("refused opcode %d", opBind)) {
		t.Errorf("a refusal logged for a bind that succeeded: %q", logged)
	}
	k.send(opClose, a, nil)
}

// The move's bind meeting a socket that got to the port first answers
// EADDRINUSE to the caller, and every failure of the move leaves the
// drawn port covered: the socket still reports it and the stacks
// still hold it (PEB-1113's review).
func TestMoveBindRefused(t *testing.T) {
	r := newRig(t)
	k := r.k
	a := k.dgram()
	if e, _ := k.call(opBind, a, connectArg([4]byte{}, 0)); e != 0 {
		t.Fatalf("BIND any:0: %d", e)
	}
	_, pa := k.sockname(a, opSockname)
	res := ports.Reservation{
		Networks:  []tcpip.NetworkProtocolNumber{ipv4.ProtocolNumber},
		Transport: udp.ProtocolNumber,
		Port:      pa.Port(),
	}
	// The race the pass-through covers, staged: the port is taken on
	// the underlay between the draw and the move. Netd's hold is
	// lifted for the staging (the test stands in for the taker).
	r.under.ReleasePort(res)
	x := k.dgram()
	if e, _ := k.call(opBind, x, connectArg(lo, pa.Port())); e != 0 {
		t.Fatalf("BIND the taken port: %d", e)
	}
	c := k.dgram()
	if e, _ := k.call(opBind, c, connectArg(lo, 0)); e != 0 {
		t.Fatalf("BIND loopback: %d", e)
	}
	_, pc := k.sockname(c, opSockname)
	// a's first send goes to the underlay: the move's bind meets x,
	// and EADDRINUSE is the answer.
	if e, _ := k.call(opSendto, a, sendtoArg(lo, pc.Port(), []byte("x"), true)); e != -int32(syscall.EADDRINUSE) {
		t.Fatalf("the move's bind: %d, want -EADDRINUSE", e)
	}
	// The socket still reports the port, and the overlay still holds
	// it: the failed move left nothing uncovered.
	if e, n := k.sockname(a, opSockname); e != 0 || n.Port() != pa.Port() {
		t.Errorf("GETSOCKNAME after the refused move: %d %v", e, n)
	}
	if r.over.ReserveTuple(res) {
		t.Error("the overlay does not hold the port after the refused move")
		r.over.ReleasePort(res)
	}
	for _, id := range []uint64{a, x, c} {
		k.send(opClose, id, nil)
	}
}

func TestStreamNames(t *testing.T) {
	r := newRig(t)
	k := r.k
	listen(t, r.under, loopNIC, lo, 7101, func(c net.Conn) { io.Copy(c, c) })
	id := k.socket()
	if e, n := k.sockname(id, opSockname); e != 0 || n.String() != "0.0.0.0:0" {
		t.Errorf("GETSOCKNAME fresh: %d %v", e, n)
	}
	if e, _ := k.call(opBind, id, connectArg(lo, 0)); e != 0 {
		t.Fatalf("BIND 127.0.0.1:0: %d", e)
	}
	_, n := k.sockname(id, opSockname)
	if n.Addr() != netip.AddrFrom4(lo) || n.Port() == 0 {
		t.Errorf("GETSOCKNAME bound: %v", n)
	}
	if e, _ := k.sockname(id, opPeername); e != -int32(syscall.ENOTCONN) {
		t.Errorf("GETPEERNAME bound: %d", e)
	}
	if e, _ := k.call(opConnect, id, connectArg(lo, 7101)); e != -int32(syscall.EINPROGRESS) && e != 0 {
		t.Fatalf("CONNECT: %d", e)
	}
	k.waitFor(id, has(evOut))
	if e, p := k.sockname(id, opPeername); e != 0 || p.String() != "127.0.0.1:7101" {
		t.Errorf("GETPEERNAME connected: %d %v", e, p)
	}
	if _, m := k.sockname(id, opSockname); m != n {
		t.Errorf("GETSOCKNAME connected: %v, bound %v", m, n)
	}
	k.send(opClose, id, nil)
}

// A second loopback link stands in for the wire. Each link delivers
// synchronously, so a rejected datagram needs no timeout or sleep.
func TestBindToDevice(t *testing.T) {
	r := newRig(t)
	k := r.k
	wire := [4]byte{10, 0, 2, 15}
	overlay := [4]byte{192, 168, 100, 2}
	set := func(id uint64, dev string, want syscall.Errno) {
		t.Helper()
		if e, _ := k.call(opSetsockopt, id, optArg(soBindToDev, []byte(dev))); e != -int32(want) {
			t.Fatalf("device %q: %d, want %v", dev, e, want)
		}
	}
	a := k.dgram()
	set(a, "eth0", syscall.ENODEV)
	set(a, "nosuchdev0", syscall.ENODEV)
	if e := r.under.CreateNIC(outerNIC, loopback.New()); e != nil {
		t.Fatal(e)
	}
	o := outerNet{Stack: r.under}
	if err := o.setAddr(netip.MustParsePrefix("10.0.2.15/24"), netip.Addr{}); err != nil {
		t.Fatal(err)
	}
	const port = 40008
	bind := func(id uint64, ip [4]byte, want syscall.Errno) {
		t.Helper()
		if e, _ := k.call(opBind, id, connectArg(ip, port)); e != -int32(want) {
			t.Fatalf("bind %v: %d, want %v", ip, e, want)
		}
	}
	checkNIC := func(id uint64, st *stack.Stack, nic tcpip.NICID) {
		t.Helper()
		r.srv.tmu.Lock()
		so := r.srv.socks[id]
		r.srv.tmu.Unlock()
		so.mu.Lock()
		defer so.mu.Unlock()
		if so.ep == nil || so.srv.nets.stack(so.net) != st || so.ep.SocketOptions().GetBindToDevice() != int32(nic) {
			t.Fatalf("socket %d: want %s on NIC %d", id, so.device, nic)
		}
	}
	send := func(id uint64, dst [4]byte, payload string) {
		t.Helper()
		if e, _ := k.call(opSendto, id, sendtoArg(dst, port, []byte(payload), true)); e != 0 {
			t.Fatalf("send to %v: %d", dst, e)
		}
	}
	recv := func(id uint64, want string) {
		t.Helper()
		e, b := k.call(opRecvfrom, id, u32s(100, 0))
		if want == "" && e == -int32(syscall.EAGAIN) {
			return
		}
		if e != 0 || len(b) < 24 || string(b[24:]) != want || want == "" {
			t.Fatalf("recv: %d %x, want %q", e, b, want)
		}
	}
	sender := k.dgram()
	check := func(dev string, nic tcpip.NICID) {
		t.Helper()
		checkNIC(a, r.under, nic)
		send(sender, lo, "loop")
		send(sender, wire, "wire")
		if dev != "eth0" {
			recv(a, "loop")
		}
		if dev != "lo" {
			recv(a, "wire")
		}
		recv(a, "")
	}
	set(a, "lo\x00ignored", 0)
	bind(a, wire, syscall.EADDRNOTAVAIL)
	bind(a, [4]byte{}, 0)
	check("lo", loopNIC)
	set(a, "eth0", 0)
	set(a, "nebula1", syscall.EINVAL)
	set(a, "nosuchdev0", syscall.ENODEV)
	check("eth0", outerNIC)
	set(a, "", 0)
	check("", 0)
	set(a, "lo", 0)
	check("lo", loopNIC)
	if e, _ := k.call(opSendto, a, sendtoArg(wire, port, []byte("wrong link"), true)); e == 0 {
		t.Fatal("lo sent through the wire route")
	}
	if e, _ := k.call(opConnect, a, connectArg(wire, port)); e == 0 {
		t.Fatal("lo connected through the wire route")
	}
	// A conflicting registration must leave the old filter intact.
	c := k.dgram()
	set(c, "eth0", 0)
	bind(c, [4]byte{}, 0)
	set(a, "", syscall.EADDRINUSE)
	checkNIC(a, r.under, loopNIC)
	send(sender, lo, "still loop")
	recv(a, "still loop")
	send(sender, wire, "still wire")
	recv(c, "still wire")
	k.send(opClose, c, nil)

	// The peer and local port survive re-registration.
	client := k.dgram()
	if e, _ := k.call(opConnect, client, connectArg(lo, port)); e != 0 {
		t.Fatalf("connect: %d", e)
	}
	_, before := k.sockname(client, opSockname)
	set(client, "eth0", syscall.EADDRNOTAVAIL)
	for _, dev := range []string{"lo", ""} {
		set(client, dev, 0)
		if e, after := k.sockname(client, opSockname); e != 0 || after != before {
			t.Fatalf("device %q: local %v became %v (%d)", dev, before, after, e)
		}
		if e, _ := k.call(opSendto, client, sendtoArg(lo, 0, []byte("peer"), false)); e != 0 {
			t.Fatalf("connected send: %d", e)
		}
		recv(a, "peer")
	}
	b := k.dgram()
	set(b, "nebula1", 0)
	bind(b, [4]byte{}, 0)
	checkNIC(b, r.over, 1)
	send(k.dgram(), overlay, "overlay")
	recv(b, "overlay")
	set(b, "eth0", syscall.EINVAL)
	set(b, "", 0)
	checkNIC(b, r.over, 0)
}

func dgArg(id, off, size int) []byte {
	return dgArgFlags(id, off, size, 0)
}

func dgArgFlags(id, off, size, flags int) []byte {
	return u32s(uint32(id), 0, uint32(off), uint32(size), uint32(flags), 0)
}

// The version in NOTIFY_INIT is the daemon's. A 1.1 kernel continues
// to exchange whole datagrams even when the daemon advertises 1.2.
func TestDatagramsV11(t *testing.T) {
	k := newRigWith(t, rigOpts{minor: 1}).k
	a, b := k.dgram(), k.dgram()
	if e, _ := k.call(opBind, a, connectArg(lo, 40001)); e != 0 {
		t.Fatalf("BIND: %d", e)
	}
	if e, _ := k.call(opDGRecv, a, dgArg(1, 0, 2048)); e != -int32(syscall.ENOSYS) {
		t.Fatalf("DG_RECV without negotiation: %d", e)
	}
	data := bytes.Repeat([]byte{0x61}, 2024)
	if e, r := k.call(opSendto, b, sendtoArg(lo, 40001, data, true)); e != 0 || !bytes.Equal(r, u32s(2024, 0)) {
		t.Fatalf("SENDTO: %d %x", e, r)
	}
	k.waitFor(a, has(evIn))
	if e, r := k.call(opRecvfrom, a, u32s(2048, 0)); e != 0 || len(r) != 24+len(data) || !bytes.Equal(r[24:], data) {
		t.Fatalf("RECVFROM: %d, %d bytes", e, len(r))
	}
}

func TestLargeDatagrams(t *testing.T) {
	k := newRig(t).k
	a, b := k.dgram(), k.dgram()
	if e, _ := k.call(opBind, a, connectArg(lo, 40001)); e != 0 {
		t.Fatalf("BIND: %d", e)
	}
	data := make([]byte, nsDgramMax)
	for i := range data {
		data[i] = byte(i*31 + i/251)
	}
	send := func(id, off, size int, p []byte) (int32, []byte) {
		t.Helper()
		return k.call(opDGSend, b, append(dgArg(id, off, size), sendtoArg(lo, 40001, p, true)...))
	}
	if e, _ := send(1, 0, 65508, data[:1]); e != -int32(syscall.EMSGSIZE) {
		t.Fatalf("oversize: %d", e)
	}
	// A malformed continuation also releases the prefix.
	if e, _ := send(20, 0, 2025, data[:2000]); e != 0 {
		t.Fatalf("prefix: %d", e)
	}
	for _, off := range []int{2001, 2000} {
		if e, _ := send(20, off, 2025, data[off:2025]); e != -int32(syscall.EINVAL) {
			t.Fatalf("suffix at %d after gap: %d", off, e)
		}
	}
	// Interrupt one of two interleaved sends. Its suffix cannot be
	// committed, and the other transfer still has its own prefix.
	for _, id := range []int{2, 3} {
		if e, r := send(id, 0, 2025, data[:2000]); e != 0 || len(r) != 0 {
			t.Fatalf("prefix: %d %x", e, r)
		}
	}
	k.send(opDGAbort, b, u32s(2, 0))
	if e, _ := send(2, 2000, 2025, data[2000:2025]); e != -int32(syscall.EINVAL) {
		t.Fatalf("aborted send: %d", e)
	}
	if e, _ := k.call(opRecvfrom, a, u32s(100, 0)); e != -int32(syscall.EAGAIN) {
		t.Fatalf("prefix reached peer: %d", e)
	}
	for i, size := range []int{2025, 4096, 16384, 65507, 16384} {
		id := 3 + i
		off := 0
		if i == 0 {
			off = 2000
		}
		for off < size {
			end := min(size, off+2000)
			e, r := send(id, off, size, data[off:end])
			if e != 0 || (end < size && len(r) != 0) || (end == size && !bytes.Equal(r, u32s(uint32(size), 0))) {
				t.Fatalf("send %d at %d: %d %x", size, off, e, r)
			}
			off = end
		}
		k.waitFor(a, has(evIn))
		if i == 4 {
			e, r := k.call(opRecvfrom, a, u32s(100, 0))
			if e != 0 || len(r) != 124 || binary.LittleEndian.Uint32(r) != uint32(size) || !bytes.Equal(r[24:], data[:100]) {
				t.Fatalf("truncation: %d %x", e, r)
			}
			break
		}
		if size == nsDgramMax {
			// Zero-room peek reports full 65507 length and keeps the datagram queued.
			if e, r := k.call(opRecvfrom, a, u32s(0, nsRecvPeek)); e != 0 || len(r) != 24 || binary.LittleEndian.Uint32(r) != uint32(size) {
				t.Fatalf("zero-room peek 65507: %d, %d bytes", e, len(r))
			}
			// Full DG_RECV peek delivers all 65507 bytes and leaves the datagram queued.
			var peeked []byte
			for len(peeked) < size {
				e, r := k.call(opDGRecv, a, dgArgFlags(id+50, len(peeked), 2048, nsRecvPeek))
				if e != 0 || len(r) != 24+min(2048, size-len(peeked)) || binary.LittleEndian.Uint32(r) != uint32(size) {
					t.Fatalf("dg peek %d at %d: %d, %d bytes", size, len(peeked), e, len(r))
				}
				peeked = append(peeked, r[24:]...)
			}
			if !bytes.Equal(peeked, data[:size]) {
				t.Fatalf("peek payload mismatch at size %d", size)
			}
		}
		var got []byte
		for len(got) < size {
			e, r := k.call(opDGRecv, a, dgArg(id+10, len(got), 2048))
			if e != 0 || len(r) != 24+min(2048, size-len(got)) || binary.LittleEndian.Uint32(r) != uint32(size) || name(t, r, 8).Addr() != netip.AddrFrom4(lo) {
				t.Fatalf("recv %d at %d: %d, %d bytes", size, len(got), e, len(r))
			}
			got = append(got, r[24:]...)
		}
		if !bytes.Equal(got, data[:size]) {
			t.Fatalf("payload mismatch at size %d", size)
		}
	}
	if e, _ := k.call(opRecvfrom, a, u32s(1, 0)); e != -int32(syscall.EAGAIN) {
		t.Fatalf("extra datagram: %d", e)
	}
}

func TestSocketOptions(t *testing.T) {
	r := newRig(t)
	k := r.k
	id := k.socket()
	set := func(level, opt uint32, val []byte, want syscall.Errno) {
		t.Helper()
		b := optArg(opt, val)
		binary.LittleEndian.PutUint32(b, level)
		if e, _ := k.call(opSetsockopt, id, b); e != -int32(want) {
			t.Fatalf("set %d/%d %x: %d, want %d", level, opt, val, e, -int32(want))
		}
	}
	get := func(level, opt uint32, want []byte) {
		t.Helper()
		if e, v := k.call(opGetsockopt, id, u32s(level, opt, uint32(len(want)), 0)); e != 0 || !bytes.Equal(v, want) {
			t.Fatalf("get %d/%d: %d %x, want %x", level, opt, e, v, want)
		}
	}
	for _, tc := range []struct{ opt, initial, limit uint32 }{
		{syscall.TCP_KEEPIDLE, 7200, 32767}, {syscall.TCP_KEEPINTVL, 75, 32767}, {syscall.TCP_KEEPCNT, 9, 127},
	} {
		get(ipprotoTCP, tc.opt, u32s(tc.initial))
		set(ipprotoTCP, tc.opt, u32s(tc.limit), 0)
		for _, bad := range []uint32{0, tc.limit + 1, ^uint32(0)} {
			set(ipprotoTCP, tc.opt, u32s(bad), syscall.EINVAL)
		}
		get(ipprotoTCP, tc.opt, u32s(tc.limit))
	}
	for _, opt := range []uint32{syscall.SO_RCVTIMEO, syscall.SO_SNDTIMEO} {
		set(solSocket, opt, u32s(0, 0, 1000000, 0), syscall.EDOM)
		set(solSocket, opt, u32s(1, 0), syscall.EINVAL)
	}
	for _, tc := range []struct{ opt, minimum uint32 }{{syscall.SO_SNDBUF, 4608}, {syscall.SO_RCVBUF, 2304}} {
		set(solSocket, tc.opt, u32s(0), 0)
		get(solSocket, tc.opt, u32s(tc.minimum))
		set(solSocket, tc.opt, u32s(^uint32(0)), 0)
		get(solSocket, tc.opt, u32s(425984))
	}
	for _, stream := range []bool{true, false} {
		if !stream {
			id = k.dgram()
			set(ipprotoTCP, syscall.TCP_NODELAY, u32s(1), syscall.ENOPROTOOPT)
		}
		for pass := uint32(0); pass < 2; pass++ {
			if pass == 1 {
				if e, _ := k.call(opBind, id, connectArg(lo, 32100)); e != 0 {
					t.Fatal(e)
				}
			}
			for _, tc := range []struct {
				level, opt uint32
				val, want  []byte
			}{
				{ipprotoTCP, syscall.TCP_NODELAY, u32s(2 - pass*2), u32s(1 - pass)},
				{ipprotoTCP, syscall.TCP_KEEPIDLE, u32s(300 + pass), nil},
				{ipprotoTCP, syscall.TCP_KEEPINTVL, u32s(30 + pass), nil},
				{ipprotoTCP, syscall.TCP_KEEPCNT, u32s(3 + pass), nil},
				{solSocket, syscall.SO_KEEPALIVE, u32s(1 - pass), nil},
				{solSocket, soReuseport, u32s(1 - pass), nil},
				{solSocket, syscall.SO_SNDBUF, u32s(8192 + pass), u32s(16384 + 2*pass)},
				{solSocket, syscall.SO_RCVBUF, u32s(16384 + pass), u32s(32768 + 2*pass)},
				{solSocket, syscall.SO_LINGER, u32s(1-pass, 5+pass), nil},
				{solSocket, syscall.SO_RCVTIMEO, u32s(1, 0, 30000+pass, 0), nil},
				{solSocket, syscall.SO_SNDTIMEO, u32s(2, 0, 40000+pass, 0), nil},
			} {
				if !stream && tc.level == ipprotoTCP {
					continue
				}
				if tc.want == nil {
					tc.want = tc.val
				}
				if pass == 1 && tc.opt == syscall.TCP_NODELAY {
					so := r.srv.socks[id]
					so.mu.Lock()
					s := so.ep.SocketOptions()
					ok := !s.GetDelayOption() && s.GetKeepAlive() && s.GetReusePort() && s.GetLinger().Enabled && s.GetSendBufferSize() == 16384 && s.GetReceiveBufferSize() == 32768
					so.mu.Unlock()
					if !ok {
						t.Fatal("options lost at endpoint creation")
					}
				}
				set(tc.level, tc.opt, tc.val, 0)
				get(tc.level, tc.opt, tc.want)
				set(tc.level, tc.opt, tc.val[:len(tc.val)-1], syscall.EINVAL)
			}
		}
	}
}

func TestTCPPeek(t *testing.T) {
	r := newRig(t)
	k := r.k
	listen(t, r.under, loopNIC, lo, 8079, func(c net.Conn) {
		b := make([]byte, 1)
		if _, err := c.Read(b); err == nil {
			c.Write([]byte("hello"))
		}
	})
	id := k.socket()
	if e, _ := k.call(opConnect, id, connectArg(lo, 8079)); e != -int32(syscall.EINPROGRESS) {
		t.Fatalf("connect: %d", e)
	}
	k.waitFor(id, has(evOut))
	if e, v := k.call(opGetsockopt, id, u32s(solSocket, soError, 4, 0)); e != 0 || !bytes.Equal(v, u32s(0)) {
		t.Fatalf("SO_ERROR: %d %x", e, v)
	}
	// The wire is always nonblocking. MSG_DONTWAIT suppresses kernel retries.
	if e, _ := k.call(opRecv, id, u32s(5, nsRecvPeek)); e != -int32(syscall.EAGAIN) {
		t.Fatalf("empty peek: %d", e)
	}
	if e, _ := k.call(opRecv, id, u32s(5, 1)); e != -int32(syscall.EINVAL) {
		t.Fatalf("unknown flags: %d", e)
	}
	k.sendAll(id, []byte("x"))
	k.waitFor(id, has(evIn))
	for _, tc := range []struct {
		n, flags uint32
		want     string
	}{{2, nsRecvPeek, "he"}, {5, nsRecvPeek, "hello"}, {5, 0, "hello"}, {5, nsRecvPeek, ""}, {5, 0, ""}} {
		if tc.want == "" {
			k.waitFor(id, has(evRdhup))
		}
		if e, v := k.call(opRecv, id, u32s(tc.n, tc.flags)); e != 0 || string(v) != tc.want {
			t.Fatalf("recv %+v: %d %q", tc, e, v)
		}
	}
}

func TestFionread(t *testing.T) {
	old := newRigWith(t, rigOpts{minor: 3}).k
	if e, _ := old.call(opFionread, old.socket(), nil); e != -int32(syscall.ENOSYS) {
		t.Fatalf("FIONREAD without negotiation: %d", e)
	}
	k := newRig(t).k
	s := k.socket()
	if e, b := k.call(opFionread, s, nil); e != 0 || !bytes.Equal(b, u32s(0)) {
		t.Fatalf("empty FIONREAD: %d %x", e, b)
	}
	if e, _ := k.call(opFionread, s, u32s(0)); e != -int32(syscall.EINVAL) {
		t.Fatalf("unexpected FIONREAD argument: %d", e)
	}
}

func TestTCPServer(t *testing.T) {
	k := newRig(t).k
	l := k.socket()
	child := uint64(1) << 40
	arg := make([]byte, 8)
	binary.LittleEndian.PutUint64(arg, child)
	if e, _ := k.call(opAccept, l, arg); e != -int32(syscall.EINVAL) {
		t.Fatalf("unbound accept %d", e)
	}
	if e, _ := k.call(opBind, l, connectArg(lo, 0)); e != 0 {
		t.Fatal(e)
	}
	if e, _ := k.call(opListen, l, u32s(0, 0)); e != 0 {
		t.Fatal(e)
	}
	if e, _ := k.call(opFionread, l, nil); e != -int32(syscall.EINVAL) {
		t.Fatalf("listener FIONREAD: %d", e)
	}
	if e, b := k.call(opAccept, l, arg); e != -int32(syscall.EAGAIN) || len(b) != 0 {
		t.Fatalf("empty accept %d %x", e, b)
	}
	if e, _ := k.call(opShutdown, l, u32s(syscall.SHUT_WR, 0)); e != 0 || k.word[l].mask != 0 {
		t.Fatalf("listener SHUT_WR %d %+v", e, k.word[l])
	}
	e, addr := k.sockname(l, opSockname)
	if e != 0 || addr.Port() == 0 {
		t.Fatalf("listener address %d %v", e, addr)
	}
	c := k.connect(lo, addr.Port())
	if m := k.waitFor(l, has(evIn)); m != evIn {
		t.Fatalf("listener mask %#x", m)
	}
	if e, _ := k.call(opAccept, l, u32s(uint32(c), 0)); e != -int32(syscall.EINVAL) {
		t.Fatal("duplicate id", e)
	}
	e, peer := k.sockname(c, opSockname)
	if e != 0 {
		t.Fatal(e)
	}
	e, b := k.call(opAccept, l, arg)
	if e != 0 || len(b) != 24 || binary.LittleEndian.Uint32(b) != 16 || name(t, b, 8) != peer || k.word[l].mask != 0 {
		t.Fatalf("accept %d %x, expected %v, listener %+v", e, b, peer, k.word[l])
	}
	if k.word[child].seq == 0 {
		k.word[child] = ready{1, binary.LittleEndian.Uint32(b[4:])}
	}
	if k.word[child].mask&evOut == 0 {
		t.Fatal("child not writable")
	}
	if e, p := k.sockname(child, opPeername); e != 0 || p != peer {
		t.Fatal(e, p)
	}
	k.sendAll(child, []byte("hello"))
	if e, _ := k.call(opShutdown, child, u32s(syscall.SHUT_WR, 0)); e != 0 {
		t.Fatal(e)
	}
	if got := string(k.recvAll(c)); got != "hello" {
		t.Fatalf("got %q", got)
	}
	k.sendAll(c, []byte("x"))
	k.waitFor(child, has(evIn))
	if e, b := k.call(opRecv, child, u32s(1, 0)); e != 0 || string(b) != "x" {
		t.Fatal(e, b)
	}
	for _, how := range []uint32{syscall.SHUT_RD, syscall.SHUT_RDWR} {
		if e, _ := k.call(opShutdown, l, u32s(how, 0)); e != 0 || k.word[l].mask != evOut|evHup {
			t.Fatalf("listener shutdown %d: %d %+v", how, e, k.word[l])
		}
		if e, _ := k.call(opAccept, l, u32s(123, 0)); e != -int32(syscall.EINVAL) {
			t.Fatal(e)
		}
		if e, _ := k.call(opListen, l, u32s(1, 0)); e != 0 || k.word[l].mask != 0 {
			t.Fatal(e, k.word[l])
		}
	}
	queued := k.connect(lo, addr.Port())
	k.waitFor(l, has(evIn))
	k.send(opClose, l, nil)
	k.waitFor(queued, has(evHup|evErr|evRdhup))
	for _, id := range []uint64{child, c, queued} {
		k.send(opClose, id, nil)
	}
}

func TestTCPListenRoute(t *testing.T) {
	for _, down := range []bool{false, true} {
		k := newRigWith(t, rigOpts{noOverlay: down}).k
		l := k.socket()
		e, _ := k.call(opListen, l, u32s(2, 0))
		if down {
			if e != -int32(syscall.EADDRNOTAVAIL) {
				t.Fatalf("wildcard without overlay: %d", e)
			}
		} else {
			if e != 0 {
				t.Fatal(e)
			}
			e, a := k.sockname(l, opSockname)
			if e != 0 || a.Port() == 0 {
				t.Fatal(e, a)
			}
			c := k.connect([4]byte{192, 168, 100, 2}, a.Port())
			k.waitFor(l, has(evIn))
			k.send(opClose, c, nil)
		}
		k.send(opClose, l, nil)
	}
}

func TestTCPReadShutdown(t *testing.T) {
	r := newRig(t)
	k := r.k
	listen(t, r.under, loopNIC, lo, 7003, func(c net.Conn) { io.Copy(io.Discard, c) })
	for _, how := range []uint32{syscall.SHUT_RD, syscall.SHUT_RDWR} {
		id := k.connect(lo, 7003)
		want := uint32(evIn | evOut | evRdhup)
		if how == syscall.SHUT_RDWR {
			want |= evHup
		}
		if e, _ := k.call(opShutdown, id, u32s(how, 0)); e != 0 || k.word[id].mask != want {
			t.Fatalf("shutdown %d: %d mask %#x want %#x", how, e, k.word[id].mask, want)
		}
		if e, b := k.call(opRecv, id, u32s(1, 0)); e != 0 || len(b) != 0 {
			t.Fatalf("recv %d %x", e, b)
		}
		if how == syscall.SHUT_RD {
			k.sendAll(id, []byte("x"))
		}
		k.send(opClose, id, nil)
	}
}

// The caller died after sending ACCEPT. The reply names an abandoned
// request, so the kernel will never send CLOSE for the child.
type lostAcceptDev struct{ msgDev }

func (d lostAcceptDev) writeMsg(b []byte) error {
	le := binary.LittleEndian
	if len(b) == nsOutHdr+24 && le.Uint64(b[8:]) != 0 && le.Uint32(b[nsOutHdr+4:])&evOut != 0 {
		return syscall.ENOENT
	}
	return d.msgDev.writeMsg(b)
}

func TestLostAccept(t *testing.T) {
	k := newRigWith(t, rigOpts{dev: func(d msgDev) msgDev { return lostAcceptDev{d} }}).k
	l := k.socket()
	if e, _ := k.call(opBind, l, connectArg(lo, 7091)); e != 0 {
		t.Fatal(e)
	}
	if e, _ := k.call(opListen, l, u32s(1, 0)); e != 0 {
		t.Fatal(e)
	}
	c := k.connect(lo, 7091)
	k.waitFor(l, has(evIn))
	k.send(opAccept, l, u32s(123, 0))
	if e, _ := k.call(opRecv, 123, u32s(1, 0)); e != -int32(syscall.EBADF) {
		t.Fatalf("abandoned child: %d", e)
	}
	if b := k.recvAll(c); len(b) != 0 {
		t.Fatalf("unexpected data: %x", b)
	}
	k.send(opClose, c, nil)
	k.send(opClose, l, nil)
}
