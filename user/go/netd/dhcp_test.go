// Copyright 2026 Pebblebed Management Company, LLC.

// The DHCP client (dhcp.go) against a server of the test's own, at
// lease times of seconds: QEMU's server gives a day and no way to
// shorten it, so RENEWING is the judge's (test/netd/run.sh, with
// -dhcp-lease) and REBINDING, the lease's end and a NAK are here.
// Run by the judge: go test in user/go/netd.
package main

import (
	"encoding/binary"
	"net"
	"net/netip"
	"os"
	"sync"
	"testing"
	"time"
)

var (
	srvAddr = netip.MustParseAddr("10.0.2.2")
	cliAddr = netip.MustParseAddr("10.0.2.15")
	cliMAC  = [6]byte{0x52, 0x54, 0, 0x12, 0x34, 0x56}
)

// fakeServer answers on the client's packetConn. Each policy says
// whether a message of that kind gets an answer, and which.
type fakeServer struct {
	mu        sync.Mutex
	leaseSecs uint32
	acquire   bool // DISCOVER and REQUESTING answered
	renew     byte // RENEWING (unicast): 0 no answer, else ACK or NAK
	rebind    byte // REBINDING (broadcast): likewise
	seen      []string
	inbox     chan []byte
	deadline  time.Time
}

func newFake(leaseSecs uint32) *fakeServer {
	return &fakeServer{leaseSecs: leaseSecs, acquire: true, renew: dhcpAck, rebind: dhcpAck, inbox: make(chan []byte, 16)}
}

func (f *fakeServer) set(fn func(*fakeServer)) {
	f.mu.Lock()
	defer f.mu.Unlock()
	fn(f)
}

func (f *fakeServer) reply(m *dhcpMsg, typ byte) []byte {
	b := make([]byte, dhcpFixed)
	b[0], b[1], b[2] = bootReply, 1, 6
	binary.BigEndian.PutUint32(b[4:], m.xid)
	a := cliAddr.As4()
	copy(b[16:], a[:])
	copy(b[28:], m.chaddr[:])
	b = append(b, dhcpMagic[:]...)
	b = append(b, optMsgType, 1, typ)
	b = append(b, addrOpt(optServerID, srvAddr)...)
	b = append(b, optSubnetMask, 4, 255, 255, 255, 0)
	b = append(b, addrOpt(optRouter, srvAddr)...)
	b = append(b, addrOpt(optDNS, netip.MustParseAddr("10.0.2.3"))...)
	b = append(b, optLeaseTime, 4, 0, 0, 0, 0)
	binary.BigEndian.PutUint32(b[len(b)-4:], f.leaseSecs)
	return append(b, optEnd)
}

func (f *fakeServer) WriteTo(b []byte, to net.Addr) (int, error) {
	m, err := decodeDHCP(b)
	if err != nil || m.op != bootRequest {
		return len(b), nil
	}
	dst := to.(*net.UDPAddr).AddrPort().Addr()
	ciaddr := netip.AddrFrom4([4]byte(b[12:16]))
	f.mu.Lock()
	defer f.mu.Unlock()
	var kind string
	var answer byte
	switch {
	case m.msgType() == dhcpDiscover:
		kind, answer = "discover", dhcpOffer
	case m.msgType() == dhcpRequest && ciaddr.IsUnspecified():
		kind, answer = "request", dhcpAck
	case m.msgType() == dhcpRequest && dst == broadcast:
		kind, answer = "rebind", f.rebind
	case m.msgType() == dhcpRequest:
		kind, answer = "renew", f.renew
	}
	f.seen = append(f.seen, kind)
	if (kind == "discover" || kind == "request") && !f.acquire {
		answer = 0
	}
	if answer != 0 {
		f.inbox <- f.reply(m, answer)
	}
	return len(b), nil
}

func (f *fakeServer) SetReadDeadline(t time.Time) error {
	f.mu.Lock()
	defer f.mu.Unlock()
	f.deadline = t
	return nil
}

func (f *fakeServer) ReadFrom(b []byte) (int, net.Addr, error) {
	f.mu.Lock()
	d := f.deadline
	f.mu.Unlock()
	select {
	case m := <-f.inbox:
		return copy(b, m), net.UDPAddrFromAddrPort(netip.AddrPortFrom(srvAddr, dhcpServerPort)), nil
	case <-time.After(time.Until(d)):
		return 0, nil, os.ErrDeadlineExceeded
	}
}

func (f *fakeServer) count(kind string) int {
	f.mu.Lock()
	defer f.mu.Unlock()
	n := 0
	for _, k := range f.seen {
		if k == kind {
			n++
		}
	}
	return n
}

// start runs a client on f; applied gets each apply's lease.
func start(t *testing.T, f *fakeServer, maxLease time.Duration) (*lease, chan *lease) {
	applied := make(chan *lease, 64)
	// The client runs on after the test; its lines stop at the end.
	var mu sync.Mutex
	done := false
	t.Cleanup(func() { mu.Lock(); done = true; mu.Unlock() })
	c := &dhcpClient{
		conn: f, mac: cliMAC, maxLease: maxLease, retry: 50 * time.Millisecond,
		logf: func(format string, a ...any) {
			mu.Lock()
			defer mu.Unlock()
			if !done {
				t.Logf(format, a...)
			}
		},
		apply: func(l *lease) { applied <- l },
	}
	first := make(chan *lease, 1)
	go c.run(first)
	select {
	case l := <-first:
		<-applied
		return l, applied
	case <-time.After(5 * time.Second):
		t.Fatal("no lease")
	}
	return nil, nil
}

func waitFor(t *testing.T, what string, cond func() bool) {
	t.Helper()
	for end := time.Now().Add(10 * time.Second); time.Now().Before(end); time.Sleep(20 * time.Millisecond) {
		if cond() {
			return
		}
	}
	t.Fatalf("waited for %s", what)
}

func TestLease(t *testing.T) {
	l, _ := start(t, newFake(86400), 0)
	if l.addr != netip.MustParsePrefix("10.0.2.15/24") || l.router != srvAddr || l.server != srvAddr ||
		len(l.dns) != 1 || l.dns[0] != netip.MustParseAddr("10.0.2.3") {
		t.Fatalf("lease %s", l)
	}
	if l.length != 24*time.Hour || l.t1 != 12*time.Hour || l.t2 != 21*time.Hour {
		t.Fatalf("times %s", l)
	}
}

func TestMaxLease(t *testing.T) {
	l, _ := start(t, newFake(86400), 20*time.Second)
	if l.length != 20*time.Second || l.t1 != 10*time.Second || l.t2 != 17500*time.Millisecond {
		t.Fatalf("times %s", l)
	}
}

// RENEWING: unicast at T1, answered; the address stays (no apply).
func TestRenew(t *testing.T) {
	f := newFake(2)
	_, applied := start(t, f, 0)
	waitFor(t, "two renewals", func() bool { return f.count("renew") >= 2 })
	if f.count("rebind") != 0 || f.count("discover") != 1 || len(applied) != 0 {
		t.Fatalf("seen %v, %d applies", f.seen, len(applied))
	}
}

// REBINDING: RENEWING unanswered until T2, then a broadcast answered.
func TestRebind(t *testing.T) {
	f := newFake(2)
	f.renew = 0
	_, applied := start(t, f, 0)
	waitFor(t, "a rebinding answered", func() bool { return f.count("rebind") >= 1 && f.count("renew") >= 2 })
	if f.count("discover") != 1 || len(applied) != 0 {
		t.Fatalf("seen %v, %d applies", f.seen, len(applied))
	}
}

// The lease's end: nothing answered after the first; the address is
// dropped at the lease's length and discovery begins again.
func TestExpiry(t *testing.T) {
	f := newFake(2)
	f.renew, f.rebind = 0, 0
	l, applied := start(t, f, 0)
	f.set(func(f *fakeServer) { f.acquire = false })
	select {
	case got := <-applied:
		if got != nil {
			t.Fatalf("applied %s, want the address dropped", got)
		}
		if since := time.Since(l.got); since < 2*time.Second || since > 3*time.Second {
			t.Fatalf("dropped after %v, want the lease's 2 s", since)
		}
	case <-time.After(5 * time.Second):
		t.Fatal("the address was not dropped")
	}
	f.set(func(f *fakeServer) { f.acquire = true })
	select {
	case got := <-applied:
		if got == nil || got.addr.Addr() != cliAddr {
			t.Fatalf("applied %v after the end, want a new lease", got)
		}
	case <-time.After(5 * time.Second):
		t.Fatal("no new lease after the end")
	}
}

// A NAK to RENEWING drops the address at once and starts again.
func TestNak(t *testing.T) {
	f := newFake(2)
	f.renew = dhcpNak
	_, applied := start(t, f, 0)
	if got := <-applied; got != nil {
		t.Fatalf("applied %s, want the address dropped", got)
	}
	if got := <-applied; got == nil {
		t.Fatal("no new lease after the NAK")
	}
	if f.count("discover") < 2 {
		t.Fatalf("seen %v", f.seen)
	}
}

func TestEncodeDecode(t *testing.T) {
	b := encodeDHCP(dhcpRequest, 0x01020304, cliMAC, netip.Addr{}, true,
		addrOpt(optRequestedIP, cliAddr), addrOpt(optServerID, srvAddr))
	if len(b) != dhcpMinSize || b[10]&0x80 == 0 {
		t.Fatalf("length %d, flags %x", len(b), b[10:12])
	}
	m, err := decodeDHCP(b)
	if err != nil || m.xid != 0x01020304 || m.chaddr != cliMAC || m.msgType() != dhcpRequest ||
		m.addr(optRequestedIP) != cliAddr || m.addr(optServerID) != srvAddr {
		t.Fatalf("%+v %v", m, err)
	}
	if _, err := decodeDHCP(b[:100]); err == nil {
		t.Fatal("short message decoded")
	}
	b[dhcpFixed+4+1] = 200 // the first option's length past the end
	if _, err := decodeDHCP(b); err == nil {
		t.Fatal("bad option length decoded")
	}
}
