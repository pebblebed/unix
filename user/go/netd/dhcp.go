// Copyright 2026 Pebblebed Management Company, LLC.

// A DHCP client (RFC 2131) for the outer stack, small and plain: the
// one exchange a host on a home or QEMU network needs. DISCOVER and
// OFFER, REQUEST and ACK, broadcast from 0.0.0.0:68 to
// 255.255.255.255:67; then the lease kept: at T1 a REQUEST unicast to
// the server (RENEWING), at T2 broadcast (REBINDING), at the lease's
// end the address taken away and the exchange begun again. A NAK at
// any point begins it again too. No INIT-REBOOT (the address is not
// remembered across boots), no DECLINE (no ARP probe of the offered
// address), no RELEASE, no relay agents: none is needed where the
// server is on the segment.
//
// The client talks through a packetConn (on the stack, a gonet UDP
// endpoint with broadcast on, dhcpConn in outer.go) and gives each
// lease to apply, nil when the address is gone; dhcp_test.go drives
// it against a server of its own.
package main

import (
	"crypto/rand"
	"encoding/binary"
	"errors"
	"fmt"
	"net"
	"net/netip"
	"os"
	"time"
)

const (
	dhcpServerPort = 67
	dhcpClientPort = 68

	bootRequest = 1
	bootReply   = 2

	dhcpDiscover = 1
	dhcpOffer    = 2
	dhcpRequest  = 3
	dhcpAck      = 5
	dhcpNak      = 6

	optPad         = 0
	optSubnetMask  = 1
	optRouter      = 3
	optDNS         = 6
	optRequestedIP = 50
	optLeaseTime   = 51
	optMsgType     = 53
	optServerID    = 54
	optParamList   = 55
	optT1          = 58
	optT2          = 59
	optEnd         = 255

	dhcpFixed   = 236 // op through file, before the magic cookie
	dhcpMinSize = 300 // BOOTP's minimum, which some servers insist on
	flagBcast   = 0x8000
)

var dhcpMagic = [4]byte{99, 130, 83, 99}

// A lease as applied to the stack.
type lease struct {
	addr   netip.Prefix // the address and the subnet's mask
	router netip.Addr   // invalid when the server gave none
	dns    []netip.Addr
	server netip.Addr // the server identifier, where RENEWING sends
	got    time.Time  // when the ACK came: the times count from here
	length time.Duration
	t1, t2 time.Duration
	given  time.Duration // the server's length, when maxLease cut it
}

func (l *lease) String() string {
	s := fmt.Sprintf("%s from %s, router %v, dns %v, %v (t1 %v, t2 %v)",
		l.addr, l.server, l.router, l.dns, l.length, l.t1, l.t2)
	if l.given != 0 {
		s += fmt.Sprintf(", the server's %v cut by -dhcp-lease", l.given)
	}
	return s
}

func (l *lease) same(m *lease) bool {
	return l != nil && m != nil && l.addr == m.addr && l.router == m.router &&
		fmt.Sprint(l.dns) == fmt.Sprint(m.dns)
}

// A decoded message: the fixed fields the client reads and the options.
type dhcpMsg struct {
	op     byte
	xid    uint32
	yiaddr netip.Addr
	chaddr [6]byte
	opts   map[byte][]byte
}

func (m *dhcpMsg) msgType() byte {
	if v := m.opts[optMsgType]; len(v) == 1 {
		return v[0]
	}
	return 0
}

func (m *dhcpMsg) addr(code byte) netip.Addr {
	if a := m.addrs(code); len(a) > 0 {
		return a[0]
	}
	return netip.Addr{}
}

func (m *dhcpMsg) addrs(code byte) []netip.Addr {
	v := m.opts[code]
	var out []netip.Addr
	for len(v) >= 4 {
		out = append(out, netip.AddrFrom4([4]byte(v[:4])))
		v = v[4:]
	}
	return out
}

func (m *dhcpMsg) seconds(code byte) (time.Duration, bool) {
	v := m.opts[code]
	if len(v) != 4 {
		return 0, false
	}
	return time.Duration(binary.BigEndian.Uint32(v)) * time.Second, true
}

// encodeDHCP builds a client's message: ciaddr is the address the
// client holds (RENEWING, REBINDING), or invalid; opts in order.
func encodeDHCP(typ byte, xid uint32, mac [6]byte, ciaddr netip.Addr, bcast bool, opts ...[]byte) []byte {
	b := make([]byte, dhcpFixed, dhcpMinSize)
	b[0], b[1], b[2] = bootRequest, 1, 6 // Ethernet, six-byte addresses
	binary.BigEndian.PutUint32(b[4:], xid)
	if bcast {
		binary.BigEndian.PutUint16(b[10:], flagBcast)
	}
	if ciaddr.Is4() {
		a := ciaddr.As4()
		copy(b[12:], a[:])
	}
	copy(b[28:], mac[:])
	b = append(b, dhcpMagic[:]...)
	b = append(b, optMsgType, 1, typ)
	for _, o := range opts {
		b = append(b, o...)
	}
	b = append(b, optParamList, 6, optSubnetMask, optRouter, optDNS, optLeaseTime, optT1, optT2)
	b = append(b, optEnd)
	for len(b) < dhcpMinSize {
		b = append(b, optPad)
	}
	return b
}

func addrOpt(code byte, a netip.Addr) []byte {
	v := a.As4()
	return []byte{code, 4, v[0], v[1], v[2], v[3]}
}

func decodeDHCP(b []byte) (*dhcpMsg, error) {
	if len(b) < dhcpFixed+4 || [4]byte(b[dhcpFixed:dhcpFixed+4]) != dhcpMagic {
		return nil, errors.New("not a DHCP message")
	}
	m := &dhcpMsg{
		op:     b[0],
		xid:    binary.BigEndian.Uint32(b[4:]),
		yiaddr: netip.AddrFrom4([4]byte(b[16:20])),
		chaddr: [6]byte(b[28:34]),
		opts:   map[byte][]byte{},
	}
	o := b[dhcpFixed+4:]
	for len(o) > 0 {
		code := o[0]
		if code == optEnd {
			break
		}
		if code == optPad {
			o = o[1:]
			continue
		}
		if len(o) < 2 || len(o) < 2+int(o[1]) {
			return nil, errors.New("option past the message's end")
		}
		m.opts[code] = append(m.opts[code], o[2:2+o[1]]...)
		o = o[2+o[1]:]
	}
	return m, nil
}

// packetConn is what the client needs of a UDP port: gonet.UDPConn on
// the stack, a fake in the test.
type packetConn interface {
	WriteTo(b []byte, addr net.Addr) (int, error)
	ReadFrom(b []byte) (int, net.Addr, error)
	SetReadDeadline(t time.Time) error
}

type dhcpClient struct {
	conn  packetConn
	mac   [6]byte
	apply func(*lease) // the lease bound, or nil: none (back to 0.0.0.0)
	// maxLease, if not zero, shortens a longer lease to it, T1 and T2
	// at their defaults within it (a test's renewal; doc/netd.md).
	maxLease time.Duration
	// retry is the first wait for an answer; it doubles to 64 s while
	// acquiring, and is the floor of RENEWING's and REBINDING's waits.
	retry time.Duration
	logf  func(string, ...any)
}

var broadcast = netip.AddrFrom4([4]byte{255, 255, 255, 255})

func xid() uint32 {
	var b [4]byte
	if _, err := rand.Read(b[:]); err != nil {
		panic(err) // getrandom; the runtime cannot be without it
	}
	return binary.BigEndian.Uint32(b[:])
}

var errNoAnswer = errors.New("no answer")

// exchange sends msg to `to` and waits for a reply of xid that
// accept takes, sending again when a wait ends. Waits start at
// c.retry; acquiring (halve false) they double to 64 s; keeping a
// lease (halve true) each is half the time left before deadline, at
// least c.retry. A zero deadline is no deadline.
func (c *dhcpClient) exchange(msg []byte, to netip.Addr, x uint32, deadline time.Time, halve bool, accept func(*dhcpMsg) bool) (*dhcpMsg, error) {
	dst := net.UDPAddrFromAddrPort(netip.AddrPortFrom(to, dhcpServerPort))
	wait := c.retry
	buf := make([]byte, 1500)
	for {
		left := time.Until(deadline)
		if !deadline.IsZero() && left <= 0 {
			return nil, errNoAnswer
		}
		w := wait
		if halve {
			w = max(left/2, c.retry)
		} else {
			wait = min(2*wait, 64*time.Second)
		}
		if !deadline.IsZero() {
			w = min(w, left)
		}
		if _, err := c.conn.WriteTo(msg, dst); err != nil {
			c.logf("dhcp: send to %s: %v", to, err)
		}
		end := time.Now().Add(w)
		c.conn.SetReadDeadline(end)
		for {
			n, _, err := c.conn.ReadFrom(buf)
			if err != nil {
				if errors.Is(err, os.ErrDeadlineExceeded) || time.Now().After(end) {
					break
				}
				var ne net.Error
				if errors.As(err, &ne) && ne.Timeout() {
					break
				}
				return nil, err
			}
			m, err := decodeDHCP(buf[:n])
			if err != nil || m.op != bootReply || m.xid != x || m.chaddr != c.mac {
				continue
			}
			if accept(m) {
				return m, nil
			}
		}
	}
}

func isType(ts ...byte) func(*dhcpMsg) bool {
	return func(m *dhcpMsg) bool {
		for _, t := range ts {
			if m.msgType() == t {
				return true
			}
		}
		return false
	}
}

// leaseOf reads an ACK; a lease without a mask is a /24 (RFC 2131
// leaves it to the client: the server says the mask when it matters).
func (c *dhcpClient) leaseOf(m *dhcpMsg, got time.Time) (*lease, error) {
	if !m.yiaddr.Is4() || m.yiaddr.IsUnspecified() {
		return nil, errors.New("ACK without an address")
	}
	bits := 24
	if v := m.opts[optSubnetMask]; len(v) == 4 {
		ones, total := net.IPMask(v).Size()
		if total != 32 {
			return nil, fmt.Errorf("mask %v not contiguous", net.IP(v))
		}
		bits = ones
	}
	l := &lease{
		addr:   netip.PrefixFrom(m.yiaddr, bits),
		router: m.addr(optRouter),
		dns:    m.addrs(optDNS),
		server: m.addr(optServerID),
		got:    got,
	}
	var ok bool
	if l.length, ok = m.seconds(optLeaseTime); !ok || l.length <= 0 {
		return nil, errors.New("ACK without a lease time")
	}
	l.t1, _ = m.seconds(optT1)
	l.t2, _ = m.seconds(optT2)
	if c.maxLease > 0 && l.length > c.maxLease {
		l.given = l.length
		l.length, l.t1, l.t2 = c.maxLease, 0, 0
	}
	if l.t1 <= 0 || l.t1 >= l.length {
		l.t1 = l.length / 2
	}
	if l.t2 <= l.t1 || l.t2 >= l.length {
		l.t2 = l.length * 7 / 8
	}
	if !l.server.IsValid() {
		return nil, errors.New("ACK without a server identifier")
	}
	return l, nil
}

// acquire runs INIT, SELECTING and REQUESTING until a lease is bound.
func (c *dhcpClient) acquire() *lease {
	for {
		x := xid()
		offer, err := c.exchange(encodeDHCP(dhcpDiscover, x, c.mac, netip.Addr{}, true),
			broadcast, x, time.Time{}, false, isType(dhcpOffer))
		if err != nil {
			c.logf("dhcp: discover: %v", err)
			time.Sleep(c.retry)
			continue
		}
		server := offer.addr(optServerID)
		if !server.IsValid() {
			c.logf("dhcp: offer of %s without a server identifier", offer.yiaddr)
			continue
		}
		c.logf("dhcp: offer of %s from %s", offer.yiaddr, server)
		req := encodeDHCP(dhcpRequest, x, c.mac, netip.Addr{}, true,
			addrOpt(optRequestedIP, offer.yiaddr), addrOpt(optServerID, server))
		ack, err := c.exchange(req, broadcast, x, time.Now().Add(15*c.retry), false, isType(dhcpAck, dhcpNak))
		if err != nil {
			c.logf("dhcp: request of %s: %v; again", offer.yiaddr, err)
			continue
		}
		if ack.msgType() == dhcpNak {
			c.logf("dhcp: request of %s: NAK; again", offer.yiaddr)
			continue
		}
		l, err := c.leaseOf(ack, time.Now())
		if err != nil {
			c.logf("dhcp: %v; again", err)
			continue
		}
		return l
	}
}

// keep holds l through RENEWING and REBINDING; it returns the lease
// that follows, or nil when the address is gone (a NAK, or the end).
func (c *dhcpClient) keep(l *lease) *lease {
	time.Sleep(time.Until(l.got.Add(l.t1)))
	for _, step := range []struct {
		name     string
		to       netip.Addr
		deadline time.Time
	}{
		{"renewing", l.server, l.got.Add(l.t2)},
		{"rebinding", broadcast, l.got.Add(l.length)},
	} {
		c.logf("dhcp: %s %s with %s", step.name, l.addr.Addr(), step.to)
		x := xid()
		req := encodeDHCP(dhcpRequest, x, c.mac, l.addr.Addr(), false)
		m, err := c.exchange(req, step.to, x, step.deadline, true, isType(dhcpAck, dhcpNak))
		if err != nil {
			continue
		}
		if m.msgType() == dhcpNak {
			c.logf("dhcp: %s %s: NAK; the address is dropped", step.name, l.addr.Addr())
			return nil
		}
		n, err := c.leaseOf(m, time.Now())
		if err != nil {
			c.logf("dhcp: %s: %v", step.name, err)
			continue
		}
		return n
	}
	c.logf("dhcp: lease of %s expired; the address is dropped", l.addr.Addr())
	return nil
}

// run acquires a lease and keeps it, for ever; each lease, and each
// loss (nil), goes to apply, the first lease also to first.
func (c *dhcpClient) run(first chan<- *lease) {
	var cur *lease
	for {
		l := c.acquire()
		c.logf("dhcp: lease %s", l)
		for l != nil {
			if !l.same(cur) {
				c.apply(l)
			}
			if cur == nil && first != nil {
				first <- l
				first = nil
			}
			if cur != nil {
				c.logf("dhcp: renewed %s", l)
			}
			cur = l
			l = c.keep(l)
		}
		cur = nil
		c.apply(nil)
	}
}
