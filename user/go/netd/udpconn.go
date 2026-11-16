// Copyright 2026 Pebblebed Management Company, LLC.

// Nebula's outside on the outer stack: a udp.Conn over gonet's UDP,
// made by the listener factory the patch adds (nebula.patch,
// nebula.MainWithListener), and the underlay's addresses from the
// stack (udp.LocalAddrsLister) where Nebula would ask netlink. Shaped
// after Nebula's udp/udp_generic.go: one packet a read, one a write.
package main

import (
	"errors"
	"fmt"
	"log/slog"
	"net"
	"net/netip"
	"sync/atomic"

	"github.com/slackhq/nebula/config"
	nudp "github.com/slackhq/nebula/udp"
	"gvisor.dev/gvisor/pkg/tcpip"
	"gvisor.dev/gvisor/pkg/tcpip/adapters/gonet"
	"gvisor.dev/gvisor/pkg/tcpip/network/ipv4"
	"gvisor.dev/gvisor/pkg/tcpip/stack"
)

type outerConn struct {
	s      *stack.Stack
	pc     *gonet.UDPConn
	l      *slog.Logger
	closed atomic.Bool
}

var (
	_ nudp.Conn             = (*outerConn)(nil)
	_ nudp.LocalAddrsLister = (*outerConn)(nil)
)

// listenerFactory makes Nebula's listeners on s. IPv4 only: an
// unspecified listen address of either family is the stack's any.
func listenerFactory(s *stack.Stack) nudp.ListenerFactory {
	return func(l *slog.Logger, set nudp.Settings) (nudp.Conn, error) {
		la := tcpip.FullAddress{NIC: outerNIC, Port: set.Listen.Port()}
		if a := set.Listen.Addr().Unmap(); a.Is4() && !a.IsUnspecified() {
			la.Addr = tcpip.AddrFrom4(a.As4())
		} else if a.Is6() && !a.IsUnspecified() {
			return nil, fmt.Errorf("listen %s: the outer stack is IPv4 only", set.Listen)
		}
		pc, err := gonet.DialUDP(s, &la, nil, ipv4.ProtocolNumber)
		if err != nil {
			return nil, fmt.Errorf("listen %s: %w", set.Listen, err)
		}
		return &outerConn{s: s, pc: pc, l: l}, nil
	}
}

func (u *outerConn) Rebind() error  { return nil }
func (u *outerConn) IPv4Only() bool { return true }

func (u *outerConn) LocalAddr() (netip.AddrPort, error) {
	a, ok := u.pc.LocalAddr().(*net.UDPAddr)
	if !ok {
		return netip.AddrPort{}, errors.New("no local address")
	}
	return a.AddrPort(), nil
}

// LocalAddrs: the outer NIC's unicast addresses, the underlay's whole
// view. gVisor lists the IPv4 broadcast address among a NIC's own,
// which no interface listing would advertise.
func (u *outerConn) LocalAddrs() ([]netip.Addr, error) {
	var out []netip.Addr
	for _, pa := range u.s.AllAddresses()[outerNIC] {
		if a, ok := netip.AddrFromSlice(pa.AddressWithPrefix.Address.AsSlice()); ok && a.IsGlobalUnicast() {
			out = append(out, a)
		}
	}
	return out, nil
}

func (u *outerConn) ListenOut(r nudp.EncReader, flush func()) error {
	buf := make([]byte, nudp.MTU)
	for {
		n, from, err := u.pc.ReadFrom(buf)
		if err != nil {
			if u.closed.Load() {
				return net.ErrClosed
			}
			u.l.Warn("outer udp receive error", "error", err)
			continue
		}
		ua, ok := from.(*net.UDPAddr)
		if !ok {
			continue
		}
		ap := ua.AddrPort()
		r(netip.AddrPortFrom(ap.Addr().Unmap(), ap.Port()), buf[:n])
		flush()
	}
}

func (u *outerConn) WriteTo(b []byte, addr netip.AddrPort) error {
	a := addr.Addr().Unmap()
	if !a.Is4() {
		return fmt.Errorf("write to %s: the outer stack is IPv4 only", addr)
	}
	_, err := u.pc.WriteTo(b, net.UDPAddrFromAddrPort(netip.AddrPortFrom(a, addr.Port())))
	return err
}

// WriteBatch: an undeliverable destination costs its own packet only.
func (u *outerConn) WriteBatch(bufs [][]byte, addrs []netip.AddrPort) (int, error) {
	n := 0
	for i, b := range bufs {
		if err := u.WriteTo(b, addrs[i]); err == nil {
			n++
		} else {
			u.l.Debug("outer udp write failed", "udpAddr", addrs[i], "error", err)
		}
	}
	return n, nil
}

func (u *outerConn) ReloadConfig(*config.C, *config.Reload) {}
func (u *outerConn) SupportsMultipleReaders() bool          { return false }

func (u *outerConn) Close() error {
	u.closed.Store(true)
	return u.pc.Close()
}
