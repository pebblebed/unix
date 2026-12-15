// Copyright 2026 Pebblebed Management Company, LLC.

// Which network a socket reaches (doc/sock-survey.md, 4 (3); the
// owner's word of 2026-11-16: "Underlay by explicit address, overlay
// by default"). netd has two stacks: the underlay, the outer stack on
// the wire with the DHCP lease (and the loopback NIC), unauthenticated;
// and the overlay, Nebula's inside, whose peers are who the CA says.
// The rule, applied in this order:
//
//  1. SO_BINDTODEVICE names a NIC: "lo" or "eth0" on the underlay,
//     "nebula1" on the overlay. An absent NIC is ENODEV. An explicit
//     local address must belong to that NIC (EADDRNOTAVAIL).
//  2. A local address bound explicitly picks the network that holds
//     it: the overlay's own address the overlay, an underlay address
//     or a loopback one the underlay; any other is EADDRNOTAVAIL.
//  3. A listener (or a bind) on INADDR_ANY, or on no address, is the
//     overlay's only. With no overlay, UDP binds to a nonzero port
//     on INADDR_ANY are confined to the outer stack's loopback NIC.
//     Nothing is served on the wire unless named by 1 or 2.
//  4. An outbound connect goes by its destination: inside the
//     overlay's network to the overlay, anything else (the internet,
//     the local segment, loopback) to the underlay.
//
// chooseNetwork is the whole decision; the server applies it at the
// first bind, listen, connect or sendto of a socket, which is
// when the socket's endpoint is made on the chosen stack (n2c). A
// bind to INADDR_ANY with port 0 is a client's ephemeral bind, not a
// listener's: it draws a port at the bind (PEB-1113; doc/netsock.md,
// 9), the endpoint at once on the overlay when it is up (rule 3:
// nothing is served on the unauthenticated underlay for a bind that
// names no address), and the port is kept out of the other stack's
// draws; the endpoint follows the network of its first connect or
// sendto (rule 4), keeping the port, and stays on that network
// afterwards. Without an overlay or a named device only the port
// is reserved until a connect, sendto or device binding. LISTEN uses
// rule 3 even for a deferred bind. An accepted endpoint stays on its
// listener's stack regardless of the peer address.
package main

import (
	"net/netip"
	"syscall"

	"gvisor.dev/gvisor/pkg/tcpip"
)

type netKind int

const (
	netUnder netKind = iota
	netOver
	netLoop // outer stack, restricted to its loopback NIC
)

// The names SO_BINDTODEVICE takes (doc/sock-survey.md, (c)).
const (
	loopDev     = "lo"
	underlayDev = "eth0"
	overlayDev  = "nebula1"
)

func (k netKind) String() string {
	if k == netLoop {
		return "lo"
	}
	if k == netOver {
		return overlayDev
	}
	return underlayDev
}

// routeView is what the decision reads of the two networks now.
type routeView struct {
	overlayNIC tcpip.NICID
	wire       bool         // eth0 exists, even before it has a lease
	overlay    netip.Prefix // the node's overlay address and its network; invalid while Nebula is down
	underlay   []netip.Addr // the underlay's own addresses (the lease's), loopback aside
}

// routeReq is one socket's question.
type routeReq struct {
	listen   bool       // a listener or a bind; false: a connect
	fixedUDP bool       // UDP bind with a nonzero port
	device   string     // SO_BINDTODEVICE's name, "" for none
	local    netip.Addr // the bound local address: invalid for none, 0.0.0.0 for any
	remote   netip.Addr // a connect's destination
}

func (v routeView) holds(k netKind, a netip.Addr) bool {
	if k == netOver {
		return v.overlay.IsValid() && a == v.overlay.Addr()
	}
	if a.IsLoopback() {
		return true
	}
	for _, u := range v.underlay {
		if u == a {
			return true
		}
	}
	return false
}

// chooseNetwork answers which network the socket of r reaches, or
// the errno that refuses it.
func chooseNetwork(v routeView, r routeReq) (netKind, syscall.Errno) {
	explicit := r.local.IsValid() && !r.local.IsUnspecified()
	if r.device != "" {
		var k netKind
		switch r.device {
		case loopDev, underlayDev:
			if r.device == underlayDev && !v.wire {
				return 0, syscall.ENODEV
			}
			if explicit && r.local.IsLoopback() != (r.device == loopDev) {
				return 0, syscall.EADDRNOTAVAIL
			}
			k = netUnder
		case overlayDev:
			if !v.overlay.IsValid() {
				return 0, syscall.ENODEV
			}
			k = netOver
		default:
			return 0, syscall.ENODEV
		}
		if explicit && !v.holds(k, r.local) {
			return 0, syscall.EADDRNOTAVAIL
		}
		return k, 0
	}
	if explicit {
		switch {
		case v.holds(netOver, r.local):
			return netOver, 0
		case v.holds(netUnder, r.local):
			return netUnder, 0
		}
		return 0, syscall.EADDRNOTAVAIL
	}
	if r.listen {
		if !v.overlay.IsValid() {
			if r.fixedUDP && r.local.IsUnspecified() {
				return netLoop, 0
			}
			return 0, syscall.EADDRNOTAVAIL
		}
		return netOver, 0
	}
	if v.overlay.IsValid() && v.overlay.Masked().Contains(r.remote) {
		return netOver, 0
	}
	return netUnder, 0
}
