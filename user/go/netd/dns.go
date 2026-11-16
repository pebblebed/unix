// Copyright 2026 Pebblebed Management Company, LLC.

// DNS on the outer stack: Go's own resolver (net.Resolver, PreferGo)
// with a Dial that sends its queries through the outer stack's UDP
// to the servers given (-dns) or else the lease's. It is installed as
// net.DefaultResolver, so the names in Nebula's configuration (a
// lighthouse or static host in static_host_map, which Nebula looks up
// through net.DefaultResolver and again every static_map.cadence) are
// resolved here and never by a socket of the kernel's. UDP only: a
// truncated answer, which Go would ask again over TCP, fails.
package main

import (
	"context"
	"errors"
	"fmt"
	"net"
	"net/netip"
	"strings"
	"sync"
	"sync/atomic"

	"gvisor.dev/gvisor/pkg/tcpip"
	"gvisor.dev/gvisor/pkg/tcpip/adapters/gonet"
	"gvisor.dev/gvisor/pkg/tcpip/network/ipv4"
)

type outerResolver struct {
	o    *outerNet
	mu   sync.Mutex
	fix  []netip.AddrPort // -dns: used whatever the lease says
	dhcp []netip.AddrPort // the lease's
	next atomic.Uint32
}

// parseServers reads -dns: addresses, a port after each optional
// (53), separated by commas.
func parseServers(s string) ([]netip.AddrPort, error) {
	var out []netip.AddrPort
	for _, f := range strings.Split(s, ",") {
		f = strings.TrimSpace(f)
		if f == "" {
			continue
		}
		ap, err := netip.ParseAddrPort(f)
		if err != nil {
			a, err2 := netip.ParseAddr(f)
			if err2 != nil {
				return nil, fmt.Errorf("dns server %q: %v", f, err)
			}
			ap = netip.AddrPortFrom(a, 53)
		}
		if !ap.Addr().Is4() {
			return nil, fmt.Errorf("dns server %q: the outer stack is IPv4 only", f)
		}
		out = append(out, ap)
	}
	return out, nil
}

// install makes r net.DefaultResolver.
func (r *outerResolver) install() {
	net.DefaultResolver = &net.Resolver{PreferGo: true, Dial: r.dial}
}

func (r *outerResolver) setLease(dns []netip.Addr) {
	r.mu.Lock()
	defer r.mu.Unlock()
	r.dhcp = r.dhcp[:0]
	for _, a := range dns {
		if a.Is4() {
			r.dhcp = append(r.dhcp, netip.AddrPortFrom(a, 53))
		}
	}
}

func (r *outerResolver) servers() []netip.AddrPort {
	r.mu.Lock()
	defer r.mu.Unlock()
	if len(r.fix) > 0 {
		return r.fix
	}
	return append([]netip.AddrPort(nil), r.dhcp...)
}

// dial is the resolver's Dial. Go asks it for each server it reads
// from /etc/resolv.conf (none in the image: it then asks for
// 127.0.0.1:53 and [::1]:53, two tries each); the address is not
// used, each call takes the next of r's servers in turn.
func (r *outerResolver) dial(ctx context.Context, network, _ string) (net.Conn, error) {
	if !strings.HasPrefix(network, "udp") {
		return nil, fmt.Errorf("dns over %s: the outer stack has UDP only", network)
	}
	ss := r.servers()
	if len(ss) == 0 {
		return nil, errors.New("no DNS server (none given, none in the lease)")
	}
	s := ss[int(r.next.Add(1)-1)%len(ss)]
	raddr := tcpip.FullAddress{NIC: outerNIC, Addr: tcpip.AddrFrom4(s.Addr().As4()), Port: s.Port()}
	c, err := gonet.DialUDP(r.o.Stack, nil, &raddr, ipv4.ProtocolNumber)
	if err != nil {
		return nil, fmt.Errorf("dns %s: %w", s, err)
	}
	return c, nil
}
