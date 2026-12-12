// Copyright 2026 Pebblebed Management Company, LLC.

package main

import (
	"net/netip"
	"syscall"
	"testing"
)

// The owner's rule, case by case (route.go).
func TestChooseNetwork(t *testing.T) {
	a := netip.MustParseAddr
	up := routeView{wire: true, overlay: netip.MustParsePrefix("192.168.100.2/24"), underlay: []netip.Addr{a("10.0.2.15")}}
	down := routeView{wire: true, underlay: up.underlay}
	any4 := a("0.0.0.0")
	cases := []struct {
		name  string
		v     routeView
		r     routeReq
		want  netKind
		errno syscall.Errno
	}{
		{"connect to the internet", up, routeReq{remote: a("1.1.1.1")}, netUnder, 0},
		{"connect to the local segment", up, routeReq{remote: a("10.0.2.2")}, netUnder, 0},
		{"connect to loopback", up, routeReq{remote: a("127.0.0.1")}, netUnder, 0},
		{"connect into the overlay", up, routeReq{remote: a("192.168.100.1")}, netOver, 0},
		{"connect to the overlay's edge", up, routeReq{remote: a("192.168.100.255")}, netOver, 0},
		{"connect past the overlay", up, routeReq{remote: a("192.168.101.1")}, netUnder, 0},
		{"connect to the overlay, Nebula down", down, routeReq{remote: a("192.168.100.1")}, netUnder, 0},
		{"connect from INADDR_ANY into the overlay", up, routeReq{local: any4, remote: a("192.168.100.1")}, netOver, 0},
		{"connect from the underlay's address into the overlay", up,
			routeReq{local: a("10.0.2.15"), remote: a("192.168.100.1")}, netUnder, 0},
		{"connect from the overlay's address out", up, routeReq{local: a("192.168.100.2"), remote: a("1.1.1.1")}, netOver, 0},
		{"listen on INADDR_ANY", up, routeReq{listen: true, local: any4}, netOver, 0},
		{"listen on no address", up, routeReq{listen: true}, netOver, 0},
		{"listen on INADDR_ANY, Nebula down", down, routeReq{listen: true, local: any4}, 0, syscall.EADDRNOTAVAIL},
		{"UDP any:9000", up, routeReq{listen: true, fixedUDP: true, local: any4}, netOver, 0},
		{"UDP any:9000, Nebula down", down, routeReq{listen: true, fixedUDP: true, local: any4}, netLoop, 0},
		{"UDP any:9000 on eth0", down, routeReq{listen: true, fixedUDP: true, local: any4, device: "eth0"}, netUnder, 0},
		{"UDP any:9000 on nebula1, Nebula down", down, routeReq{listen: true, fixedUDP: true, local: any4, device: "nebula1"}, 0, syscall.ENODEV},
		{"UDP any:0 draw, Nebula down", down, routeReq{listen: true}, 0, syscall.EADDRNOTAVAIL},
		{"listen on the underlay's address", up, routeReq{listen: true, local: a("10.0.2.15")}, netUnder, 0},
		{"listen on loopback", up, routeReq{listen: true, local: a("127.0.0.1")}, netUnder, 0},
		{"listen on the overlay's address", up, routeReq{listen: true, local: a("192.168.100.2")}, netOver, 0},
		{"listen on an address no one holds", up, routeReq{listen: true, local: a("10.9.9.9")}, 0, syscall.EADDRNOTAVAIL},
		{"listen on another overlay address", up, routeReq{listen: true, local: a("192.168.100.7")}, 0, syscall.EADDRNOTAVAIL},
		{"SO_BINDTODEVICE eth0, listening", up, routeReq{listen: true, device: "eth0"}, netUnder, 0},
		{"SO_BINDTODEVICE eth0, into the overlay", up, routeReq{device: "eth0", remote: a("192.168.100.1")}, netUnder, 0},
		{"SO_BINDTODEVICE nebula1, out", up, routeReq{device: "nebula1", remote: a("1.1.1.1")}, netOver, 0},
		{"SO_BINDTODEVICE nebula1, Nebula down", down, routeReq{device: "nebula1"}, 0, syscall.ENODEV},
		{"unknown device", up, routeReq{device: "nosuchdev0"}, 0, syscall.ENODEV},
		{"loopback alone", routeView{}, routeReq{device: "lo", listen: true, local: any4}, netUnder, 0},
		{"wire absent", routeView{}, routeReq{device: "eth0"}, 0, syscall.ENODEV},
		{"before DHCP", routeView{wire: true}, routeReq{device: "eth0"}, netUnder, 0},
		{"lo and loopback", up, routeReq{device: "lo", local: a("127.0.0.1")}, netUnder, 0},
		{"lo and wire", up, routeReq{device: "lo", local: a("10.0.2.15")}, 0, syscall.EADDRNOTAVAIL},
		{"eth0 and loopback", up, routeReq{device: "eth0", local: a("127.0.0.1")}, 0, syscall.EADDRNOTAVAIL},
		{"eth0 and wire", up, routeReq{device: "eth0", local: a("10.0.2.15")}, netUnder, 0},
		{"SO_BINDTODEVICE eth0 and the overlay's address", up,
			routeReq{listen: true, device: "eth0", local: a("192.168.100.2")}, 0, syscall.EADDRNOTAVAIL},
		{"SO_BINDTODEVICE nebula1 and INADDR_ANY", up, routeReq{listen: true, device: "nebula1", local: any4}, netOver, 0},
	}
	for _, c := range cases {
		got, errno := chooseNetwork(c.v, c.r)
		if errno != c.errno || (errno == 0 && got != c.want) {
			t.Errorf("%s: got %v, %v; want %v, %v", c.name, got, errno, c.want, c.errno)
		}
	}
}
