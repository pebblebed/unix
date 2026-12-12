// Copyright 2026 Pebblebed Management Company, LLC.

// The outer stack: one gVisor netstack on the frame device, with an
// IPv4 address and a default route through the gateway, from a DHCP
// lease (dhcp.go) or given, and a loopback NIC holding 127.0.0.1/8.
// ARP and ICMP echo replies are the stack's own. This is the underlay
// Nebula's UDP runs on (udpconn.go), the path of the resolver's
// queries (dns.go), and the TCP of the sockets the kernel forwards
// to the underlay (netsock.go, route.go).
package main

import (
	"fmt"
	"net/netip"
	"strings"
	"sync"
	"syscall"
	"unsafe"

	"gvisor.dev/gvisor/pkg/tcpip"
	"gvisor.dev/gvisor/pkg/tcpip/adapters/gonet"
	"gvisor.dev/gvisor/pkg/tcpip/header"
	"gvisor.dev/gvisor/pkg/tcpip/link/fdbased"
	"gvisor.dev/gvisor/pkg/tcpip/link/loopback"
	"gvisor.dev/gvisor/pkg/tcpip/network/arp"
	"gvisor.dev/gvisor/pkg/tcpip/network/ipv4"
	"gvisor.dev/gvisor/pkg/tcpip/stack"
	"gvisor.dev/gvisor/pkg/tcpip/transport/icmp"
	"gvisor.dev/gvisor/pkg/tcpip/transport/tcp"
	"gvisor.dev/gvisor/pkg/tcpip/transport/udp"
	"gvisor.dev/gvisor/pkg/waiter"
)

const (
	outerNIC tcpip.NICID = 1
	loopNIC  tcpip.NICID = 2
	mtu                  = 1500

	// /dev/net0's ioctls (files/netdev.h; syscall/ABI.md).
	netdevGetMAC = 0x89f0
	netdevGetMTU = 0x89f1
)

// openDev opens the frame device: /dev/net0 (or any character
// device that carries one Ethernet frame a read and a write), or
// "packet:IFNAME", an AF_PACKET socket on a Linux interface, which is
// what stands in for /dev/net0 on the reference kernel. It returns
// the descriptor and the MAC.
func openDev(dev string) (int, tcpip.LinkAddress, error) {
	if name, ok := strings.CutPrefix(dev, "packet:"); ok {
		return openPacket(name)
	}
	fd, err := syscall.Open(dev, syscall.O_RDWR, 0)
	if err != nil {
		return -1, "", fmt.Errorf("open %s: %w", dev, err)
	}
	var m [6]byte
	if _, _, e := syscall.Syscall(syscall.SYS_IOCTL, uintptr(fd), netdevGetMAC, uintptr(unsafe.Pointer(&m[0]))); e != 0 {
		return -1, "", fmt.Errorf("%s: NETDEV_GETMAC: %w", dev, e)
	}
	var devMTU int32
	if _, _, e := syscall.Syscall(syscall.SYS_IOCTL, uintptr(fd), netdevGetMTU, uintptr(unsafe.Pointer(&devMTU))); e != 0 {
		return -1, "", fmt.Errorf("%s: NETDEV_GETMTU: %w", dev, e)
	}
	if devMTU != mtu {
		return -1, "", fmt.Errorf("%s: MTU %d, want %d", dev, devMTU, mtu)
	}
	// A writev on /dev/net0 is one frame of all its iovecs (PLAN.md,
	// n1j2), so fdbased's default header-and-payload writes need no
	// option.
	return fd, tcpip.LinkAddress(m[:]), nil
}

// openPacket opens an AF_PACKET socket bound to the interface, which
// it sets up; the interface must have no address of its own, or the
// host kernel's stack answers for it beside this one.
func openPacket(name string) (int, tcpip.LinkAddress, error) {
	ifi, err := netInterface(name)
	if err != nil {
		return -1, "", err
	}
	proto := int(htons(syscall.ETH_P_ALL))
	fd, err := syscall.Socket(syscall.AF_PACKET, syscall.SOCK_RAW, proto)
	if err != nil {
		return -1, "", fmt.Errorf("packet socket: %w", err)
	}
	if err := syscall.Bind(fd, &syscall.SockaddrLinklayer{Protocol: uint16(proto), Ifindex: ifi.index}); err != nil {
		return -1, "", fmt.Errorf("bind %s: %w", name, err)
	}
	return fd, ifi.mac, nil
}

func htons(v uint16) uint16 { return v<<8 | v>>8 }

// outerNet is the outer stack and the address it holds: a lease's
// or the static one, or, with none, 0.0.0.0, the source of DHCP's
// first broadcasts (gVisor routes a broadcast only from an address
// the NIC has; it takes 255.255.255.255 in without one).
type outerNet struct {
	*stack.Stack
	dev string
	mac tcpip.LinkAddress
	mu  sync.Mutex
	cur tcpip.AddressWithPrefix // what was added; zero before the first
}

// newOuter makes the stack on the device with no address yet; for
// dev "none", the stack with its loopback NIC alone.
func newOuter(dev string) (*outerNet, error) {
	if dev == "none" {
		s := stack.New(stack.Options{
			NetworkProtocols:   []stack.NetworkProtocolFactory{ipv4.NewProtocol},
			TransportProtocols: []stack.TransportProtocolFactory{udp.NewProtocol, icmp.NewProtocol4, tcp.NewProtocol},
		})
		if err := setupLoopTCP(s); err != nil {
			return nil, err
		}
		logf("outer stack: the loopback alone")
		return &outerNet{Stack: s, dev: dev}, nil
	}
	fd, mac, err := openDev(dev)
	if err != nil {
		return nil, err
	}
	ep, err := fdbased.New(&fdbased.Options{
		FDs:            []int{fd},
		MTU:            mtu,
		EthernetHeader: true,
		Address:        mac,
	})
	if err != nil {
		return nil, fmt.Errorf("fdbased: %w", err)
	}
	s := stack.New(stack.Options{
		NetworkProtocols:   []stack.NetworkProtocolFactory{ipv4.NewProtocol, arp.NewProtocol},
		TransportProtocols: []stack.TransportProtocolFactory{udp.NewProtocol, icmp.NewProtocol4, tcp.NewProtocol},
	})
	if e := s.CreateNIC(outerNIC, ep); e != nil {
		return nil, fmt.Errorf("CreateNIC: %v", e)
	}
	if err := setupLoopTCP(s); err != nil {
		return nil, err
	}
	logf("outer stack on %s, mac %s", dev, mac)
	return &outerNet{Stack: s, dev: dev, mac: mac}, nil
}

// setupLoopTCP gives s the loopback NIC (127.0.0.1/8; its route is
// in every table setAddr makes) and bounds each TCP endpoint's send
// and receive buffers (tcpBufMax, netsock.go).
func setupLoopTCP(s *stack.Stack) error {
	if e := s.CreateNIC(loopNIC, loopback.New()); e != nil {
		return fmt.Errorf("CreateNIC loopback: %v", e)
	}
	lo := tcpip.ProtocolAddress{Protocol: ipv4.ProtocolNumber,
		AddressWithPrefix: tcpip.AddressWithPrefix{Address: tcpip.AddrFrom4([4]byte{127, 0, 0, 1}), PrefixLen: 8}}
	if e := s.AddProtocolAddress(loopNIC, lo, stack.AddressProperties{}); e != nil {
		return fmt.Errorf("AddProtocolAddress %s: %v", lo.AddressWithPrefix, e)
	}
	s.SetRouteTable(loopRoutes())
	snd := tcpip.TCPSendBufferSizeRangeOption{Min: 4096, Default: tcpBufFirst, Max: tcpBufMax}
	rcv := tcpip.TCPReceiveBufferSizeRangeOption{Min: 4096, Default: tcpBufFirst, Max: tcpBufMax}
	if e := s.SetTransportProtocolOption(tcp.ProtocolNumber, &snd); e != nil {
		return fmt.Errorf("tcp send buffer: %v", e)
	}
	if e := s.SetTransportProtocolOption(tcp.ProtocolNumber, &rcv); e != nil {
		return fmt.Errorf("tcp receive buffer: %v", e)
	}
	return nil
}

func loopRoutes() []tcpip.Route {
	lo := tcpip.AddressWithPrefix{Address: tcpip.AddrFrom4([4]byte{127, 0, 0, 0}), PrefixLen: 8}
	return []tcpip.Route{{Destination: lo.Subnet(), NIC: loopNIC}}
}

var unbound = tcpip.AddressWithPrefix{Address: header.IPv4Any, PrefixLen: 32}

// setAddr makes addr (a prefix) the stack's one address, with a
// route to its subnet and the default route through gw when gw is
// valid; an invalid addr leaves the stack unbound (0.0.0.0, and the
// loopback's route alone).
func (o *outerNet) setAddr(addr netip.Prefix, gw netip.Addr) error {
	o.mu.Lock()
	defer o.mu.Unlock()
	next := unbound
	if addr.IsValid() {
		next = tcpip.AddressWithPrefix{Address: tcpip.AddrFrom4(addr.Addr().As4()), PrefixLen: addr.Bits()}
	}
	if next != o.cur {
		if o.cur.Address.Len() != 0 {
			if e := o.RemoveAddress(outerNIC, o.cur.Address); e != nil {
				return fmt.Errorf("RemoveAddress %s: %v", o.cur, e)
			}
		}
		pa := tcpip.ProtocolAddress{Protocol: ipv4.ProtocolNumber, AddressWithPrefix: next}
		if e := o.AddProtocolAddress(outerNIC, pa, stack.AddressProperties{}); e != nil {
			return fmt.Errorf("AddProtocolAddress %s: %v", next, e)
		}
		o.cur = next
	}
	if !addr.IsValid() {
		o.SetRouteTable(loopRoutes())
		return nil
	}
	routes := append(loopRoutes(), tcpip.Route{Destination: next.Subnet(), NIC: outerNIC})
	if gw.Is4() {
		routes = append(routes, tcpip.Route{Destination: header.IPv4EmptySubnet, Gateway: tcpip.AddrFrom4(gw.As4()), NIC: outerNIC})
	}
	o.SetRouteTable(routes)
	logf("outer stack: %s via %v", addr, gw)
	return nil
}

// dhcpConn is UDP port 68 on the stack, broadcast allowed, for the
// DHCP client (dhcp.go).
func (o *outerNet) dhcpConn() (*gonet.UDPConn, error) {
	var wq waiter.Queue
	ep, e := o.NewEndpoint(udp.ProtocolNumber, ipv4.ProtocolNumber, &wq)
	if e != nil {
		return nil, fmt.Errorf("dhcp endpoint: %v", e)
	}
	ep.SocketOptions().SetBroadcast(true)
	if e := ep.Bind(tcpip.FullAddress{NIC: outerNIC, Port: dhcpClientPort}); e != nil {
		ep.Close()
		return nil, fmt.Errorf("dhcp bind: %v", e)
	}
	return gonet.NewUDPConn(&wq, ep), nil
}
