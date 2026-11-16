// Copyright 2026 Pebblebed Management Company, LLC.

// The outer stack: one gVisor netstack whose only NIC is the frame
// device, with a static IPv4 address and a default route through the
// gateway. ARP and ICMP echo replies are the stack's own. This is the
// underlay Nebula's UDP runs on (udpconn.go).
package main

import (
	"fmt"
	"net/netip"
	"strings"
	"syscall"
	"unsafe"

	"gvisor.dev/gvisor/pkg/tcpip"
	"gvisor.dev/gvisor/pkg/tcpip/header"
	"gvisor.dev/gvisor/pkg/tcpip/link/fdbased"
	"gvisor.dev/gvisor/pkg/tcpip/network/arp"
	"gvisor.dev/gvisor/pkg/tcpip/network/ipv4"
	"gvisor.dev/gvisor/pkg/tcpip/stack"
	"gvisor.dev/gvisor/pkg/tcpip/transport/icmp"
	"gvisor.dev/gvisor/pkg/tcpip/transport/udp"
)

const (
	outerNIC = 1
	mtu      = 1500

	// /dev/net0's ioctls (files/netdev.h; syscall/ABI.md).
	netdevGetMAC = 0x89f0
	netdevGetMTU = 0x89f1
)

// openDev opens the frame device: /dev/net0 (or any character
// device that carries one Ethernet frame a read and a write), or
// "packet:IFNAME", an AF_PACKET socket on a Linux interface, which is
// what stands in for /dev/net0 on the reference kernel. It returns
// the descriptor, the MAC and whether writes must be one iovec.
func openDev(dev string) (fd int, mac tcpip.LinkAddress, oneIovec bool, err error) {
	if name, ok := strings.CutPrefix(dev, "packet:"); ok {
		fd, mac, err = openPacket(name)
		return fd, mac, false, err
	}
	fd, err = syscall.Open(dev, syscall.O_RDWR, 0)
	if err != nil {
		return -1, "", false, fmt.Errorf("open %s: %w", dev, err)
	}
	var m [6]byte
	if _, _, e := syscall.Syscall(syscall.SYS_IOCTL, uintptr(fd), netdevGetMAC, uintptr(unsafe.Pointer(&m[0]))); e != 0 {
		return -1, "", false, fmt.Errorf("%s: NETDEV_GETMAC: %w", dev, e)
	}
	var devMTU int32
	if _, _, e := syscall.Syscall(syscall.SYS_IOCTL, uintptr(fd), netdevGetMTU, uintptr(unsafe.Pointer(&devMTU))); e != 0 {
		return -1, "", false, fmt.Errorf("%s: NETDEV_GETMTU: %w", dev, e)
	}
	if devMTU != mtu {
		return -1, "", false, fmt.Errorf("%s: MTU %d, want %d", dev, devMTU, mtu)
	}
	// This kernel's writev sends one frame an iovec (syscall/ABI.md,
	// /dev/net0; PLAN.md, n1j), so every frame must leave as one.
	return fd, tcpip.LinkAddress(m[:]), true, nil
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

// newOuter makes the stack on the device at addr (a prefix) with the
// default route through gw.
func newOuter(dev string, addr netip.Prefix, gw netip.Addr) (*stack.Stack, error) {
	fd, mac, oneIovec, err := openDev(dev)
	if err != nil {
		return nil, err
	}
	opts := fdbased.Options{
		FDs:            []int{fd},
		MTU:            mtu,
		EthernetHeader: true,
		Address:        mac,
	}
	if oneIovec {
		// One iovec a writev: header and payload are copied into one
		// buffer, a documented fdbased option. Dropped once writev
		// gathers (PLAN.md, n1j2).
		opts.MaxSyscallHeaderBytes = 16
	}
	ep, err := fdbased.New(&opts)
	if err != nil {
		return nil, fmt.Errorf("fdbased: %w", err)
	}
	s := stack.New(stack.Options{
		NetworkProtocols:   []stack.NetworkProtocolFactory{ipv4.NewProtocol, arp.NewProtocol},
		TransportProtocols: []stack.TransportProtocolFactory{udp.NewProtocol, icmp.NewProtocol4},
	})
	if e := s.CreateNIC(outerNIC, ep); e != nil {
		return nil, fmt.Errorf("CreateNIC: %v", e)
	}
	pa := tcpip.ProtocolAddress{
		Protocol: ipv4.ProtocolNumber,
		AddressWithPrefix: tcpip.AddressWithPrefix{
			Address:   tcpip.AddrFrom4(addr.Addr().As4()),
			PrefixLen: addr.Bits(),
		},
	}
	if e := s.AddProtocolAddress(outerNIC, pa, stack.AddressProperties{}); e != nil {
		return nil, fmt.Errorf("AddProtocolAddress: %v", e)
	}
	s.SetRouteTable([]tcpip.Route{
		{Destination: pa.AddressWithPrefix.Subnet(), NIC: outerNIC},
		{Destination: header.IPv4EmptySubnet, Gateway: tcpip.AddrFrom4(gw.As4()), NIC: outerNIC},
	})
	logf("outer stack on %s, mac %s, %s via %s", dev, mac, addr, gw)
	return s, nil
}
