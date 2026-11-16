// Copyright 2026 Pebblebed Management Company, LLC.

// The probe over the frame device (PLAN.md, n1j): where /dev/net0
// opens, one gVisor stack is a NIC on it through the fd-based link
// endpoint, as is (readv, writev, ppoll on the descriptor and its stop
// eventfd, fstat S_IFCHR), at QEMU's user network's static address
// 10.0.2.15/24 with the gateway 10.0.2.2: an ICMP echo to the gateway,
// then a TCP connection to it (QEMU forwards 10.0.2.2:port to the
// host's loopback), a line each way. One option differs from the
// defaults: MaxSyscallHeaderBytes of one iovec, so each frame is one
// writev of one iovec, since this kernel's writev is a write an iovec
// (syscall/ABI.md, /dev/net0).
package main

import (
	"bytes"
	"context"
	"fmt"
	"io"
	"os"
	"syscall"
	"time"
	"unsafe"

	"gvisor.dev/gvisor/pkg/tcpip"
	"gvisor.dev/gvisor/pkg/tcpip/adapters/gonet"
	"gvisor.dev/gvisor/pkg/tcpip/header"
	"gvisor.dev/gvisor/pkg/tcpip/link/fdbased"
	"gvisor.dev/gvisor/pkg/tcpip/network/arp"
	"gvisor.dev/gvisor/pkg/tcpip/network/ipv4"
	"gvisor.dev/gvisor/pkg/tcpip/stack"
	"gvisor.dev/gvisor/pkg/tcpip/transport/icmp"
	"gvisor.dev/gvisor/pkg/tcpip/transport/tcp"
	"gvisor.dev/gvisor/pkg/waiter"
)

const netdevGetMAC = 0x89f0

var gateway = tcpip.AddrFrom4([4]byte{10, 0, 2, 2})

func net0(fd int) {
	var mac [6]byte
	if _, _, e := syscall.Syscall(syscall.SYS_IOCTL, uintptr(fd), netdevGetMAC, uintptr(unsafe.Pointer(&mac[0]))); e != 0 {
		check(e)
	}
	fmt.Printf("t: net0 mac %x\n", mac[:])
	ep, err := fdbased.New(&fdbased.Options{
		FDs:                   []int{fd},
		MTU:                   1500,
		EthernetHeader:        true,
		Address:               tcpip.LinkAddress(mac[:]),
		MaxSyscallHeaderBytes: 16,
	})
	check(err)
	s := stack.New(stack.Options{
		NetworkProtocols:   []stack.NetworkProtocolFactory{ipv4.NewProtocol, arp.NewProtocol},
		TransportProtocols: []stack.TransportProtocolFactory{tcp.NewProtocol, icmp.NewProtocol4},
	})
	if e := s.CreateNIC(1, ep); e != nil {
		check(fmt.Errorf("CreateNIC: %v", e))
	}
	pa := tcpip.ProtocolAddress{
		Protocol:          ipv4.ProtocolNumber,
		AddressWithPrefix: tcpip.AddrFrom4([4]byte{10, 0, 2, 15}).WithPrefix(),
	}
	pa.AddressWithPrefix.PrefixLen = 24
	if e := s.AddProtocolAddress(1, pa, stack.AddressProperties{}); e != nil {
		check(fmt.Errorf("AddProtocolAddress: %v", e))
	}
	s.SetRouteTable([]tcpip.Route{
		{Destination: pa.AddressWithPrefix.Subnet(), NIC: 1},
		{Destination: header.IPv4EmptySubnet, Gateway: gateway, NIC: 1},
	})
	fmt.Println("t: net0 stack up, 10.0.2.15/24")

	ping(s)

	port := uint16(7777)
	if p := os.Getenv("PORT"); p != "" {
		fmt.Sscan(p, &port)
	}
	ctx, cancel := context.WithTimeout(context.Background(), 10*time.Second)
	defer cancel()
	conn, err := gonet.DialContextTCP(ctx, s, tcpip.FullAddress{NIC: 1, Addr: gateway, Port: port}, ipv4.ProtocolNumber)
	if err != nil {
		fmt.Println("t: net0 tcp: dial:", err)
		return
	}
	fmt.Println("t: net0 tcp: connected to 10.0.2.2 port", port)
	_, err = io.WriteString(conn, "ping\n")
	check(err)
	conn.SetReadDeadline(time.Now().Add(10 * time.Second))
	buf := make([]byte, 64)
	n, err := conn.Read(buf)
	if err != nil {
		fmt.Println("t: net0 tcp: read:", err)
		return
	}
	fmt.Printf("t: net0 tcp: read %q\n", buf[:n])
	conn.Close()
}

// An ICMP echo to the gateway through a ping endpoint.
func ping(s *stack.Stack) {
	var wq waiter.Queue
	ep, e := s.NewEndpoint(icmp.ProtocolNumber4, ipv4.ProtocolNumber, &wq)
	if e != nil {
		fmt.Println("t: net0 ping: endpoint:", e)
		return
	}
	defer ep.Close()
	if e := ep.Connect(tcpip.FullAddress{NIC: 1, Addr: gateway}); e != nil {
		fmt.Println("t: net0 ping: connect:", e)
		return
	}
	req := make([]byte, header.ICMPv4MinimumSize+8)
	h := header.ICMPv4(req)
	h.SetType(header.ICMPv4Echo)
	h.SetSequence(1)
	copy(req[header.ICMPv4MinimumSize:], "punix!!!")
	we, ch := waiter.NewChannelEntry(waiter.ReadableEvents)
	wq.EventRegister(&we)
	defer wq.EventUnregister(&we)
	if _, e := ep.Write(bytes.NewReader(req), tcpip.WriteOptions{}); e != nil {
		fmt.Println("t: net0 ping: write:", e)
		return
	}
	deadline := time.After(10 * time.Second)
	for {
		var b bytes.Buffer
		_, e := ep.Read(&b, tcpip.ReadOptions{})
		if e == nil {
			r := header.ICMPv4(b.Bytes())
			fmt.Printf("t: net0 ping: reply from 10.0.2.2, type %d, %d bytes\n", r.Type(), len(r))
			return
		}
		if _, ok := e.(*tcpip.ErrWouldBlock); !ok {
			fmt.Println("t: net0 ping: read:", e)
			return
		}
		select {
		case <-ch:
		case <-deadline:
			fmt.Println("t: net0 ping: no reply in 10 s")
			return
		}
	}
}
