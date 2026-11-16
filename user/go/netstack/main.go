// Copyright 2026 Pebblebed Management Company, LLC.

// Probe (c) of PLAN.md's n1a (doc/net-survey.md): gVisor's netstack
// over its fd-based link endpoint. Two stacks in one process, each a
// NIC on one end of a socketpair(AF_UNIX, SOCK_SEQPACKET): one record
// is one Ethernet frame, which is the shape of the frame device the
// survey asks for (read one frame, write one frame, poll). A TCP
// connection from 192.168.7.2 to 192.168.7.1 carries a line each way.
package main

import (
	"fmt"
	"io"
	"os"
	"syscall"

	"gvisor.dev/gvisor/pkg/tcpip"
	"gvisor.dev/gvisor/pkg/tcpip/adapters/gonet"
	"gvisor.dev/gvisor/pkg/tcpip/link/fdbased"
	"gvisor.dev/gvisor/pkg/tcpip/network/arp"
	"gvisor.dev/gvisor/pkg/tcpip/network/ipv4"
	"gvisor.dev/gvisor/pkg/tcpip/stack"
	"gvisor.dev/gvisor/pkg/tcpip/transport/tcp"
)

func check(err error) {
	if err != nil {
		fmt.Println("t: error:", err)
		os.Exit(1)
	}
}

func newStack(fd int, mac tcpip.LinkAddress, addr [4]byte) *stack.Stack {
	ep, err := fdbased.New(&fdbased.Options{
		FDs:            []int{fd},
		MTU:            1500,
		EthernetHeader: true,
		Address:        mac,
	})
	check(err)
	s := stack.New(stack.Options{
		NetworkProtocols:   []stack.NetworkProtocolFactory{ipv4.NewProtocol, arp.NewProtocol},
		TransportProtocols: []stack.TransportProtocolFactory{tcp.NewProtocol},
	})
	if e := s.CreateNIC(1, ep); e != nil {
		check(fmt.Errorf("CreateNIC: %v", e))
	}
	pa := tcpip.ProtocolAddress{
		Protocol:          ipv4.ProtocolNumber,
		AddressWithPrefix: tcpip.AddrFrom4(addr).WithPrefix(),
	}
	pa.AddressWithPrefix.PrefixLen = 24
	if e := s.AddProtocolAddress(1, pa, stack.AddressProperties{}); e != nil {
		check(fmt.Errorf("AddProtocolAddress: %v", e))
	}
	s.SetRouteTable([]tcpip.Route{{Destination: pa.AddressWithPrefix.Subnet(), NIC: 1}})
	return s
}

func main() {
	if fd, err := syscall.Open("/dev/net0", syscall.O_RDWR, 0); err == nil {
		net0(fd) // net0.go: one stack over the frame device
		return
	}
	fds, err := syscall.Socketpair(syscall.AF_UNIX, syscall.SOCK_SEQPACKET, 0)
	check(err)
	server := newStack(fds[0], "\x02\x00\x00\x00\x00\x01", [4]byte{192, 168, 7, 1})
	client := newStack(fds[1], "\x02\x00\x00\x00\x00\x02", [4]byte{192, 168, 7, 2})
	fmt.Println("t: two stacks up")

	at := tcpip.FullAddress{NIC: 1, Addr: tcpip.AddrFrom4([4]byte{192, 168, 7, 1}), Port: 1234}
	ln, err := gonet.ListenTCP(server, at, ipv4.ProtocolNumber)
	check(err)
	got := make(chan string)
	go func() {
		conn, err := ln.Accept()
		check(err)
		buf := make([]byte, 64)
		n, err := conn.Read(buf)
		check(err)
		_, err = io.WriteString(conn, "pong")
		check(err)
		got <- string(buf[:n])
	}()

	conn, err := gonet.DialTCP(client, at, ipv4.ProtocolNumber)
	check(err)
	_, err = io.WriteString(conn, "ping")
	check(err)
	buf := make([]byte, 64)
	n, err := conn.Read(buf)
	check(err)
	fmt.Println("t: server read", <-got, "and the client read", string(buf[:n]))
	conn.Close()
}
