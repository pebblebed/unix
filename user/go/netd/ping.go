// Copyright 2026 Pebblebed Management Company, LLC.

// The first check of the outer stack: an ICMP echo to the gateway
// (ARP for it first, the stack's own), as n1j's probe made it
// (user/go/netstack/net0.go). A failure is logged, not fatal: Nebula
// may still reach its peers if the gateway does not answer echoes.
package main

import (
	"bytes"
	"net/netip"
	"time"

	"gvisor.dev/gvisor/pkg/tcpip"
	"gvisor.dev/gvisor/pkg/tcpip/header"
	"gvisor.dev/gvisor/pkg/tcpip/network/ipv4"
	"gvisor.dev/gvisor/pkg/tcpip/stack"
	"gvisor.dev/gvisor/pkg/tcpip/transport/icmp"
	"gvisor.dev/gvisor/pkg/waiter"
)

func pingGateway(s *stack.Stack, gw netip.Addr) {
	var wq waiter.Queue
	ep, e := s.NewEndpoint(icmp.ProtocolNumber4, ipv4.ProtocolNumber, &wq)
	if e != nil {
		logf("ping %s: endpoint: %v", gw, e)
		return
	}
	defer ep.Close()
	if e := ep.Connect(tcpip.FullAddress{NIC: outerNIC, Addr: tcpip.AddrFrom4(gw.As4())}); e != nil {
		logf("ping %s: connect: %v", gw, e)
		return
	}
	req := make([]byte, header.ICMPv4MinimumSize+8)
	h := header.ICMPv4(req)
	h.SetType(header.ICMPv4Echo)
	h.SetSequence(1)
	copy(req[header.ICMPv4MinimumSize:], "netd!!!!")
	we, ch := waiter.NewChannelEntry(waiter.ReadableEvents)
	wq.EventRegister(&we)
	defer wq.EventUnregister(&we)
	start := time.Now()
	if _, e := ep.Write(bytes.NewReader(req), tcpip.WriteOptions{}); e != nil {
		logf("ping %s: write: %v", gw, e)
		return
	}
	deadline := time.After(10 * time.Second)
	for {
		var b bytes.Buffer
		_, e := ep.Read(&b, tcpip.ReadOptions{})
		if e == nil {
			r := header.ICMPv4(b.Bytes())
			logf("ping %s: reply, type %d, %d bytes, %v", gw, r.Type(), len(r), time.Since(start).Round(time.Millisecond))
			return
		}
		if _, ok := e.(*tcpip.ErrWouldBlock); !ok {
			logf("ping %s: read: %v", gw, e)
			return
		}
		select {
		case <-ch:
		case <-deadline:
			logf("ping %s: no reply in 10 s", gw)
			return
		}
	}
}
