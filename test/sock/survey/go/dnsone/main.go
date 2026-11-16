// Copyright 2026 Pebblebed Management Company, LLC.

// dnsone: the socket survey's name server in the guest (PLAN.md, n2a;
// doc/sock-survey.md), run untraced: test/netd/dns.py's answers on
// ADDR:53 (UDP). An A query for NAME is answered with IP (TTL 30), any
// other type for NAME with no answer and NOERROR, any other name
// NXDOMAIN. (busybox dnsd answers AAAA with NOTIMP, which musl's
// getaddrinfo takes as a failure of the whole lookup.)
//   dnsone ADDR NAME IP
package main

import (
	"encoding/binary"
	"fmt"
	"net"
	"os"
	"strings"
)

func qname(b []byte, i int) (string, int, bool) {
	var labels []string
	for i < len(b) && b[i] != 0 {
		n := int(b[i])
		if i+1+n > len(b) {
			return "", 0, false
		}
		labels = append(labels, string(b[i+1:i+1+n]))
		i += 1 + n
	}
	return strings.ToLower(strings.Join(labels, ".")), i + 1, i < len(b)
}

func main() {
	name, ip := strings.ToLower(os.Args[2]), net.ParseIP(os.Args[3]).To4()
	c, err := net.ListenPacket("udp4", net.JoinHostPort(os.Args[1], "53"))
	if err != nil {
		fmt.Println("dnsone:", err)
		os.Exit(1)
	}
	b := make([]byte, 1500)
	for {
		n, peer, err := c.ReadFrom(b)
		if err != nil || n < 12 {
			continue
		}
		q := b[:n]
		if q[2]&0x80 != 0 || binary.BigEndian.Uint16(q[4:]) != 1 {
			continue
		}
		got, end, ok := qname(q, 12)
		if !ok || end+4 > n {
			continue
		}
		qtype := binary.BigEndian.Uint16(q[end:])
		r := append([]byte{}, q[:end+4]...)
		r[2], r[3] = 0x81, 0x80 // a response, recursion desired and available
		binary.BigEndian.PutUint16(r[6:], 0)
		binary.BigEndian.PutUint16(r[8:], 0)
		binary.BigEndian.PutUint16(r[10:], 0)
		switch {
		case got != name:
			r[3] |= 3 // NXDOMAIN
		case qtype == 1:
			binary.BigEndian.PutUint16(r[6:], 1)
			r = append(r, 0xc0, 12, 0, 1, 0, 1, 0, 0, 0, 30, 0, 4)
			r = append(r, ip...)
		}
		c.WriteTo(r, peer)
	}
}
