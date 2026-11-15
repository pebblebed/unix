// Copyright 2026 Pebblebed Management Company, LLC.

// Probe (d) of PLAN.md's n1a (doc/net-survey.md): Nebula's `service`
// package as a library. Two nodes in one process, a lighthouse and a
// client, each with its overlay inside gVisor's netstack (no TUN);
// their outside is the kernel's UDP on the loopback. The client dials
// TCP to the lighthouse's overlay address and the two exchange a line.
// Shaped after the package's own TestService; the certificates are
// made at start by nebula's cert_test helpers, valid five minutes.
package main

import (
	"context"
	"fmt"
	"net/netip"
	"os"
	"syscall"
	"time"
	"unsafe"

	"github.com/slackhq/nebula"
	"github.com/slackhq/nebula/cert"
	"github.com/slackhq/nebula/cert_test"
	"github.com/slackhq/nebula/config"
	"github.com/slackhq/nebula/logging"
	"github.com/slackhq/nebula/overlay"
	"github.com/slackhq/nebula/service"
	"go.yaml.in/yaml/v3"
)

type m = map[string]any

const lighthousePort = 4242

func node(ca cert.Certificate, caKey []byte, name, addr string, extra m) *service.Service {
	now := time.Now()
	_, _, key, crt := cert_test.NewTestCert(cert.Version2, cert.Curve_CURVE25519, ca, caKey, name,
		now, now.Add(5*time.Minute), []netip.Prefix{netip.MustParsePrefix(addr + "/24")}, nil, []string{})
	caPEM, err := ca.MarshalPEM()
	check(err)
	any := []m{{"proto": "any", "port": "any", "host": "any"}}
	c := m{
		"pki":        m{"ca": string(caPEM), "cert": string(crt), "key": string(key)},
		"firewall":   m{"outbound": any, "inbound": any},
		"handshakes": m{"try_interval": "200ms"},
		"logging":    m{"level": "warning"},
	}
	for k, v := range extra {
		c[k] = v
	}
	text, err := yaml.Marshal(c)
	check(err)
	var cfg config.C
	check(cfg.LoadString(string(text)))
	control, err := nebula.Main(&cfg, false, "probe", logging.NewLogger(os.Stdout), overlay.NewUserDeviceFromConfig)
	check(err)
	s, err := service.New(control)
	check(err)
	return s
}

func check(err error) {
	if err != nil {
		fmt.Println("t: error:", err)
		os.Exit(1)
	}
}

// loopbackUp sets IFF_UP on lo, which a kernel booted straight into
// this program as init has left down (the reference kernel's
// initramfs boot). On a running system it is already up.
func loopbackUp() {
	fd, err := syscall.Socket(syscall.AF_INET, syscall.SOCK_DGRAM, 0)
	if err != nil {
		fmt.Println("t: lo: socket:", err)
		return
	}
	defer syscall.Close(fd)
	var ifr [40]byte
	copy(ifr[:], "lo")
	*(*uint16)(unsafe.Pointer(&ifr[16])) = syscall.IFF_UP | syscall.IFF_LOOPBACK | syscall.IFF_RUNNING
	if _, _, e := syscall.Syscall(syscall.SYS_IOCTL, uintptr(fd), syscall.SIOCSIFFLAGS, uintptr(unsafe.Pointer(&ifr[0]))); e != 0 {
		fmt.Println("t: lo: SIOCSIFFLAGS:", e)
	}
}

func main() {
	loopbackUp()
	now := time.Now()
	ca, _, caKey, _ := cert_test.NewTestCaCert(cert.Version2, cert.Curve_CURVE25519,
		now, now.Add(10*time.Minute), nil, nil, []string{})
	a := node(ca, caKey, "a", "10.0.0.1", m{
		"lighthouse": m{"am_lighthouse": true},
		"listen":     m{"host": "127.0.0.1", "port": lighthousePort},
	})
	b := node(ca, caKey, "b", "10.0.0.2", m{
		"static_host_map": m{"10.0.0.1": []string{fmt.Sprintf("127.0.0.1:%d", lighthousePort)}},
		"lighthouse":      m{"hosts": []string{"10.0.0.1"}, "interval": 1},
		"listen":          m{"host": "127.0.0.1", "port": 0},
	})
	fmt.Println("t: two nodes up")

	ln, err := a.Listen("tcp", ":1234")
	check(err)
	got := make(chan string)
	go func() {
		conn, err := ln.Accept()
		check(err)
		buf := make([]byte, 64)
		n, err := conn.Read(buf)
		check(err)
		_, err = conn.Write([]byte("pong"))
		check(err)
		got <- string(buf[:n])
	}()

	ctx, cancel := context.WithTimeout(context.Background(), 20*time.Second)
	defer cancel()
	conn, err := b.DialContext(ctx, "tcp", "10.0.0.1:1234")
	check(err)
	_, err = conn.Write([]byte("ping"))
	check(err)
	buf := make([]byte, 64)
	n, err := conn.Read(buf)
	check(err)
	fmt.Println("t: lighthouse read", <-got, "and the client read", string(buf[:n]))
	conn.Close()
	a.Close()
	b.Close()
}
