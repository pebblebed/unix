// Copyright 2026 Pebblebed Management Company, LLC.

// netd: this system's network (PLAN.md, n1k; doc/netd.md). One Go
// process that owns the frame device and is a Nebula node:
//
//	/dev/net0 -> the outer stack (outer.go: gVisor's netstack, an
//	address by DHCP or given, ARP, ICMP; dhcp.go, and dns.go for
//	the names in Nebula's file) -> Nebula's outside (udpconn.go: a
//	udp.Conn on that stack's UDP, by the listener factory of
//	nebula.patch) -> Nebula -> its inside (the `service` package:
//	a second netstack, the overlay address)
//
// On the overlay the daemon answers ping (the inner stack's own),
// serves a line on a TCP port, and with -fetch reads a line from a
// peer's port and prints it.
// It serves the kernel's sockets over /dev/netsock (netsock.go),
// each on the network route.go's rule chooses, and answers DNS for
// them on 127.0.0.1:53 (dns.go: a forwarder to the -dns servers or
// the lease's). With -dev none and -nebula none it is the loopback
// alone, which is how test/diff's user/t_udp.c runs it. Configuration is the flags below, or
// the same names one a line in -config's file ("name value"), the
// command line winning; Nebula's own is a YAML file (-nebula).
package main

import (
	"bufio"
	"context"
	"flag"
	"fmt"
	"io"
	"net"
	"net/netip"
	"os"
	"strings"
	"time"

	"github.com/slackhq/nebula"
	"github.com/slackhq/nebula/config"
	"github.com/slackhq/nebula/logging"
	"github.com/slackhq/nebula/overlay"
	"github.com/slackhq/nebula/service"
	"gvisor.dev/gvisor/pkg/tcpip"
	"gvisor.dev/gvisor/pkg/tcpip/adapters/gonet"
	"gvisor.dev/gvisor/pkg/tcpip/network/ipv4"
)

var (
	configPath = flag.String("config", "/etc/netd/netd.conf", "file of `name value` lines setting the flags below")
	dev        = flag.String("dev", "/dev/net0", "the frame device, or packet:IFNAME (an AF_PACKET socket), or none (the loopback alone)")
	addrFlag   = flag.String("addr", "", "the outer stack's IPv4 address and prefix (none: DHCP)")
	gwFlag     = flag.String("gw", "", "the outer stack's gateway, with -addr")
	dnsFlag    = flag.String("dns", "", "DNS servers, addr[:port] by commas (none: the lease's)")
	maxLease   = flag.Duration("dhcp-lease", 0, "the longest lease kept before renewing as if it were that long (0: the server's)")
	nebulaPath = flag.String("nebula", "/etc/netd/nebula.yml", "Nebula's configuration (none: no Nebula, no overlay)")
	dnsServe   = flag.String("dns-serve", "127.0.0.1:53", "where on the outer stack the kernel's sockets are answered DNS (\"\": nowhere)")
	loopEcho   = flag.Uint("loop-echo", 0, "one loopback TCP echo connection for t_udp (0: disabled)")
	servePort  = flag.Int("serve", 7000, "overlay TCP port on which to serve -line (0: none)")
	line       = flag.String("line", "hello from netd", "the line served")
	fetch      = flag.String("fetch", "", "overlay host:port to read a line from, then print")
	netsockDev = flag.String("netsock", "/dev/netsock", "the kernel's socket device to serve (\"\": none)")
)

func logf(format string, a ...any) {
	fmt.Printf("netd: "+format+"\n", a...)
}

func fatal(format string, a ...any) {
	logf("error: "+format, a...)
	os.Exit(1)
}

// loadConfig sets each flag the command line did not from the file,
// if there is one.
func loadConfig() {
	f, err := os.Open(*configPath)
	if err != nil {
		if os.IsNotExist(err) {
			return
		}
		fatal("%v", err)
	}
	defer f.Close()
	set := map[string]bool{}
	flag.Visit(func(f *flag.Flag) { set[f.Name] = true })
	sc := bufio.NewScanner(f)
	for n := 1; sc.Scan(); n++ {
		t := strings.TrimSpace(sc.Text())
		if t == "" || strings.HasPrefix(t, "#") {
			continue
		}
		name, value, _ := strings.Cut(t, " ")
		if name == "config" || flag.Lookup(name) == nil {
			fatal("%s:%d: no flag %q", *configPath, n, name)
		}
		if !set[name] {
			if err := flag.Set(name, strings.TrimSpace(value)); err != nil {
				fatal("%s:%d: %v", *configPath, n, err)
			}
		}
	}
	if err := sc.Err(); err != nil {
		fatal("%s: %v", *configPath, err)
	}
}

func main() {
	flag.Parse()
	loadConfig()
	// Certificates are checked against the clock (doc/netd.md).
	logf("time %s", time.Now().UTC().Format(time.RFC3339))

	fixDNS, err := parseServers(*dnsFlag)
	if err != nil {
		fatal("-dns: %v", err)
	}
	outer, err := newOuter(*dev)
	if err != nil {
		fatal("%v", err)
	}
	res := &outerResolver{o: outer, fix: fixDNS}
	res.install()
	if *dev != "none" {
		gw := startAddress(outer, res)
		if len(fixDNS) > 0 {
			logf("dns: servers %v (given)", fixDNS)
		} else {
			logf("dns: servers %v (the lease's)", res.servers())
		}
		if gw.IsValid() {
			pingGateway(outer.Stack, gw)
		}
	}
	if *dnsServe != "" {
		if err := serveDNS(outer, res, *dnsServe); err != nil {
			fatal("dns: %v", err)
		}
	}
	if *loopEcho != 0 {
		// t_udp needs a peer before the kernel can open client sockets.
		if *loopEcho > 65535 {
			fatal("invalid loopback port %d", *loopEcho)
		}
		addr := tcpip.FullAddress{NIC: loopNIC, Addr: tcpip.AddrFrom4([4]byte{127, 0, 0, 1}), Port: uint16(*loopEcho)}
		l, err := gonet.ListenTCP(outer.Stack, addr, ipv4.ProtocolNumber)
		if err != nil {
			fatal("loopback echo: %v", err)
		}
		go func() {
			defer l.Close()
			c, err := l.Accept()
			if err != nil {
				return
			}
			defer c.Close()
			io.Copy(c, c)
		}()
	}
	if *nebulaPath == "none" {
		startNetsock(outer, nil, nil)
		select {}
	}

	var cfg config.C
	if err := cfg.Load(*nebulaPath); err != nil {
		fatal("nebula config: %v", err)
	}
	resolveStaticHosts(&cfg)
	l := logging.NewLogger(os.Stdout)
	control, err := nebula.MainWithListener(&cfg, false, "netd", l, overlay.NewUserDeviceFromConfig, listenerFactory(outer.Stack))
	if err != nil {
		fatal("nebula: %v", err)
	}
	svc, err := service.New(control)
	if err != nil {
		fatal("nebula service: %v", err)
	}
	logf("nebula up")

	startNetsock(outer, control, svc)
	if *servePort != 0 {
		go serveLine(svc, *servePort, *line)
	}
	if *fetch != "" {
		go fetchLine(svc, *fetch)
	}
	if err := svc.Wait(); err != nil {
		fatal("nebula stopped: %v", err)
	}
	logf("nebula stopped")
}

// startNetsock serves the kernel's sockets (netsock.go) once both
// networks are up, so the overlay's network is known to the rule
// (route.go) before the first connect; with no Nebula (svc nil) the
// underlay alone. Without the device (the reference kernel, or a
// kernel before n2b) netd runs on without it.
func startNetsock(o *outerNet, control *nebula.Control, svc *service.Service) {
	if *netsockDev == "" {
		return
	}
	nets := &networks{under: o.Stack}
	if svc != nil {
		nets.over = svc.Stack()
		for _, p := range control.Device().Networks() {
			if p.Addr().Is4() {
				nets.overNet = p
				break
			}
		}
	}
	dev, err := openNetsock(*netsockDev)
	if err != nil {
		logf("netsock: %v; no sockets served", err)
		return
	}
	logf("netsock: serving %s, overlay %v", *netsockDev, nets.overNet)
	go func() {
		err := newServer(dev, nets, logf).serve()
		logf("netsock: stopped: %v", err)
	}()
}

// startAddress gives the outer stack its address: -addr and -gw if
// given, else a DHCP lease, waited for, kept by a goroutine for the
// daemon's life (dhcp.go). It returns the gateway.
func startAddress(o *outerNet, res *outerResolver) netip.Addr {
	if *addrFlag != "" {
		prefix, err := netip.ParsePrefix(*addrFlag)
		if err != nil || !prefix.Addr().Is4() {
			fatal("-addr %q: want an IPv4 prefix", *addrFlag)
		}
		var gw netip.Addr
		if *gwFlag != "" {
			if gw, err = netip.ParseAddr(*gwFlag); err != nil || !gw.Is4() {
				fatal("-gw %q: want an IPv4 address", *gwFlag)
			}
		}
		if err := o.setAddr(prefix, gw); err != nil {
			fatal("%v", err)
		}
		return gw
	}
	if *gwFlag != "" {
		fatal("-gw without -addr: the gateway is the lease's")
	}
	if err := o.setAddr(netip.Prefix{}, netip.Addr{}); err != nil {
		fatal("%v", err)
	}
	conn, err := o.dhcpConn()
	if err != nil {
		fatal("%v", err)
	}
	c := &dhcpClient{
		conn:     conn,
		mac:      [6]byte([]byte(o.mac)),
		maxLease: *maxLease,
		retry:    4 * time.Second,
		logf:     logf,
		apply: func(l *lease) {
			var err error
			if l == nil {
				err = o.setAddr(netip.Prefix{}, netip.Addr{})
				res.setLease(nil)
			} else {
				err = o.setAddr(l.addr, l.router)
				res.setLease(l.dns)
			}
			if err != nil {
				logf("dhcp: %v", err)
			}
		},
	}
	logf("dhcp: discover on %s", o.dev)
	first := make(chan *lease, 1)
	go c.run(first)
	return (<-first).router
}

// resolveStaticHosts looks up, through the outer stack, the names in
// Nebula's static_host_map and prints what they are; Nebula looks
// them up again itself (and every static_map.cadence), by the same
// net.DefaultResolver. An address there is passed over.
func resolveStaticHosts(cfg *config.C) {
	for vpn, v := range cfg.GetMap("static_host_map", map[string]any{}) {
		list, _ := v.([]any)
		for _, e := range list {
			hp, _ := e.(string)
			host, _, err := net.SplitHostPort(hp)
			if err != nil {
				continue
			}
			if _, err := netip.ParseAddr(host); err == nil {
				continue
			}
			ctx, cancel := context.WithTimeout(context.Background(), 15*time.Second)
			addrs, err := net.DefaultResolver.LookupNetIP(ctx, "ip4", host)
			cancel()
			if err != nil {
				logf("dns: %s (static host %v): %v", host, vpn, err)
				continue
			}
			logf("dns: resolved %s (static host %v): %v", host, vpn, addrs)
		}
	}
}

// serveLine answers each overlay connection to port with the line.
func serveLine(svc *service.Service, port int, text string) {
	ln, err := svc.Listen("tcp", fmt.Sprintf(":%d", port))
	if err != nil {
		fatal("listen on overlay port %d: %v", port, err)
	}
	logf("serving a line on overlay tcp port %d", port)
	for {
		c, err := ln.Accept()
		if err != nil {
			logf("accept: %v", err)
			return
		}
		go func() {
			defer c.Close()
			if _, err := fmt.Fprintf(c, "%s\n", text); err != nil {
				logf("serve %s: %v", c.RemoteAddr(), err)
				return
			}
			logf("served a line to %s", c.RemoteAddr())
		}()
	}
}

// fetchLine dials the peer over the overlay until a line comes back
// or a minute has gone (the first dial waits on the handshake).
func fetchLine(svc *service.Service, at string) {
	deadline := time.Now().Add(time.Minute)
	for {
		got, err := readLine(svc, at)
		if err == nil {
			logf("fetched %q from %s", got, at)
			return
		}
		if time.Now().After(deadline) {
			logf("fetch %s: %v", at, err)
			return
		}
		time.Sleep(time.Second)
	}
}

func readLine(svc *service.Service, at string) (string, error) {
	ctx, cancel := context.WithTimeout(context.Background(), 10*time.Second)
	defer cancel()
	c, err := svc.DialContext(ctx, "tcp", at)
	if err != nil {
		return "", err
	}
	defer c.Close()
	c.SetReadDeadline(time.Now().Add(10 * time.Second))
	s, err := bufio.NewReader(c).ReadString('\n')
	if err != nil {
		return "", err
	}
	return strings.TrimSuffix(s, "\n"), nil
}
