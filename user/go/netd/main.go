// Copyright 2026 Pebblebed Management Company, LLC.

// netd: this system's network (PLAN.md, n1k; doc/netd.md). One Go
// process that owns the frame device and is a Nebula node:
//
//	/dev/net0 -> the outer stack (outer.go: gVisor's netstack, a
//	static address, ARP, ICMP) -> Nebula's outside (udpconn.go: a
//	udp.Conn on that stack's UDP, by the listener factory of
//	nebula.patch) -> Nebula -> its inside (the `service` package:
//	a second netstack, the overlay address)
//
// On the overlay the daemon answers ping (the inner stack's own),
// serves a line on a TCP port, and with -fetch reads a line from a
// peer's port and prints it. Configuration is the flags below, or
// the same names one a line in -config's file ("name value"), the
// command line winning; Nebula's own is a YAML file (-nebula).
package main

import (
	"bufio"
	"context"
	"flag"
	"fmt"
	"net/netip"
	"os"
	"strings"
	"time"

	"github.com/slackhq/nebula"
	"github.com/slackhq/nebula/config"
	"github.com/slackhq/nebula/logging"
	"github.com/slackhq/nebula/overlay"
	"github.com/slackhq/nebula/service"
)

var (
	configPath = flag.String("config", "/etc/netd/netd.conf", "file of `name value` lines setting the flags below")
	dev        = flag.String("dev", "/dev/net0", "the frame device, or packet:IFNAME (an AF_PACKET socket)")
	addrFlag   = flag.String("addr", "10.0.2.15/24", "the outer stack's IPv4 address and prefix")
	gwFlag     = flag.String("gw", "10.0.2.2", "the outer stack's gateway")
	nebulaPath = flag.String("nebula", "/etc/netd/nebula.yml", "Nebula's configuration")
	servePort  = flag.Int("serve", 7000, "overlay TCP port on which to serve -line (0: none)")
	line       = flag.String("line", "hello from netd", "the line served")
	fetch      = flag.String("fetch", "", "overlay host:port to read a line from, then print")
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

	prefix, err := netip.ParsePrefix(*addrFlag)
	if err != nil || !prefix.Addr().Is4() {
		fatal("-addr %q: want an IPv4 prefix", *addrFlag)
	}
	gw, err := netip.ParseAddr(*gwFlag)
	if err != nil || !gw.Is4() {
		fatal("-gw %q: want an IPv4 address", *gwFlag)
	}
	outer, err := newOuter(*dev, prefix, gw)
	if err != nil {
		fatal("%v", err)
	}
	pingGateway(outer, gw)

	var cfg config.C
	if err := cfg.Load(*nebulaPath); err != nil {
		fatal("nebula config: %v", err)
	}
	l := logging.NewLogger(os.Stdout)
	control, err := nebula.MainWithListener(&cfg, false, "netd", l, overlay.NewUserDeviceFromConfig, listenerFactory(outer))
	if err != nil {
		fatal("nebula: %v", err)
	}
	svc, err := service.New(control)
	if err != nil {
		fatal("nebula service: %v", err)
	}
	logf("nebula up")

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
