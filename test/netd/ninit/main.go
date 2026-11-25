// Copyright 2026 Pebblebed Management Company, LLC.

// ninit: the init of the netd judge's guest (test/netd/run.sh), on
// either kernel. It starts /bin/netd, waits until socket(2) is served
// (this kernel answers EAFNOSUPPORT until netd has answered the
// socket layer's INIT, doc/netsock.md, 2), runs each probe of
// /etc/netd/probes in turn, prints what it wrote and how it exited,
// and then reaps children for good (pid 1 does not exit).
//
// On the reference kernel (modules in /lib, test/netd/refmods.py) it
// first loads the virtio-net driver and AF_PACKET and waits for the
// two NICs: the one with ownMAC is the reference kernel's own, set up
// as QEMU's user network expects (10.0.2.15/24, the default route
// through 10.0.2.2) by busybox's ifconfig and route, for the probes;
// the other is netd's, an AF_PACKET socket standing in for /dev/net0
// and left with no address, so the reference kernel's stack does not
// answer for netd's.
//
// The names (PLAN.md, n2c): the image's /etc/resolv.conf names
// 127.0.0.1 on both kernels. On this kernel netd answers there (its
// forwarder to netd.conf's dns servers); on the reference kernel ninit
// does, forwarding each query whole to the same servers over the
// reference kernel's own stack, so both run the same resolver of the
// judge's (test/netd/dns.py) behind the same address.
//
// A probe is a line "NAME APPLET ARG...", APPLET one of /bin/busybox's
// or a path, a program of its own (/bin/t_resolv).
// Its output is printed a line at a time as "ninit: NAME out| LINE"
// (and err| for its stderr), then "ninit: NAME exit N", so that
// netd's own lines on the console never split one.
package main

import (
	"bufio"
	"bytes"
	"fmt"
	"io"
	"net"
	"os"
	"strings"
	"sync"
	"syscall"
	"time"
	"unsafe"
)

var modules = []string{"failover.ko", "net_failover.ko", "virtio_net.ko", "af_packet.ko"}

const (
	sysFinitModule = 313 // x86-64; the syscall package has no name for it
	ownMAC         = "52:54:00:12:34:99"
	probeTimeout   = 60 * time.Second
	socketWait     = 180 * time.Second
)

var env = []string{"PATH=/bin", "HOME=/"}

func main() {
	netdArgs := []string{"netd"}
	if _, err := os.Stat("/lib/virtio_net.ko"); err == nil {
		own, theirs := reference()
		netdArgs = append(netdArgs, "-dev", "packet:"+theirs)
		for _, c := range [][]string{
			{"ifconfig", "lo", "127.0.0.1", "netmask", "255.0.0.0", "up"},
			{"ifconfig", own, "10.0.2.15", "netmask", "255.255.255.0", "up"},
			{"route", "add", "default", "gw", "10.0.2.2"},
		} {
			run("setup", c)
		}
		forwardDNS()
	}
	if _, err := syscall.ForkExec("/bin/netd", netdArgs, &syscall.ProcAttr{Env: env, Files: []uintptr{0, 1, 2}}); err != nil {
		say("start netd: %v", err)
	}
	waitSockets()
	for _, p := range probes() {
		run(p[0], p[1:])
	}
	say("probes done")
	for {
		var ws syscall.WaitStatus
		pid, err := syscall.Wait4(-1, &ws, 0, nil)
		if err == syscall.ECHILD {
			time.Sleep(time.Hour)
			continue
		}
		if err == nil {
			say("pid %d exited %d", pid, ws.ExitStatus())
		}
	}
}

func say(format string, a ...any) {
	fmt.Printf("ninit: "+format+"\n", a...)
}

// reference loads the modules and answers the two NICs' names.
func reference() (own, theirs string) {
	for _, m := range modules {
		fd, err := syscall.Open("/lib/"+m, syscall.O_RDONLY|syscall.O_CLOEXEC, 0)
		if err != nil {
			say("open %s: %v", m, err)
			continue
		}
		empty, _ := syscall.BytePtrFromString("")
		_, _, e := syscall.Syscall(sysFinitModule, uintptr(fd), uintptr(unsafe.Pointer(empty)), 0)
		if e != 0 && e != syscall.EEXIST {
			say("finit_module %s: %v", m, e)
		}
		syscall.Close(fd)
	}
	for i := 0; ; i++ {
		ifs, _ := net.Interfaces()
		own, theirs = "", ""
		for _, ifi := range ifs {
			switch {
			case ifi.Flags&net.FlagLoopback != 0:
			case ifi.HardwareAddr.String() == ownMAC:
				own = ifi.Name
			default:
				theirs = ifi.Name
			}
		}
		if own != "" && theirs != "" {
			say("the reference kernel's NIC %s, netd's %s", own, theirs)
			return own, theirs
		}
		if i == 100 {
			say("NICs: %v", ifs)
			os.Exit(1)
		}
		time.Sleep(100 * time.Millisecond)
	}
}

// waitSockets waits until an AF_INET stream socket can be made.
func waitSockets() {
	start := time.Now()
	var last error
	for time.Since(start) < socketWait {
		fd, err := syscall.Socket(syscall.AF_INET, syscall.SOCK_STREAM, 0)
		if err == nil {
			syscall.Close(fd)
			say("sockets served after %d s", int(time.Since(start).Seconds()))
			return
		}
		if err != last {
			say("socket: %v", err)
			last = err
		}
		time.Sleep(200 * time.Millisecond)
	}
	say("no sockets after %d s: %v", int(socketWait.Seconds()), last)
}

// forwardDNS answers DNS on the reference kernel's 127.0.0.1:53 by
// forwarding each query to netd.conf's first dns server, as netd does
// on this kernel (user/go/netd/dns.go, serveDNS).
func forwardDNS() {
	server := ""
	if b, err := os.ReadFile("/etc/netd/netd.conf"); err == nil {
		for _, l := range strings.Split(string(b), "\n") {
			if w := strings.Fields(l); len(w) == 2 && w[0] == "dns" {
				server = strings.Split(w[1], ",")[0]
			}
		}
	}
	c, err := net.ListenPacket("udp4", "127.0.0.1:53")
	if err != nil || server == "" {
		say("dns forwarder: %v, server %q", err, server)
		return
	}
	say("dns forwarder: 127.0.0.1:53 to %s", server)
	go func() {
		buf := make([]byte, 4096)
		for {
			n, peer, err := c.ReadFrom(buf)
			if err != nil {
				return
			}
			q := append([]byte(nil), buf[:n]...)
			go func() {
				u, err := net.Dial("udp4", server)
				if err != nil {
					return
				}
				defer u.Close()
				u.SetDeadline(time.Now().Add(3 * time.Second))
				if _, err := u.Write(q); err != nil {
					return
				}
				a := make([]byte, 4096)
				if k, err := u.Read(a); err == nil {
					c.WriteTo(a[:k], peer)
				}
			}()
		}
	}()
}

func probes() [][]string {
	f, err := os.Open("/etc/netd/probes")
	if err != nil {
		say("%v", err)
		return nil
	}
	defer f.Close()
	var out [][]string
	sc := bufio.NewScanner(f)
	for sc.Scan() {
		if w := strings.Fields(sc.Text()); len(w) >= 2 && !strings.HasPrefix(w[0], "#") {
			out = append(out, w)
		}
	}
	return out
}

// run runs a busybox applet (argv[0] names it), or the program a path
// names, and prints its output and status. Go's os/exec waits with a rusage, which this kernel
// refuses (HACKING.md): fork, exec and wait4 are by hand.
func run(name string, argv []string) {
	var po, pe [2]int // the probe's stdout and stderr: [0] read here, [1] its
	if err := syscall.Pipe2(po[:], syscall.O_CLOEXEC); err != nil {
		say("%s: pipe: %v", name, err)
		return
	}
	if err := syscall.Pipe2(pe[:], syscall.O_CLOEXEC); err != nil {
		say("%s: pipe: %v", name, err)
		return
	}
	null, _ := syscall.Open("/dev/null", syscall.O_RDONLY|syscall.O_CLOEXEC, 0)
	bin := "/bin/busybox"
	if strings.HasPrefix(argv[0], "/") {
		bin = argv[0]
	}
	pid, err := syscall.ForkExec(bin, argv, &syscall.ProcAttr{
		Env:   env,
		Files: []uintptr{uintptr(null), uintptr(po[1]), uintptr(pe[1])},
	})
	syscall.Close(null)
	syscall.Close(po[1])
	syscall.Close(pe[1])
	if err != nil {
		syscall.Close(po[0])
		syscall.Close(pe[0])
		say("%s: exec %v: %v", name, argv, err)
		return
	}
	var wg sync.WaitGroup
	var out, errb bytes.Buffer
	for _, p := range []struct {
		fd int
		b  *bytes.Buffer
	}{{po[0], &out}, {pe[0], &errb}} {
		wg.Add(1)
		go func() {
			defer wg.Done()
			f := os.NewFile(uintptr(p.fd), "pipe")
			io.Copy(p.b, f)
			f.Close()
		}()
	}
	timer := time.AfterFunc(probeTimeout, func() { syscall.Kill(pid, syscall.SIGKILL) })
	var ws syscall.WaitStatus
	for {
		if _, err := syscall.Wait4(pid, &ws, 0, nil); err != syscall.EINTR {
			break
		}
	}
	timer.Stop()
	wg.Wait()
	for _, s := range []struct {
		tag string
		b   *bytes.Buffer
	}{{"out", &out}, {"err", &errb}} {
		if s.b.Len() == 0 {
			continue
		}
		for _, l := range strings.SplitAfter(s.b.String(), "\n") {
			if l != "" {
				// A line without its newline is the output's last, unended.
				fmt.Printf("ninit: %s %s| %q\n", name, s.tag, l)
			}
		}
	}
	if ws.Signaled() {
		say("%s killed %v", name, ws.Signal())
	} else {
		say("%s exit %d", name, ws.ExitStatus())
	}
}
