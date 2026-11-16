// Copyright 2026 Pebblebed Management Company, LLC.

// The reference kernel's init for the netd judge (test/netd/run.sh
// -linux): loads the modules of the virtio-net driver and of AF_PACKET
// from /lib (refmods.py put them there), waits for eth0, and runs
// /bin/netd on an AF_PACKET socket bound to it, which stands in for
// /dev/net0 there. eth0 is brought up with no address, so the
// reference kernel's own stack does not answer for netd's.
package main

import (
	"fmt"
	"net"
	"os"
	"syscall"
	"time"
	"unsafe"
)

var modules = []string{"failover.ko", "net_failover.ko", "virtio_net.ko", "af_packet.ko"}

const sysFinitModule = 313 // x86-64; the syscall package has no name for it

func main() {
	for _, m := range modules {
		fd, err := syscall.Open("/lib/"+m, syscall.O_RDONLY|syscall.O_CLOEXEC, 0)
		if err != nil {
			fail("open %s: %v", m, err)
		}
		empty, _ := syscall.BytePtrFromString("")
		_, _, e := syscall.Syscall(sysFinitModule, uintptr(fd), uintptr(unsafe.Pointer(empty)), 0)
		if e != 0 && e != syscall.EEXIST {
			fail("finit_module %s: %v", m, e)
		}
		syscall.Close(fd)
	}
	for i := 0; ; i++ {
		if _, err := net.InterfaceByName("eth0"); err == nil {
			break
		} else if i == 50 {
			fail("no eth0: %v", err)
		}
		time.Sleep(100 * time.Millisecond)
	}
	fmt.Println("refinit: eth0 is there")
	err := syscall.Exec("/bin/netd", []string{"netd", "-dev", "packet:eth0"}, os.Environ())
	fail("exec /bin/netd: %v", err)
}

func fail(format string, a ...any) {
	fmt.Printf("refinit: "+format+"\n", a...)
	os.Exit(1)
}
