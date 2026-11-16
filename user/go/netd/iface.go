// Copyright 2026 Pebblebed Management Company, LLC.

// An interface of the host kernel's, for the AF_PACKET stand-in
// (outer.go, "packet:IFNAME"): its index and MAC, read by ioctl, and
// set up. Only the reference kernel takes this path.
package main

import (
	"fmt"
	"syscall"
	"unsafe"

	"gvisor.dev/gvisor/pkg/tcpip"
)

type ifInfo struct {
	index int
	mac   tcpip.LinkAddress
}

// ifreq is struct ifreq: the name, then a union of at most 24 bytes.
type ifreq struct {
	name [16]byte
	data [24]byte
}

func ifIoctl(fd int, req uintptr, r *ifreq) error {
	if _, _, e := syscall.Syscall(syscall.SYS_IOCTL, uintptr(fd), req, uintptr(unsafe.Pointer(r))); e != 0 {
		return e
	}
	return nil
}

func netInterface(name string) (ifInfo, error) {
	fd, err := syscall.Socket(syscall.AF_INET, syscall.SOCK_DGRAM, 0)
	if err != nil {
		return ifInfo{}, fmt.Errorf("socket: %w", err)
	}
	defer syscall.Close(fd)
	var r ifreq
	copy(r.name[:], name)
	if err := ifIoctl(fd, syscall.SIOCGIFINDEX, &r); err != nil {
		return ifInfo{}, fmt.Errorf("%s: SIOCGIFINDEX: %w", name, err)
	}
	index := int(*(*int32)(unsafe.Pointer(&r.data[0])))
	if err := ifIoctl(fd, syscall.SIOCGIFHWADDR, &r); err != nil {
		return ifInfo{}, fmt.Errorf("%s: SIOCGIFHWADDR: %w", name, err)
	}
	mac := tcpip.LinkAddress(r.data[2:8]) // after sa_family
	r.data = [24]byte{}
	*(*uint16)(unsafe.Pointer(&r.data[0])) = syscall.IFF_UP | syscall.IFF_RUNNING
	if err := ifIoctl(fd, syscall.SIOCSIFFLAGS, &r); err != nil {
		return ifInfo{}, fmt.Errorf("%s: SIOCSIFFLAGS: %w", name, err)
	}
	return ifInfo{index: index, mac: mac}, nil
}
