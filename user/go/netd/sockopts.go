// Copyright 2026 Pebblebed Management Company, LLC.

package main

import (
	"encoding/binary"
	"syscall"
	"time"

	"gvisor.dev/gvisor/pkg/tcpip"
	"gvisor.dev/gvisor/pkg/tcpip/transport/tcp"
)

const soReuseport = 15 // absent from syscall on linux/amd64

// A socket may have no endpoint yet, or change stacks after a bind.
// Keep the effective values under so.mu and replay them on creation.
type socketOptions struct {
	nodelay, keepalive, reuseport bool
	idle, interval, count         uint32
	sndbuf, rcvbuf                uint32 // zero leaves autotuning enabled
	linger                        tcpip.LingerOption
	rcvtimeo, sndtimeo            [16]byte
}

func (o *socketOptions) apply(ep tcpip.Endpoint, stream bool) tcpip.Error {
	s := ep.SocketOptions()
	s.SetReusePort(o.reuseport)
	s.SetLinger(o.linger)
	if o.sndbuf != 0 {
		s.SetSendBufferSize(int64(o.sndbuf), true)
	}
	if o.rcvbuf != 0 {
		s.SetReceiveBufferSize(int64(o.rcvbuf), true)
	}
	if stream {
		s.SetDelayOption(!o.nodelay)
		for _, opt := range []uint32{syscall.TCP_KEEPIDLE, syscall.TCP_KEEPINTVL, syscall.TCP_KEEPCNT} {
			if e := o.applyKeepalive(ep, opt); e != nil {
				return e
			}
		}
	}
	s.SetKeepAlive(o.keepalive)
	return nil
}

func (o *socketOptions) applyKeepalive(ep tcpip.Endpoint, opt uint32) tcpip.Error {
	switch opt {
	case syscall.TCP_KEEPIDLE:
		d := tcpip.KeepaliveIdleOption(time.Duration(o.idle) * time.Second)
		return ep.SetSockOpt(&d)
	case syscall.TCP_KEEPINTVL:
		d := tcpip.KeepaliveIntervalOption(time.Duration(o.interval) * time.Second)
		return ep.SetSockOpt(&d)
	default:
		return ep.SetSockOptInt(tcpip.KeepaliveCountOption, int(o.count))
	}
}

func (so *sock) optionSize(level, opt uint32) uint32 {
	if so.srv.minor < 2 {
		return 0
	}
	if level == ipprotoTCP && so.typ == sockStream {
		switch opt {
		case syscall.TCP_NODELAY, syscall.TCP_KEEPIDLE, syscall.TCP_KEEPINTVL, syscall.TCP_KEEPCNT:
			return 4
		}
	}
	if level == solSocket {
		switch opt {
		case syscall.SO_KEEPALIVE, soReuseport, syscall.SO_SNDBUF, syscall.SO_RCVBUF:
			return 4
		case syscall.SO_LINGER:
			return 8
		case syscall.SO_RCVTIMEO, syscall.SO_SNDTIMEO:
			return 16
		}
	}
	return 0
}

func (so *sock) setOption(level, opt uint32, b []byte) syscall.Errno {
	size := so.optionSize(level, opt)
	if size == 0 {
		return syscall.ENOPROTOOPT
	}
	if len(b) != int(size) {
		return syscall.EINVAL
	}
	le := binary.LittleEndian
	v := le.Uint32(b)
	o := so.opts
	var s *tcpip.SocketOptions
	if so.ep != nil {
		s = so.ep.SocketOptions()
	}
	if level == ipprotoTCP {
		switch opt {
		case syscall.TCP_NODELAY:
			o.nodelay = v != 0
			if s != nil {
				s.SetDelayOption(!o.nodelay)
			}
		default:
			if v == 0 || v > 32767 || opt == syscall.TCP_KEEPCNT && v > 127 {
				return syscall.EINVAL
			}
			switch opt {
			case syscall.TCP_KEEPIDLE:
				o.idle = v
			case syscall.TCP_KEEPINTVL:
				o.interval = v
			case syscall.TCP_KEEPCNT:
				o.count = v
			}
			if s != nil {
				if e := o.applyKeepalive(so.ep, opt); e != nil {
					return errnoOf(e)
				}
			}
		}
	} else {
		switch opt {
		case syscall.SO_KEEPALIVE:
			o.keepalive = v != 0
			if s != nil {
				s.SetKeepAlive(o.keepalive)
			}
		case soReuseport:
			o.reuseport = v != 0
			if s != nil {
				s.SetReusePort(o.reuseport)
			}
		case syscall.SO_SNDBUF, syscall.SO_RCVBUF:
			// Linux caps the unsigned request before doubling it.
			v = 2 * min(v, 212992)
			if opt == syscall.SO_SNDBUF {
				o.sndbuf = max(v, 4608)
				if s != nil {
					s.SetSendBufferSize(int64(o.sndbuf), true)
				}
			} else {
				o.rcvbuf = max(v, 2304)
				if s != nil {
					s.SetReceiveBufferSize(int64(o.rcvbuf), true)
				}
			}
		case syscall.SO_LINGER:
			o.linger = tcpip.LingerOption{Enabled: v != 0, Timeout: time.Duration(le.Uint32(b[4:])) * time.Second}
			if s != nil {
				s.SetLinger(o.linger)
			}
		case syscall.SO_RCVTIMEO, syscall.SO_SNDTIMEO:
			if le.Uint64(b[8:]) >= 1000000 {
				return syscall.EDOM
			}
			tv := [16]byte(b)
			if int64(le.Uint64(b)) < 0 {
				tv = [16]byte{}
			}
			if opt == syscall.SO_RCVTIMEO {
				o.rcvtimeo = tv
			} else {
				o.sndtimeo = tv
			}
		}
	}
	so.opts = o
	return 0
}

func (so *sock) getOption(level, opt, n uint32) ([]byte, syscall.Errno) {
	if n == 0 || n != so.optionSize(level, opt) {
		return nil, syscall.ENOPROTOOPT
	}
	o := &so.opts
	b := make([]byte, n)
	var v uint32
	if level == ipprotoTCP {
		switch opt {
		case syscall.TCP_NODELAY:
			v = b2u(o.nodelay)
		case syscall.TCP_KEEPIDLE:
			v = o.idle
		case syscall.TCP_KEEPINTVL:
			v = o.interval
		case syscall.TCP_KEEPCNT:
			v = o.count
		}
	} else {
		switch opt {
		case syscall.SO_KEEPALIVE:
			v = b2u(o.keepalive)
		case soReuseport:
			v = b2u(o.reuseport)
		case syscall.SO_SNDBUF:
			v = o.sndbuf
			if so.ep != nil {
				v = uint32(so.ep.SocketOptions().GetSendBufferSize())
			}
		case syscall.SO_RCVBUF:
			v = o.rcvbuf
			if so.ep != nil {
				v = uint32(so.ep.SocketOptions().GetReceiveBufferSize())
			}
		case syscall.SO_LINGER:
			v = b2u(o.linger.Enabled)
			binary.LittleEndian.PutUint32(b[4:], uint32(o.linger.Timeout/time.Second))
		case syscall.SO_RCVTIMEO:
			return o.rcvtimeo[:], 0
		case syscall.SO_SNDTIMEO:
			return o.sndtimeo[:], 0
		}
		if v == 0 && (opt == syscall.SO_RCVBUF || opt == syscall.SO_SNDBUF) {
			v = tcpBufFirst
			if so.typ == sockDgram {
				v = 212992
			}
		}
	}
	binary.LittleEndian.PutUint32(b, v)
	return b, 0
}

func defaultOptions() socketOptions {
	return socketOptions{idle: uint32(tcp.DefaultKeepaliveIdle / time.Second), interval: uint32(tcp.DefaultKeepaliveInterval / time.Second), count: tcp.DefaultKeepaliveCount}
}
