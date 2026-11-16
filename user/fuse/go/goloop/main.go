// Copyright 2026 Pebblebed Management Company, LLC.
//
// goloop: a loopback filesystem on go-fuse (hanwen/go-fuse/v2
// v2.12.1, fs.NewLoopbackRoot, as its example/loopback), mounted by
// mount(2) as root with no fusermount helper; -minimal refuses every
// INIT capability (no passthrough, no READDIRPLUS), so every read and
// write reaches the daemon as a request. PLAN.md, u1a;
// doc/fuse-survey.md. Not in the gate.
//   goloop [-debug] [-minimal] MOUNTPOINT ORIGINAL
package main

import (
	"flag"
	"log"

	"github.com/hanwen/go-fuse/v2/fs"
)

func main() {
	debug := flag.Bool("debug", false, "print each request and reply")
	minimal := flag.Bool("minimal", false, "take no INIT capability")
	flag.Parse()
	if flag.NArg() != 2 {
		log.Fatal("usage: goloop [-debug] [-minimal] MOUNTPOINT ORIGINAL")
	}
	root, err := fs.NewLoopbackRoot(flag.Arg(1))
	if err != nil {
		log.Fatal(err)
	}
	opts := &fs.Options{}
	opts.Debug = *debug
	opts.DirectMountStrict = true
	opts.FsName = flag.Arg(1)
	opts.Name = "loopback"
	if *minimal {
		opts.DisabledCapabilities = ^uint64(0)
	}
	server, err := fs.Mount(flag.Arg(0), root, opts)
	if err != nil {
		log.Fatalf("mount: %v", err)
	}
	server.Wait()
}
