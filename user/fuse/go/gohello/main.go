// Copyright 2026 Pebblebed Management Company, LLC.
//
// gohello: go-fuse's example/hello (hanwen/go-fuse/v2 v2.12.1), one
// read-only file "file.txt" in the root, with a -direct flag that
// mounts by mount(2) as root with no fusermount helper (the
// library's DirectMountStrict), and -minimal, which refuses every
// capability the kernel offers in INIT (as a kernel offering none
// would). PLAN.md, u1a; doc/fuse-survey.md.
// Not in the gate.
package main

import (
	"context"
	"flag"
	"log"
	"syscall"

	"github.com/hanwen/go-fuse/v2/fs"
	"github.com/hanwen/go-fuse/v2/fuse"
)

type root struct {
	fs.Inode
}

func (r *root) OnAdd(ctx context.Context) {
	ch := r.NewPersistentInode(ctx, &fs.MemRegularFile{
		Data: []byte("file.txt"),
		Attr: fuse.Attr{Mode: 0644},
	}, fs.StableAttr{Ino: 2})
	r.AddChild("file.txt", ch, false)
}

func (r *root) Getattr(ctx context.Context, fh fs.FileHandle, out *fuse.AttrOut) syscall.Errno {
	out.Mode = 0755
	return 0
}

var _ = (fs.NodeGetattrer)((*root)(nil))
var _ = (fs.NodeOnAdder)((*root)(nil))

func main() {
	debug := flag.Bool("debug", false, "print each request and reply")
	direct := flag.Bool("direct", false, "mount(2) directly, no fusermount")
	minimal := flag.Bool("minimal", false, "take no INIT capability")
	flag.Parse()
	if flag.NArg() != 1 {
		log.Fatal("usage: gohello [-debug] [-direct] MOUNTPOINT")
	}
	opts := &fs.Options{}
	opts.Debug = *debug
	opts.DirectMountStrict = *direct
	if *minimal {
		opts.DisabledCapabilities = ^uint64(0)
	}
	server, err := fs.Mount(flag.Arg(0), &root{}, opts)
	if err != nil {
		log.Fatalf("mount: %v", err)
	}
	server.Wait()
}
