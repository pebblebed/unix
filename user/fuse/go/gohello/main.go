// Copyright 2026 Pebblebed Management Company, LLC.
//
// gohello: go-fuse's example/hello (hanwen/go-fuse/v2 v2.12.1), one
// file named "file.txt" in the root, with a -direct flag that
// mounts by mount(2) as root with no fusermount helper (the
// library's DirectMountStrict), and -minimal, which refuses every
// capability the kernel offers in INIT (as a kernel offering none
// would). PLAN.md, u1a; doc/fuse-survey.md.
// The gate also serves an optional executable.
package main

import (
	"context"
	"flag"
	"log"
	"os"
	"syscall"

	"github.com/hanwen/go-fuse/v2/fs"
	"github.com/hanwen/go-fuse/v2/fuse"
)

type root struct {
	fs.Inode
	image []byte
}

func (r *root) OnAdd(ctx context.Context) {
	ch := r.NewPersistentInode(ctx, &fs.MemRegularFile{
		Data: []byte("file.txt"),
		Attr: fuse.Attr{Mode: 0644},
	}, fs.StableAttr{Ino: 2})
	r.AddChild("file.txt", ch, false)
	if r.image != nil {
		exe := r.NewPersistentInode(ctx, &fs.MemRegularFile{
			Data: r.image,
			Attr: fuse.Attr{Mode: 0755},
		}, fs.StableAttr{Ino: 3})
		r.AddChild("hello", exe, false)
	}
}

func (r *root) Getattr(ctx context.Context, fh fs.FileHandle, out *fuse.AttrOut) syscall.Errno {
	out.Mode = 0755
	return 0
}

// The bridge moves the child after a successful return.
func (r *root) Rename(ctx context.Context, name string, parent fs.InodeEmbedder, dest string, flags uint32) syscall.Errno {
	const noReplace uint32 = 1
	if flags&^noReplace != 0 {
		return syscall.EINVAL
	}
	if parent != r {
		return syscall.EXDEV
	}
	if r.GetChild(name) == nil {
		return syscall.ENOENT
	}
	if flags == noReplace && r.GetChild(dest) != nil {
		return syscall.EEXIST
	}
	return 0
}

var _ = (fs.NodeRenamer)((*root)(nil))
var _ = (fs.NodeGetattrer)((*root)(nil))
var _ = (fs.NodeOnAdder)((*root)(nil))

func main() {
	debug := flag.Bool("debug", false, "print each request and reply")
	direct := flag.Bool("direct", false, "mount(2) directly, no fusermount")
	minimal := flag.Bool("minimal", false, "take no INIT capability")
	image := flag.String("image", "", "serve this executable as hello")
	readyFD := flag.Int("ready-fd", -1, "write R to this descriptor after mounting")
	flag.Parse()
	if flag.NArg() != 1 {
		log.Fatal("usage: gohello [-debug] [-direct] MOUNTPOINT")
	}
	opts := &fs.Options{}
	opts.Debug = *debug
	opts.SingleThreaded = true // Keep Rename and the bridge move together.
	opts.DirectMountStrict = *direct
	if *minimal {
		opts.DisabledCapabilities = ^uint64(0)
	}
	r := &root{}
	if *image != "" {
		data, err := os.ReadFile(*image)
		if err != nil {
			log.Fatal(err)
		}
		r.image = data
	}
	server, err := fs.Mount(flag.Arg(0), r, opts)
	if err != nil {
		log.Fatalf("mount: %v", err)
	}
	if *readyFD >= 0 {
		ready := os.NewFile(uintptr(*readyFD), "ready")
		if _, err := ready.WriteString("R"); err != nil {
			log.Fatal(err)
		}
		ready.Close()
	}
	server.Wait()
}
