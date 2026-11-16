// Copyright 2026 Pebblebed Management Company, LLC.
//
// tmpgo: the Go probe of PLAN.md's w2a (doc/tmpfs-survey.md). The
// os package's writing calls a Go program makes on /tmp, one step a
// line: CreateTemp, WriteFile, Rename, MkdirAll, RemoveAll.
package main

import (
	"fmt"
	"os"
)

func step(name string, err error) {
	if err != nil {
		fmt.Printf("tmpgo: %s: %v\n", name, err)
		os.Exit(1)
	}
	fmt.Printf("tmpgo: %s ok\n", name)
}

func main() {
	f, err := os.CreateTemp("/tmp", "go-*.txt")
	step("CreateTemp", err)
	_, err = f.WriteString("from CreateTemp\n")
	step("Write", err)
	step("Close", f.Close())
	step("WriteFile", os.WriteFile("/tmp/go-wf.txt", []byte("from WriteFile\n"), 0644))
	step("Rename", os.Rename(f.Name(), "/tmp/go-renamed.txt"))
	step("MkdirAll", os.MkdirAll("/tmp/go-tree/a/b/c", 0755))
	step("WriteFile2", os.WriteFile("/tmp/go-tree/a/b/c/leaf", []byte("x"), 0600))
	step("RemoveAll", os.RemoveAll("/tmp/go-tree"))
	b, err := os.ReadFile("/tmp/go-renamed.txt")
	step("ReadFile", err)
	fmt.Printf("tmpgo: read %q\n", b)
	step("Remove", os.Remove("/tmp/go-renamed.txt"))
}
