// Copyright 2026 Pebblebed Management Company, LLC.

// t_gohello: the Go runtime's start in the differential tests
// (test/diff, PLAN.md's n1f). Built static with cgo off by
// user/Makefile and run as init on both kernels; every "t: " line is
// a function of the program alone, never of timing, addresses or the
// scheduler's order, so the two kernels print the same lines.
//
// Run as init it starts, reports the CPUs and GOMAXPROCS, allocates
// at several sizes, exercises a map and a slice, prints its argv and
// two environment variables (the kernels give init argv {path} and
// HOME=/, TERM=linux), then forks and execs itself as a child with
// arguments and an environment of its own, which prints them and
// exits with code 7, and reports the code. As pid 1 it then sleeps
// for ever (an init that exits panics the reference kernel).
package main

import (
	"fmt"
	"os"
	"runtime"
	"sort"
	"strings"
	"syscall"
	"time"
)

func child() {
	fmt.Printf("t: child args %d %q\n", len(os.Args), strings.Join(os.Args[1:], "|"))
	fmt.Printf("t: child env %q %q\n", os.Getenv("T_GOHELLO"), os.Getenv("HOME"))
	os.Exit(7)
}

// allocs fills buffers of several sizes, small objects to a large
// span, with a pattern and returns the sum of every byte read back.
func allocs() (int, uint64) {
	sizes := []int{1, 8, 100, 4096, 65536, 1 << 20, 8 << 20}
	var bufs [][]byte
	var sum uint64
	for _, n := range sizes {
		b := make([]byte, n)
		for i := range b {
			b[i] = byte(i*7 + n)
		}
		bufs = append(bufs, b)
	}
	for _, b := range bufs {
		for _, v := range b {
			sum += uint64(v)
		}
	}
	return len(bufs), sum
}

func main() {
	if len(os.Args) > 1 && os.Args[1] == "child" {
		child()
	}
	fmt.Println("t: gohello started")
	fmt.Println("t: NumCPU", runtime.NumCPU())
	fmt.Println("t: GOMAXPROCS", runtime.GOMAXPROCS(0))

	n, sum := allocs()
	fmt.Println("t: allocations", n, "sum", sum)

	m := make(map[int]int)
	for i := 0; i < 10000; i++ {
		m[i] = i * i
	}
	for i := 0; i < 10000; i += 2 {
		delete(m, i)
	}
	var msum int
	for k, v := range m { // a sum: the same in any iteration order
		msum += k + v%1000
	}
	fmt.Println("t: map len", len(m), "sum", msum)

	var s []int
	for i := 0; i < 100000; i++ {
		s = append(s, (i*7919)%100003)
	}
	sort.Ints(s)
	fmt.Println("t: slice len", len(s), "first", s[0], "last", s[len(s)-1], "sorted", sort.IntsAreSorted(s))

	fmt.Printf("t: args %d %q\n", len(os.Args), os.Args[0])
	fmt.Printf("t: env HOME=%q TERM=%q\n", os.Getenv("HOME"), os.Getenv("TERM"))

	// Not os/exec: its Wait passes wait4 a rusage, which this kernel
	// answers EINVAL where Linux fills it (PLAN.md, n1f's finding:
	// wait4 with a non-NULL rusage). The same child is started and
	// reaped here by syscall.ForkExec and wait4 with no rusage.
	pid, err := syscall.ForkExec(os.Args[0], []string{os.Args[0], "child", "one", "two words"},
		&syscall.ProcAttr{Env: []string{"T_GOHELLO=42", "HOME=/nowhere"}, Files: []uintptr{0, 1, 2}})
	code := -1
	if err != nil {
		fmt.Println("t: fork and exec failed:", err)
	} else {
		var ws syscall.WaitStatus
		got, err := syscall.Wait4(pid, &ws, 0, nil)
		switch {
		case err != nil:
			fmt.Println("t: wait4 failed:", err)
		case got != pid || !ws.Exited():
			fmt.Println("t: wait4 gave another child or no exit")
		default:
			code = ws.ExitStatus()
		}
	}
	fmt.Println("t: child exit code", code)

	fmt.Println("t: gohello done")
	if os.Getpid() != 1 {
		return
	}
	for {
		time.Sleep(time.Hour)
	}
}
