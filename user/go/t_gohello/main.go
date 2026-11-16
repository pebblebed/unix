// Copyright 2026 Pebblebed Management Company, LLC.

// t_gohello: the Go runtime's start in the differential tests
// (test/diff, PLAN.md's n1f). Built static with cgo off by
// user/Makefile and run as init on both kernels; every "t: " line is
// a function of the program alone, never of timing, addresses or the
// scheduler's order, so the two kernels print the same lines.
//
// Run as init it starts, reports the CPUs and GOMAXPROCS, prints its
// argv and two environment variables (the kernels give init argv
// {path} and HOME=/, TERM=linux), then runs itself by os/exec as a
// child with arguments and an environment of its own, which prints
// them and exits with code 7, and reports the code and that the
// child's user and system times are not negative; takes a child's
// output through a pipe; kills a child and reports its ProcessState.
// Then it allocates at several sizes and exercises a map and a
// slice. As pid 1 it then sleeps for ever (an init that exits panics
// the reference kernel).
package main

import (
	"errors"
	"fmt"
	"os"
	"os/exec"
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
	if len(os.Args) > 1 {
		switch os.Args[1] {
		case "child":
			child()
		case "say":
			os.Stdout.WriteString("child says hi\n")
			os.Exit(0)
		case "hang":
			for {
				time.Sleep(time.Hour)
			}
		}
	}
	fmt.Println("t: gohello started")
	fmt.Println("t: NumCPU", runtime.NumCPU())
	fmt.Println("t: GOMAXPROCS", runtime.GOMAXPROCS(0))

	fmt.Printf("t: args %d %q\n", len(os.Args), os.Args[0])
	fmt.Printf("t: env HOME=%q TERM=%q\n", os.Getenv("HOME"), os.Getenv("TERM"))

	// The children by os/exec (wait4 with a rusage underneath;
	// PLAN.md, n1f2), before the allocations below: this kernel backs
	// every mapping with frames at once (the runtime's 32 MB arena
	// index among them) and DONTNEED frees none, so a parent whose
	// heap has grown and a child of it come near -m 128M's frames,
	// and running out panics the kernel (PLAN.md, n1f2's finding).
	// The child: Run, and the code from the ExitError.
	cmd := exec.Command(os.Args[0], "child", "one", "two words")
	cmd.Env = []string{"T_GOHELLO=42", "HOME=/nowhere"}
	cmd.Stdout = os.Stdout
	code := -1
	var ee *exec.ExitError
	if err := cmd.Run(); errors.As(err, &ee) {
		code = ee.ExitCode()
	} else {
		fmt.Println("t: run gave no exit error:", err)
	}
	fmt.Println("t: child exit code", code)
	if ps := cmd.ProcessState; ps != nil {
		fmt.Println("t: child times non-negative",
			ps.UserTime() >= 0 && ps.SystemTime() >= 0)
	}

	// Output: the child's standard output through a pipe.
	out, err := exec.Command(os.Args[0], "say").Output()
	fmt.Printf("t: child output %q err %v\n", out, err)

	// A child killed by SIGKILL: what ProcessState reports. The
	// signal is the same whether it lands before or after the exec.
	cmd = exec.Command(os.Args[0], "hang")
	if err := cmd.Start(); err != nil {
		fmt.Println("t: start failed:", err)
	} else {
		cmd.Process.Kill()
		cmd.Wait()
		ps := cmd.ProcessState
		ws := ps.Sys().(syscall.WaitStatus)
		fmt.Println("t: killed child", ps.String(), "exited", ps.Exited(),
			"code", ps.ExitCode(), "signaled", ws.Signaled(), "signal", int(ws.Signal()))
	}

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

	fmt.Println("t: gohello done")
	if os.Getpid() != 1 {
		return
	}
	for {
		time.Sleep(time.Hour)
	}
}
