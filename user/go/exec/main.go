// Copyright 2026 Pebblebed Management Company, LLC.

// Probe of PLAN.md's w1: os/exec runs a child and waits for it. The
// runtime's wait is wait4 with a rusage (waitid and pidfd_open answer
// ENOSYS here, and Go falls back to wait4), which this kernel refused
// with EINVAL before w1, leaving the child a zombie. Run as init
// (-append init=/bin/goexec on this kernel, rdinit=/bin/goexec on the
// reference one): the program is its own child, by its path in the
// image. One "t: " line per fact; it ends by sleeping, so
// neither kernel has an init exit to react to.
package main

import (
	"errors"
	"fmt"
	"os"
	"os/exec"
	"syscall"
	"time"
)

const self = "/bin/goexec"

func main() {
	if len(os.Args) > 1 {
		switch os.Args[1] {
		case "child":
			os.Stdout.WriteString("child says hi\n")
			os.Exit(0)
		case "fail":
			os.Exit(3)
		case "hang":
			time.Sleep(time.Hour)
		}
	}

	out, err := exec.Command(self, "child").Output()
	fmt.Printf("t: go exec output: %q err %v\n", out, err)

	cmd := exec.Command(self, "fail")
	err = cmd.Run()
	var ee *exec.ExitError
	code := -1
	if errors.As(err, &ee) {
		code = ee.ExitCode()
	}
	fmt.Printf("t: go exec exit code: %d\n", code)
	if cmd.ProcessState != nil {
		_, ok := cmd.ProcessState.SysUsage().(*syscall.Rusage)
		fmt.Printf("t: go exec rusage: %v\n", ok)
	} else {
		fmt.Printf("t: go exec rusage: no process state\n")
	}

	cmd = exec.Command(self, "hang")
	err = cmd.Start()
	if err == nil {
		cmd.Process.Kill()
		err = cmd.Wait()
	}
	sig := "none"
	if cmd.ProcessState != nil {
		if ws, ok := cmd.ProcessState.Sys().(syscall.WaitStatus); ok && ws.Signaled() {
			sig = ws.Signal().String()
		}
	}
	fmt.Printf("t: go exec killed: %s\n", sig)

	// No zombie is left: a wait for any child finds none.
	_, werr := syscall.Wait4(-1, nil, syscall.WNOHANG, nil)
	fmt.Printf("t: go exec no child left: %v\n", werr == syscall.ECHILD)

	fmt.Printf("t: done\n")
	for {
		time.Sleep(time.Hour)
	}
}
