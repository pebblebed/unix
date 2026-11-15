// Copyright 2026 Pebblebed Management Company, LLC.

// Probe (a) of PLAN.md's n1a (doc/net-survey.md): the smallest Go
// program, built static for linux/amd64 with cgo off, to measure what
// the runtime alone asks of a kernel.
package main

import "os"

func main() {
	os.Stdout.WriteString("t: hello from go\n")
}
