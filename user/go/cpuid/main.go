// Copyright 2026 Pebblebed Management Company, LLC.

// Probe of PLAN.md's n1a (doc/net-survey.md): what the CPU QEMU gives
// a guest offers for entropy (RDRAND, RDSEED) and whether the kernel
// has enabled XSAVE (OSXSAVE, and with it AVX), as the Go runtime
// itself reads them.
package main

import (
	"fmt"

	"golang.org/x/sys/cpu"
)

func main() {
	fmt.Println("t: rdrand", cpu.X86.HasRDRAND, "rdseed", cpu.X86.HasRDSEED)
	fmt.Println("t: osxsave", cpu.X86.HasOSXSAVE, "avx", cpu.X86.HasAVX, "avx2", cpu.X86.HasAVX2)
}
