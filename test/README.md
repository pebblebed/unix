Tests.

test/tmpfs_unlink/run.py copies the emitted directory remove and
trusted unlink bodies into a host judge. It forces a name replacement
between a lookup and removal: only the exact removed node's ctime
may change, while the name's reference still holds it. The old glue
fails; files/Makefile's check runs it with the emitted-source checks.

Two kinds. Boot tests run the kernel under QEMU and check output.
Differential tests run the same static Linux binary on a real Linux
kernel and on this one, and diff the observable behaviour: exit status,
output, and the syscall trace. The differential suite is the working
definition of "Linux-binary-compatible".

A judge waiting for its feature is a differential program kept out
of test/diff/run.sh's list, with a script of its own that runs it by
that harness (INITRD= names an image of its own to the harness).
It fails until the feature lands; then the program joins the list
and its script goes: user/t_link.c, symbolic links, was one
(test/link/, PLAN.md f4a) until F4f.

Two differential programs are Go: user/go/t_gohello (the runtime's
start, allocation, a map and a slice, init's argv and environment, a
child's fork, exec and exit code) and user/go/t_gotimers
(goroutines and channels, timers and a ticker, the poller woken by a
pipe, a contended mutex, crypto/rand, a forced collection that
returns memory and reuses it, the runtime's preemption signal and a
self-sent one). Each line is a count, a checksum or a truth value
the program fixes, never a duration, an address or an order the
scheduler picks, so both kernels print the same lines. `make` builds
them static with cgo off by the pinned toolchain (user/Makefile;
HACKING.md, "Go programs").

The boot test's case init=/bin/t_cap threads=160 boots with a small
cap on threads (the boot argument lowers the number the kernel fixes
from memory: threads/thread.h) and fills it three times: each clone
past the cap answers EAGAIN, every thread is reaped, and the frames
are where they were (PLAN.md, t2). The plain boot's line `threads:
cap ...` is the cap the test machine got.

test/sched/ is the placement survey's probes (PLAN.md, sp1;
doc/sched-survey.md), outside the gate: spinning threads, processes
and goroutines and a pipe pair, booted on both kernels with QEMU's
monitor sampled for what each vCPU ran; numbers, not a judge.

A regression test is shown to bite by a manual check kept out of
the gate. The boot test's first case boots build/widen/kernel.bin,
the emitted switch's window widened (PLAN.md, v7d and v7c2: the
flags are vm/space_switch_prims.h's), with t_evict as init;
`make widen-bites` (WIDEN_RUNS=10 by default) runs that case alone
on build/widen-unmasked/kernel.bin, the same with v7b's mask off,
and passes only if the case failed in nine runs of ten or more.
