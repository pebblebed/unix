Tests.

test/tmpfs_unlink/run.py copies the emitted directory remove and
trusted unlink bodies into a host judge. It forces a name replacement
between a lookup and removal: only the exact removed node's ctime
may change, while the name's reference still holds it. The old glue
fails; files/Makefile's check runs it with the emitted-source checks.

test/space_kind/run.py compiles vm/space_prims.h's space_entry, the
trusted reading of a user entry's kind (none, untouched, mapped) on
which the emitted space_unmap_run and space_protect panic, for the
host, with the functions that make and read entry words, and checks
its answer against vm/INVARIANTS.md's table for every word the
kernel writes and every combination of the flag bits; vm/Makefile's
check runs it.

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

A judge that changes the kernel (a widened window, a poisoned free)
is kept out of the tree, which builds one kernel (PLAN.md,
Decisions, "One kernel"): a commit of its own on the code it judges,
under a tag judge/<grain>, whose kernel is the judge and whose boot
test runs its case first. judge/pw1 and judge/pw1-mended are pw1's,
on the code before its mend and after. judge/v7 (the switch's window
widened; `make widen-bites` with v7b's mask off), judge/p4 (a pipe's
release widened) and judge/lockorder (`make lockorder-selftest`, the
checker's six boot exercises) mark 43ad62f, the last commit that
built them in the tree as flags.
