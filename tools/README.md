Build and development tooling: cross-toolchain setup, QEMU runners,
and anything else that is not part of the kernel image. Nothing in
here is trusted by the kernel; everything in here is plain text.

sched-locks.html: an interactive diagram of threads, cores, run queues,
wake lists, adaptive locks and turnstiles (spin while the holder runs,
else block and lend priority). Open it in a browser; it is a teaching
model of concurrency/INVARIANTS.md, not derived from the proofs or the
C, and does not track them.

lean-build-report.md: where the Lean build's time goes, measured: the
twenty slowest modules, the critical path of the imports, and the
splits that would save the most.
