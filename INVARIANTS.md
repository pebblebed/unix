System-wide invariants.

These hold of the kernel as a whole. Every subdirectory has its own
INVARIANTS.md, written in the same three-part form:

  Definitions -- precise meaning of the terms the file uses.
  Relies      -- what this module assumes of the modules and hardware
                 beneath it. Each item must be a Guarantee of some other
                 INVARIANTS.md, or a property of the hardware named in
                 arch/<arch>/INVARIANTS.md.
  Guarantees  -- what this module promises to everything above it.

The tree of Relies and Guarantees is the dependency graph of the kernel.
A Relies entry with no matching Guarantee is a bug in the specification.


Definitions
-----------

Kernel: all code and data that executes at supervisor privilege.

Address space: a mapping from virtual addresses to physical memory and
permissions, as installed in the MMU. Every address space has a kernel
half, shared by all, and a user half, private to it.

Thread: a schedulable flow of control with its own kernel stack.

Kernel entry: a transition from user to supervisor privilege, by system
call, exception, or interrupt. A kernel entry ends when the thread
returns to user mode, blocks in a named wait state, or exits.

Owner: the single module or object responsible, at a given moment, for a
piece of memory or a resource. Ownership can transfer; the transfer
point must be written down at the interface where it happens.

Bounded: finite, and given either as a constant or as a function of
named quantities. "Eventually" and "finitely bounded" are not bounds.
A statistical statement ("on average", "approximately") is not an
invariant; it belongs in a design note, not here.

Named constants: INTR_OFF_MAX, S, IPI_MAX, T, LOCK_LEVEL and the like
are symbolic. Every bound and every proof in this tree is stated in
terms of them, never in cycles or nanoseconds. Each architecture binds
them in arch/<arch>/INVARIANTS.md; the proofs do not change when the
bindings do.

Interrupt thread: a kernel thread, pre-allocated per CPU, on which an
interrupt handler runs. Interrupt handlers are ordinary kernel code
that happens to run at a priority above every non-interrupt thread.
See concurrency/INVARIANTS.md.

Pinned: the state of a thread that was running on a CPU when an
interrupt arrived and whose CPU is now running an interrupt thread. A
pinned thread is still "running" for the purposes of conservation: it
is bound to that CPU and resumes there when the interrupt thread
finishes or blocks.

High-level interrupt: an interrupt at a level above LOCK_LEVEL. These
are the only interrupts not run on interrupt threads. Their handlers
run on the interrupted context, may not block, and are enumerated per
architecture. Everything else is an interrupt thread.


Relies
------

Hardware behaves as described in arch/<arch>/INVARIANTS.md. Nothing
outside arch/ may depend on a property of the hardware that is not
stated there.


Guarantees
----------

Memory safety. Every kernel access to memory is to memory the accessing
module owns, or that is shared with it under a protocol named in the
owning module's INVARIANTS.md. Every allocation has exactly one owner at
any moment and is freed exactly once, by its owner.

Isolation. A user thread can read or write only memory mapped in its
own address space with the corresponding permission. A user thread can
affect kernel state only through kernel entries.

Privilege. User code never executes at supervisor privilege. The kernel
never executes instructions fetched from user-mapped memory, and never
dereferences a user-supplied address without first checking that it
lies in the user half of the current address space.

Kernel entries terminate. Every kernel entry ends, in a number of steps
bounded by a constant plus the sizes of the arguments it was given,
excluding time spent in a named wait state. There is no path by which
the kernel spins or loops indefinitely at supervisor privilege.

Invariants survive preemption. Every module's Guarantees hold at every
point at which that module may be preempted or interrupted. Where a
module must transiently violate a Guarantee, it does so with preemption
or interrupts disabled, within a window bounded by the constant in the
next item.

Interrupt latency. The kernel never runs with interrupts disabled on a
CPU for longer than INTR_OFF_MAX instructions. This constant is fixed
per architecture in arch/<arch>/INVARIANTS.md. It is the single bound
from which all responsiveness guarantees in the tree are derived.

Preemptible and reentrant by default. Any kernel code may be preempted
by a higher-priority thread, and any kernel entry may be entered by
many threads at once, unless that code explicitly and locally says
otherwise. There is no big lock. Each shared datum names the lock or
discipline that guards it, at its declaration. The rules for doing so
are in concurrency/INVARIANTS.md.

Interrupts are threads. With the sole exception of high-level
interrupts, interrupt handlers run on interrupt threads and obey every
rule that applies to kernel threads: they may take adaptive locks, they
may block, and if they block the thread they pinned is released to run.
A high-level handler runs with interrupts at its level masked, in at
most INTR_OFF_MAX instructions, and takes only spin locks.

Threads are conserved. Every thread that exists is in exactly one of:
running on exactly one CPU (which includes being pinned on it),
runnable on exactly one run queue, or blocked in exactly one named wait
state. A thread is never in two of these at once, and never in none of
them.

No lost wakeups. If a thread blocks waiting for a condition, and the
condition is later made true, the thread becomes runnable. The
mechanism by which this is achieved is specified in
concurrency/INVARIANTS.md; this file only requires that it hold
system-wide.

Text. Every artifact in this tree that a human must trust -- source,
specification, proof, build description -- is plain text, readable
without tools other than an editor.
