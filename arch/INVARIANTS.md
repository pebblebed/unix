Hardware abstraction layer contract.

This file states what every architecture must provide. Each
arch/<arch>/INVARIANTS.md binds the symbolic constants named here,
lists the architecture's high-level interrupt handlers, and adds
whatever hardware facts its own code relies on. Nothing outside arch/
may depend on a hardware property not stated in one of these files.


Definitions
-----------

The symbolic constants, each bound per architecture:

  INTR_OFF_MAX   longest run above LOCK_LEVEL, in instructions
  LOCK_LEVEL     interrupt level above which handlers are high-level
  S              context switch cost, in instructions
  IPI_MAX        inter-processor interrupt delivery bound
  T              periodic timer period
  TIMER_SLOP     one-shot timer lateness bound
  COUNTER_SKEW   maximum disagreement between CPUs' counters


Relies
------

The hardware behaves as its architecture manual says. This is the root
of the tree's Relies; nothing beneath it is stated.


Guarantees
----------

Boot. The HAL brings the boot CPU into a state with the kernel mapped,
a stack, interrupts masked, and a known interrupt level, then calls one
architecture-independent entry point. Secondary CPUs are brought up on
request into the same state.

Interrupt levels. Each CPU has a current interrupt level, which can be
raised and lowered, and raising it masks all interrupts at or below it.

Interrupt dispatch. Every interrupt at or below LOCK_LEVEL is dispatched
onto an interrupt thread from that CPU's pool, pinning the interrupted
thread. Interrupts above LOCK_LEVEL are dispatched on the interrupted
context, with the CPU at that level.

Timers. A periodic interrupt at period T on each CPU, and a one-shot
interrupt at a requested deadline, late by at most TIMER_SLOP. A
monotonic counter readable on any CPU, agreeing across CPUs to within
COUNTER_SKEW.

Inter-processor interrupts. One CPU can interrupt another, delivered
within IPI_MAX instructions when the target is below the IPI's level.

Context switch. A primitive that saves the running context and resumes
another, correctly, in at most S instructions, and a way to create a
fresh context that begins at a given entry point on a given stack.

Atomics. Compare-and-swap and load-acquire / store-release on aligned
words, with a memory model at least as strong as release / acquire.

Address spaces. Create, destroy, map, unmap, and change permissions on
pages; install an address space on the current CPU; invalidate stale
translations on all CPUs that may hold them.

User memory access. Copy-in and copy-out primitives that return failure
on an unmapped or non-user address, instead of faulting the kernel.

Entry and exit. Every kernel entry saves the full user context, every
return restores it, and the architecture-independent code sees one
uniform description of the entry (type, number, arguments, fault
address) regardless of architecture.
