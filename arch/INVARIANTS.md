Hardware abstraction layer contract.

This file states what every architecture must provide. Each
arch/<arch>/INVARIANTS.md binds the symbolic constants named here and
lists the hardware facts its own code relies on. Nothing outside arch/
may depend on a hardware property not stated in one of these files.


Definitions
-----------

The symbolic constants, each bound per architecture:

  INTR_OFF_MAX   longest run with interrupts masked, in instructions
  CORE_MAX       longest run with preemption disabled, in instructions
  S              context switch cost, in instructions
  IPI_MAX        inter-processor interrupt delivery bound
  T              periodic timer period
  TS             timeslice: SLICE_TICKS periods T
  TIMER_SLOP     one-shot timer lateness bound
  COUNTER_SKEW   maximum disagreement between CPUs' counters

Interrupt source: a hardware line or message that can cause an
interrupt, identified by a number the HAL assigns.

Stub: the kernel function registered for an interrupt source. See the
root INVARIANTS.md for what a stub may do.


Relies
------

The hardware behaves as its architecture manual says. This is the root
of the tree's Relies; nothing beneath it is stated.


Guarantees
----------

Boot. The HAL brings the boot CPU into a state with the kernel mapped,
a stack, interrupts masked, then calls one architecture-independent
entry point. Secondary CPUs are brought up on request into the same
state.

Masking. Interrupts on the current CPU can be masked and unmasked, and
the previous state can be read. The x86_64 realisation is
arch/x86_64/hal/intr.c, generated from and proved in intr.lean.

Interrupt delivery. When an interrupt source fires and the CPU it
targets is unmasked, the HAL saves the interrupted context, masks
interrupts, calls the source's stub, and on the stub's return either
restores the interrupted context or, if the stub set need-resched and
the interrupted code had preemption enabled, enters the scheduler
first. Stubs never nest: a stub runs to completion masked.

Per-source control. Any interrupt source can be acknowledged, masked,
and unmasked individually, from either context. A source that is
masked does not fire; a level-triggered source left masked by its stub
stays quiet until its thread unmasks it.

Timers. A periodic interrupt source at period T on each CPU, and a
one-shot interrupt source at a requested deadline, late by at most
TIMER_SLOP. A monotonic counter readable on any CPU, agreeing across
CPUs to within COUNTER_SKEW.

Inter-processor interrupts. One CPU can interrupt one other, a set of
others, or all others, each delivered within IPI_MAX instructions of
being sent when the target is unmasked. There are three IPI vectors.
Reschedule: the stub sets need-resched. Cross-call: the stub drains
this CPU's cross-call mailbox and runs each handler
(concurrency/INVARIANTS.md). Stop: the stub masks interrupts and
halts; it is never waited for. The cross-call vector has a higher
APIC priority than any device vector.

Translation caches. The TLB is a cache of translations that is not
kept coherent with stores to page table entries; a page walk reads
page table entries as ordinary memory. The HAL provides: flush one
translation on this CPU (INVLPG or equivalent); flush all non-global
translations on this CPU (a CR3 reload or equivalent); flush all
translations on this CPU including global ones. Each takes effect
before the next instruction. A translation marked global survives
the second kind of flush. Flushes act on the issuing CPU only;
other CPUs are reached by the cross-call. Adding a mapping or
widening its permissions needs no flush, provided the page fault
handler tolerates a spurious fault; removing a mapping or narrowing
its permissions does.

Context switch. A primitive that saves the running context and resumes
another, correctly, in at most S instructions, and a way to create a
fresh context that begins at a given entry point on a given stack.

Atomics. Compare-and-swap, exchange, and load-acquire / store-release
on aligned words, with a memory model at least as strong as release /
acquire.

Address spaces. Create, destroy, map, unmap, and change permissions on
pages; install an address space on the current CPU; invalidate stale
translations on all CPUs that may hold them. The primitives for the
last two are specified on vm/tlb.lean's generalized TLB
(vm/INVARIANTS.md, "Relies"): tlb_flush_local(va) is the model's
`ack` for the calling CPU, space_switch(S) its `join` then `load` with
the membership visible before any walk from the new root, and
tlb_unmap_fence orders an entry write before the read of the CPU set.
Page-table entries are read and written as whole aligned words.

Kernel address layout. The kernel half of every address space is
identical and has three windows: the image at its linked address, a
direct map of every physical page (phys_to_virt, virt_to_phys), and a
kernel virtual area of base-page mappings made at run time. The top-level
entries that name them are written at boot and never again; a change
to a kernel mapping is a write below the top level and is visible
through every root (arch/x86_64/boot/layout.h, hal/mmu.c).

Pages. The base page is PAGE_SIZE bytes, a power of two, at a
PAGE_SIZE multiple; it is the frame allocator's unit and the unit of
every mapping the kernel makes at run time. The architecture may also
map a leaf at a higher level of its walk, covering PAGE_SIZE shifted
by the index bits of each level below, aligned to itself:
PAGE_LEVEL_SHIFT(l) for the levels PAGE_LEAF_LEVELS allows. These
larger leaves are what the kernel's own windows use (the image, the
direct map); user mappings are base pages in the MVP (PLAN.md, "Page
sizes"). Every size is a symbolic constant bound in
arch/<arch>/INVARIANTS.md; no code outside arch/ writes a page size as
a number.

User memory access. Copy-in and copy-out primitives that return failure
on an unmapped or non-user address, instead of faulting the kernel.
The instructions of a primitive that touch user memory are its
user-access sites (root INVARIANTS.md): the architecture keeps a
table from each site's address to its fix-up address, and its fault
handler consults the table for every fault taken at supervisor
privilege, handing a site's fault to the thread as "Kernel-mode
faults" says and treating any other as fatal. The handler runs on the
faulting thread's stack; a kernel-mode fault whose frame cannot be
pushed there (an overrun into a guard page) is reported on a separate
per-CPU stack the architecture reserves for that case, and is fatal.

Entry and exit. Every kernel entry saves the full user context, every
return restores it, and the architecture-independent code sees one
uniform description of the entry (type, number, arguments, fault
address) regardless of architecture. The user context includes the
floating-point and vector state the architecture gives ring 3: the
kernel's own code never uses it, so it is the thread's across every
switch and crossing (arch/<arch>/INVARIANTS.md, x86_64: hal/fpu.c).
