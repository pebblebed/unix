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
point must be written down at the interface where it happens. For a
page frame the owner is a memory object (a file's page cache, a
shared anonymous object, a process's private anonymous object), never
an address space: a mapping is a counted reference to the object's
page, as is a pin, and the object frees the frame when its count
reaches zero. Shared text, MAP_SHARED and copy-on-write are many
references to one owner. See vm/INVARIANTS.md when it exists.

Bounded: finite, and given either as a constant or as a function of
named quantities. "Eventually" and "finitely bounded" are not bounds.
A statistical statement ("on average", "approximately") is not an
invariant; it belongs in a design note, not here.

Named constants: INTR_OFF_MAX, CORE_MAX, S, IPI_MAX, T, TS and the
like are symbolic. Every bound and every proof in this tree is stated in
terms of them, never in cycles or nanoseconds. Each architecture binds
them in arch/<arch>/INVARIANTS.md; the proofs do not change when the
bindings do.

Stub: the code that runs when the hardware takes an interrupt. It runs
on the interrupted context with interrupts masked, and does one of
exactly four things: acknowledge the interrupt, make a thread
runnable, call the scheduler's tick entry, or run a cross-call
handler. A cross-call handler is one of an enumerated set of bounded,
lock-free functions that another CPU can ask this one to run in
interrupt context, listed in arch/<arch>/INVARIANTS.md; the TLB flush
and the stop-for-panic are the first two. Stubs never block and never
take a lock. Stubs are the only code in the kernel that runs in
interrupt context. See concurrency/INVARIANTS.md, "Cross-calls".

Interrupt thread: an ordinary kernel thread that a stub wakes. A
device's handler is the body of its interrupt thread. Its priority is
a scheduler priority, assigned by policy, and has nothing to do with
the hardware's interrupt priority. "Timer before network" is a
statement about two threads' priorities and nothing else.

Fault: a synchronous exception the CPU raises for the instruction it
is executing: a page fault, a protection fault, an alignment fault. A
fault in user mode is a kernel entry. A fault in kernel mode is not an
interrupt: no stub runs for it, and what happens is fixed by the
Guarantee "Kernel-mode faults" below.

User-access site: an instruction of the kernel, at a known address,
that reads or writes user memory on behalf of a copy-in or copy-out
primitive. The architecture enumerates the sites and gives each a
fix-up address (arch/<arch>/INVARIANTS.md, "User memory access"). No
other kernel instruction touches user memory.


Relies
------

Hardware behaves as described in arch/<arch>/INVARIANTS.md. Nothing
outside arch/ may depend on a property of the hardware that is not
stated there.


Guarantees
----------

Guarantees.lean, at the root, indexes these: for each, the theorems
that back it restated in full, of what instance and under what trust,
and what no theorem covers, with the status of each.

Memory safety. Every kernel access to memory is to memory the accessing
module owns, or that is shared with it under a protocol named in the
owning module's INVARIANTS.md. Every allocation has exactly one owner at
any moment and is freed exactly once, by its owner.

Isolation. A user thread can read or write only memory mapped in its
own address space with the corresponding permission. A user thread can
affect kernel state only through kernel entries.

Privilege. User code never executes at supervisor privilege. The kernel
never executes instructions fetched from user-mapped memory, and
dereferences a user-supplied address only at a user-access site, after
checking that it lies in the user half of the current address space.

Kernel entries terminate. Every kernel entry ends, in a number of steps
bounded by a constant plus the sizes of the arguments it was given,
excluding time spent in a named wait state. There is no path by which
the kernel spins or loops indefinitely at supervisor privilege.
For a futex requeue to the same word, the final wake batch counts the
remaining waiters by walking the locked bucket once. For W threads in
the bucket, the move share takes at most 8 * W + 4 model instructions
(scheduler/sleepq_same.lean, `count_same`; its hypothesis, a chain
that does not change, holds in the concurrent program under the held
lock, and W is at most THREADS_MAX: scheduler/sleepq_count.lean,
`count_same_held`). By reading proc/sys.c, the
wake budget is capped at THREADS_MAX, with at most FUTEX_BATCH wakes
per lock acquisition, and the syscall returns after that final scan.

Invariants survive preemption. Every module's Guarantees hold at every
point at which that module may be preempted or interrupted. Where a
module must transiently violate a Guarantee, it does so with preemption
or interrupts disabled, within a window bounded by the constant in the
next item.

Interrupt latency. From a CPU's first unmask after boot, the kernel
never runs with interrupts masked on that CPU for longer than
INTR_OFF_MAX; panic and halt are excepted, which never unmask. The
unit is the model step, of the CPU and of the CPUs it waits on: a
masked stretch ends before the CPU and those it waits on while
masked (a lock's holder, a cross-call's pusher) have taken
INTR_OFF_MAX steps between them. A masked stretch does not end
where the code that began it ends: a pass of the scheduler entered
masked ends in the thread switched to, at that thread's own unmask,
and the bound is of the whole chain. This constant is bound per
architecture in arch/<arch>/INVARIANTS.md, as an expression in the
named constants and the number of CPUs (the cap on threads is in no
term of it). On x86_64 the theorem that every masked stretch's links
sum to at most it has no hypothesis (arch/x86_64/hal/
intr_off_max.lean, `chain_bounded`; what joins the links is that
file's trusted list). It is the
single bound from which all responsiveness guarantees in the tree
are derived: a stub runs within it, and so do the longest spin-lock
section and a waiting cross-call initiator's masked poll.
What it is on x86_64, since 2026-11-28 (PLAN.md, G8p, Part 2),
PEB-1129 (2026-12-01, constant-time lock-order lookup and removal of
LOCKORDER_CHECK=0) and PEB-1165 (2026-12-14, the kernel that lends):
INTR_OFF_MAX n = max (the longest stretch with no pass) (the longest
head + a pass of the scheduler + the longest tail), 21 786 steps at
four CPUs, 1 293 + 20 270 + 223. Theorems of the text the kernel
runs: the pass (scheduler/whole4_jh.lean,
joint_checked_pass_bounded: the loop whose enqueue reads a thread's
level under the queue's lock, with lenders beside it, the checker
inside it and inside the tenures it waits behind, a lender's among
them); in the head the callout lock's wait and sections (4 * 293)
and its two ends (23); in the tail the entry code's 64. By reading:
the checker's own steps wherever charged (counts of its trusted C),
the head's admission (94, its trips a theorem of the checker's
model; constant in ADAPTIVE_NCLASS) and four steps to the ticket,
and the tail's other 159: the return to ring 3 with its callees
(122, re-read 2026-11-28 and corrected from 40), its wrapper (10)
and the system call's edge (27). The terms by reading other than
that return and the dispatch pair are as counted before and are to
be re-derived (PEB-1128). Conditional on: a kernel whose checker has
not panicked (it asserts what the count needs of the locks a CPU
holds); the hardware's terms.
THE KERNEL LENDS (Linear PEB-1099, 2026-12-04), AND SINCE 2026-12-14
THE NUMBER IS OF THE KERNEL THAT LENDS. A lender (a thread blocking
on an adaptive lock) requeues the thread it lends to under that
thread's run-queue lock (sched_relevel), masked, a tenure a masked
pass can wait behind: 69 steps by the requeue's own count where the
loop's longest is 53. That a lender's steps keep the pass's ranking
is scheduler/whole4_jl.lean's joint_pass_bounded; the kernel's
instance of it is whole4_jh.lean's, and the lender's own masked
requeue is a stretch with no pass (1 152 at four CPUs, 26 of it its
bracket, by reading). THE PASS'S TERM IS AN OVER-COUNT OF ABOUT TWO:
the theorem counts every lender as one more party at a run-queue
lock, and the kernel is read with a lender for every CPU, each CPU
once in its pass and once lending though it is never both (the
owner, 2026-12-14: taken as it is; the tighter count is Linear
PEB-1188). Of the loop alone, a kernel that does not lend, the
figure is 11 138 (11 113 before the pick's limit, Linear PEB-726;
12 012 before PEB-1129); it was the figure stated here from the
lending switch until 2026-12-14 and was then a number of the kernel
before the switch. (The run queues' own safety, no thread in two
places, is proved of the loop and a lender together, at no more
than NCPU = 4 CPUs (more: PEB-1177): scheduler/INVARIANTS.md,
Linear PEB-1171.)
arch/x86_64/INVARIANTS.md, INTR_OFF_MAX, has every
term with its theorem or its lines and day. The 6 924 this file's
readers knew was of the enqueue before 2026-11-16, of no checker,
and of a return to ring 3 whose callees were in no term.

Preemptible and reentrant by default. Any kernel code may be preempted
by a higher-priority thread, and any kernel entry may be entered by
many threads at once, unless that code explicitly and locally says
otherwise. There is no big lock. Each shared datum names the lock or
discipline that guards it, at its declaration. The rules for doing so
are in concurrency/INVARIANTS.md.

Interrupts are threads. Everything a device needs done in response to
an interrupt is done by its interrupt thread, scheduled like any other
thread. The only code that runs in interrupt context is the stub, and
a stub does nothing beyond the four actions in its definition. Hence
all ordering among interrupt handlers is scheduler ordering.

Stubs are bounded. A stub runs with interrupts masked and completes
within STUB_MAX model steps of its own CPU, waiting on nobody; the
cross-call's stub, cross-call handlers included, within
XCALL_STUB_MAX n of its own steps and its requests' pushers'. Both
are terms of INTR_OFF_MAX (arch/<arch>/INVARIANTS.md). This,
masking core-lock sections, the cross-call's push window (three
instructions for each target, from the exchange that puts a request
on a mailbox to the store of its link) and a waiting initiator's poll
of its own mailbox (from the exchange that takes the mailbox's chain
to that chain's end: at most one request for each other CPU, so on n
CPUs n - 1 handler runs, each with its request's walk and at most
one wait on another CPU's push window, H = 16 model steps beside the
handler's own bound; concurrency/xcall2_irq.lean
has why both are masked, and concurrency/INVARIANTS.md, "Cross-calls",
the count) are the only ways interrupts are ever masked. A handler
therefore stays code that never waits.

Kernel-mode faults. A fault taken at supervisor privilege is fatal
unless the faulting instruction is a user-access site. At a
user-access site the fault is the faulting thread's own: the handler
runs as that thread, on its stack, in thread context, and either
resumes at the site's fix-up with the primitive reporting failure, or
makes the access possible (a demand-paged or copy-on-write page of the
thread's own address space) and resumes the instruction. (On x86_64
today the second is done by the primitive: the site's landing reports
the fault, and the copy primitive, in thread context again, asks the
space to make the pages the thread's own and copies once more;
arch/x86_64/INVARIANTS.md, "hal/user.c". To the primitive's caller
the two are one.) The handler
is not a stub: it may take the address space's locks, allocate,
initiate a cross-call and block. What makes this sound is the
precondition every copy primitive carries: it is called in thread
context, with preemption enabled, holding no core lock and no lock the
fault handler may take (vm/INVARIANTS.md, "Copy-on-write", names
them: the space's lock and, under it, the frame allocator's).
Hence no lock argument in the tree considers a fault: outside the
user-access sites a kernel-mode fault resumes nothing, and at them the
thread holds nothing the handler wants. A fault on the kernel half is
fatal everywhere: a kernel mapping is removed only by its owner after
its last use (vm/INVARIANTS.md), so such a fault, an overrun into a
stack's guard page included, is a broken invariant, not an event.
Besides stubs, the only things that can enter at an arbitrary kernel
instruction are such faults, non-maskable interrupts and machine
checks; the faults are fatal there, and the other two are fatal until
a handler written to the stub's rule exists for them.

Threads are conserved. Every thread that exists is in exactly one of:
running on exactly one CPU, runnable on exactly one run queue, waking
on exactly one CPU's wake list, or blocked in exactly one named wait
state. A thread is never in two of these at once, and never in none of
them. Waking is the state between a stub's wake and the pass of the
target CPU's scheduler whose drain makes the thread runnable; the
drain is in batches, so that may be a later pass than the next (a
thread left over waits on its CPU's remainder, a wake list only that
CPU's drain touches); see concurrency/INVARIANTS.md.

No lost wakeups. If a thread blocks waiting for a condition, and the
condition is later made true, the thread becomes runnable. The
mechanism by which this is achieved is specified in
concurrency/INVARIANTS.md; this file only requires that it hold
system-wide.

Names. A path given to the kernel arrives where the reference
kernel's rules say it names: its components in order from the
caller's root or from where the caller says, "." and ".." as
directories have them, mounts crossed, symbolic links followed (at
most SYMLINK_MAX in one lookup; the last one where the call follows),
and where it names nothing the reference kernel's error. A call that
acts on a path's last component arrives at the directory that
component would be looked up in and is handed the component. The
rules are files/naming.lean's (Names, ParentOf), written against
path_resolution(7). Beside a mount or an unmount on another CPU the
promise is of every world that agrees with the mount table at each of
the walk's readings (files/INVARIANTS.md, "The mount table after
boot").

Text. Every artifact in this tree that a human must trust -- source,
specification, proof, build description -- is plain text, readable
without tools other than an editor.
