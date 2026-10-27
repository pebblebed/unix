Concurrency invariants.

The kernel is preemptible and reentrant by default, and interrupts run
as threads woken by stubs. This file is where those decisions become
rules: adaptive mutexes in threads, spin locks where interrupts must be
masked, condition variables as the only way to sleep, and one protocol
for handing an interrupt from a stub to its thread.


Definitions
-----------

Interrupt context: the state of a CPU while it runs a stub. Interrupts
are masked, the current thread is whatever was interrupted, and that
thread's locks are held by it, not by the stub. There are two contexts
in the kernel, interrupt and thread; there are no levels.

Masked: interrupts disabled on the current CPU. The primitives are
intr_disable, which masks and returns the previous state, and intr_set,
which restores it; see arch/x86_64/hal/intr.lean for the model and
proofs of their nesting.

Adaptive mutex: a mutual-exclusion lock. A thread that finds it held
spins if the owner is currently running on some CPU, and blocks
otherwise. Holders are preemptible. May not be taken in interrupt
context, or while masked.

Spin mutex: a mutual-exclusion lock that masks interrupts on the
acquiring CPU and spins. The only lock usable in interrupt context, and
the only lock a stub and a thread can share. Never held across a block.
Its critical section is bounded by INTR_OFF_MAX.

Reader-writer lock: an adaptive lock admitting many readers or one
writer. Same rules as adaptive mutexes.

Condition variable: a wait queue paired, at every use, with one mutex.
Waiting releases the mutex and blocks atomically with respect to
signalers holding that mutex.

Pending flag: a word, written by a stub and read by its interrupt
thread, that records that an interrupt has arrived and has not yet
been handled. See the handoff protocol below.

Guard: the lock, context, or discipline named at a shared datum's
declaration as the thing that protects it. Every shared datum has
exactly one guard. "Discipline" covers the cases where no lock is
used: per-CPU data guarded by preemption being disabled, immutable
after publication, owned by a single thread, or a pending flag.

Lock order: a partial order on all locks in the kernel, written down in
this directory as LOCKORDER. A thread holding lock A may take lock B
only if A < B in that order.


Relies
------

The architecture provides atomic compare-and-swap and load-acquire /
store-release on naturally aligned words, and a way to mask and
unmask interrupts on the current CPU. (arch/INVARIANTS.md)

The architecture's memory model is at least as strong as release /
acquire. Code in this tree assumes nothing stronger, and in particular
does not assume sequential consistency for plain loads and stores.
(arch/INVARIANTS.md)

The HAL runs every stub with interrupts masked, on the interrupted
context, and honours need-resched on return. (arch/INVARIANTS.md)

The scheduler provides a stub wake that is safe to call from interrupt
context. (scheduler/INVARIANTS.md)


Guarantees
----------

Every shared datum has a guard, and every access to it holds the guard.
This is the whole of the data-race rule. It is checked by reading the
declaration, not by running the code.

Mutual exclusion. At most one thread owns an adaptive or spin mutex at
a time, and only the owner releases it.

Adaptive mutexes do not deadlock the CPU. A spinner spins only while
the owner is on a CPU; the moment the owner is not, the spinner blocks.
Since holders are preemptible, this is what makes the kernel
preemptible while holding locks.

Lock order is total enough. Every pair of locks a single thread can
hold together is ordered in LOCKORDER, and the order is acyclic. Hence
no deadlock among lock holders.

Masking is bounded. No code runs masked for longer than INTR_OFF_MAX
instructions. Stubs and spin-mutex critical sections are the only
masked code, and both are bounded by construction.

No lost wakeups. A thread that tests a condition under mutex M and then
waits on condition variable C paired with M is woken by any signal of C
issued by a thread holding M after the test. There is no window between
the test and the wait during which a signal can be missed.

No lost interrupts (the handoff protocol). A stub sets the pending
flag with a release store, then calls stub wake. The interrupt thread
clears the flag with an acquire exchange, handles, and before blocking
re-reads the flag; if it is set, it handles again instead of blocking.
Under this protocol, every stub execution is followed by at least one
handling pass that begins after the stub's store. This is the
interrupt-context analogue of "no lost wakeups", and the only way a
stub communicates with a thread.

Blocking is honest about its context. Nothing blocks in interrupt
context, while masked, or while holding a spin mutex.

Preemption is disabled only locally and briefly. Code that disables
preemption, for per-CPU data or otherwise, re-enables it within a
bounded number of instructions, does not block in between, and enters
the scheduler on re-enabling if need-resched was set meanwhile.
