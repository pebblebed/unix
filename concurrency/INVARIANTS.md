Concurrency invariants.

The kernel is preemptible and reentrant by default, and interrupts run
as threads. This file is where those two decisions become rules. It
follows the Solaris model: adaptive mutexes, interrupt threads below
LOCK_LEVEL, spin locks above it, and condition variables as the only
way to sleep.


Definitions
-----------

Interrupt level: an integer per CPU, from 0 to the architecture's
maximum. Raising a CPU's level masks all interrupts at or below it.
LOCK_LEVEL is the symbolic level above which interrupts are high-level
(see root INVARIANTS.md).

Adaptive mutex: a mutual-exclusion lock. A thread that finds it held
spins if the owner is currently running on some CPU, and blocks
otherwise. Holders are preemptible. May not be taken above LOCK_LEVEL.

Spin mutex: a mutual-exclusion lock that raises the CPU's interrupt
level to a level fixed at the lock's creation, and spins. The only
lock usable above LOCK_LEVEL. Never held across a block.

Reader-writer lock: an adaptive lock admitting many readers or one
writer. Same rules as adaptive mutexes.

Condition variable: a wait queue paired, at every use, with one mutex.
Waiting releases the mutex and blocks atomically with respect to
signalers holding that mutex.

Guard: the lock, interrupt level, or discipline named at a shared
datum's declaration as the thing that protects it. Every shared datum
has exactly one guard. "Discipline" covers the cases where no lock is
used: per-CPU data guarded by preemption being disabled, immutable
after publication, or owned by a single thread.

Lock order: a partial order on all locks in the kernel, written down in
this directory as LOCKORDER. A thread holding lock A may take lock B
only if A < B in that order.


Relies
------

The architecture provides atomic compare-and-swap and load-acquire /
store-release on naturally aligned words, and a way to raise and lower
the CPU's interrupt level. (arch/INVARIANTS.md)

The architecture's memory model is at least as strong as release /
acquire. Code in this tree assumes nothing stronger, and in particular
does not assume sequential consistency for plain loads and stores.
(arch/INVARIANTS.md)

Each CPU has a pool of interrupt threads, and the HAL dispatches every
interrupt at or below LOCK_LEVEL onto one of them, pinning the thread
that was running. (arch/INVARIANTS.md)

The scheduler honours the priority band of interrupt threads and
resumes a pinned thread on the CPU that pinned it.
(scheduler/INVARIANTS.md)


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

Interrupt level is bounded. No code holds a CPU above LOCK_LEVEL for
longer than INTR_OFF_MAX instructions. Code below LOCK_LEVEL is
ordinary thread code and has no such bound; it is preemptible instead.

No lost wakeups. A thread that tests a condition under mutex M and then
waits on condition variable C paired with M is woken by any signal of C
issued by a thread holding M after the test. There is no window between
the test and the wait during which a signal can be missed.

Blocking is honest about its level. A thread never blocks while holding
a spin mutex or while above LOCK_LEVEL. An interrupt thread that blocks
is a full thread from that moment: its pinned thread is released and
the interrupt thread competes for the CPU like any other in its band.

Preemption is disabled only locally and briefly. Code that disables
preemption, for per-CPU data or otherwise, re-enables it within a
bounded number of instructions and does not block in between.
