Scheduler invariants.


Definitions
-----------

Runnable: a thread that is not blocked and is not currently running.
Runnable threads live on exactly one run queue (see the conservation
guarantee in the root INVARIANTS.md).

Running: a thread currently executing on a CPU.

Priority: an integer attached to each thread. A lower numeric value is
a higher priority. Within a priority, threads are peers. Interrupt
threads occupy a band of priorities above every other thread; within
that band, higher interrupt level means higher priority.

Timeslice (T): the maximum time a thread runs before the scheduler
reconsiders, when peers are waiting. A fixed constant.

Ideal share: over an interval in which a set of N peers are continuously
runnable or running on one CPU, each peer's ideal share is 1/N of the
interval.

Lag: a thread's ideal share minus the CPU time it actually received,
over the same interval. Positive lag means the thread is owed time.

Wakeup: the transition of a thread from blocked to runnable.

Switch cost (S): the bound on the number of instructions from the
scheduler deciding to run a thread to that thread's first instruction.
Fixed per architecture in arch/<arch>/INVARIANTS.md.


Relies
------

Tick. When interrupts are enabled, time/ invokes the scheduler's tick
entry on each CPU at least once every T. (time/INVARIANTS.md)

Inter-processor interrupt. A CPU can interrupt another CPU, and the
interrupt is delivered within IPI_MAX instructions of being requested,
provided the target has interrupts enabled. (arch/<arch>/INVARIANTS.md)

Interrupt latency. No CPU runs with interrupts disabled for longer than
INTR_OFF_MAX instructions. (root INVARIANTS.md)

Context switch. The HAL provides a primitive that saves the running
thread's register state and resumes another's, in at most S
instructions, and that is correct: the resumed thread observes exactly
the state it had when it was last switched out.
(arch/<arch>/INVARIANTS.md)

Run queue. The run queue operations -- insert, remove, select -- are
correct under concurrent use from all CPUs, and each completes in a
bounded number of steps. (concurrency/INVARIANTS.md)

Wakeups are not lost. Every wakeup results in the thread being inserted
on some run queue. (concurrency/INVARIANTS.md)


Guarantees
----------

Liveness. If any thread is runnable, then within T + INTR_OFF_MAX + S
instructions some CPU is running a thread that was runnable. This holds
regardless of priority.

Starvation freedom among peers. A runnable thread with N - 1 runnable
peers on the same CPU runs within N * T + INTR_OFF_MAX + S. Threads of
lower priority than some runnable thread may be starved by it; that is
by design, and is the only form of starvation the scheduler permits.

Fairness. Among peers that are continuously runnable or running on one
CPU, no thread's lag ever exceeds T in magnitude. This is the whole of
the fairness guarantee. Statements about long-run averages follow from
it and are not stated separately.

Wakeup latency. If a thread wakes and some CPU is idle, that thread, or
another of equal or higher priority, is running within IPI_MAX +
INTR_OFF_MAX + S instructions. If no CPU is idle, the starvation
freedom bound applies instead.

Idle is honest. A CPU runs its idle loop only if its run queue is
empty. A runnable thread does not wait on one CPU's run queue while
another CPU has been idle for longer than BALANCE_MAX. BALANCE_MAX is a
constant chosen in this directory.

Preemption is bounded. When a thread of higher priority than the
running thread becomes runnable on a CPU, the running thread is
preempted within INTR_OFF_MAX + S instructions.

Conservation. The scheduler never duplicates or drops a thread: a
thread is on at most one run queue, is running on at most one CPU, and
is never both.

Interrupt threads come first. If an interrupt thread is runnable on a
CPU, no non-interrupt thread runs on that CPU until it is not. An
interrupt thread that blocks releases its pinned thread, which resumes
on the same CPU subject to the ordinary rules above.
