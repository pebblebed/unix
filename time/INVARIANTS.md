Time invariants.

The HAL provides one-shot and periodic timer interrupt sources. This
directory owns everything above that: the tick, callouts (deadlines),
clocks, and the scheduler's notion of a timeslice. The architecture-
independent half of the timer interrupt lives here, split in two: the
tick stub, which runs in interrupt context, and the timer thread,
which runs everything else.


Definitions
-----------

Tick stub: the stub for the periodic source. It acknowledges the
source, calls the scheduler's tick entry, and wakes the timer thread
if any callout is due. That is the entire stub. It is the one stub in
the kernel that does more than acknowledge and wake, because the
scheduler's tick cannot depend on a thread being scheduled.

Timer thread: the interrupt thread that runs expired callouts. One per
CPU, pinned to it (scheduler/INVARIANTS.md, "Pinned threads"). Its
priority is the top one (time/callout.c, TIMER_PRIO).

Callout: a function to be run no earlier than a given time, on a given
CPU, by that CPU's timer thread. Callouts are how the kernel implements
timeouts, nanosleep, and timers. Deadlines are in the CPU's own ticks.
Guard of a CPU's callout list: a core lock per CPU (class callout,
concurrency/LOCKORDER), taken with interrupts masked by the thread
arming on that CPU, by a thread cancelling from any CPU, and by the
CPU's timer thread, which runs each due callout's function under it.
So when callout_cancel returns, the function is not running and will
not run, from whichever CPU the cancel came: that is what a sleeper
woken elsewhere relies on when it cancels its timeout
(scheduler/sleepq.c; PLAN.md, decision 15). A function therefore
runs masked and with preemption off, may take a sleepq lock (the
order: callout, then sleepq) and must not block or arm a callout on
its own CPU. The tick stub reads the head and its deadline without
the lock (a core lock's release may schedule, which a stub must not
do): a stale reading costs a handoff that finds nothing due or a
callout seen one tick late, within "no earlier than"; the timer
thread's check is under the lock.

Arm and block under one mask: a thread that arms a callout to wake
itself with no channel, then blocks, does both with interrupts
masked and without unmasking between (sleep_ticks). The timer
thread is pinned, so it runs the callout only after the sleeper has
switched out and been published BLOCKED (sched_finish runs masked),
and its wake finds the sleeper BLOCKED. A sleeper on a channel
(scheduler/sleepq.c) instead arms before taking its sleepq lock and
the callout's function finds it through that lock; the general case
is PLAN.md's "Blocking across CPUs".

Monotonic clock: a count that never decreases and advances at the rate
the hardware counter advances, independent of wall-clock adjustments.

Wall clock: the monotonic clock plus an offset that may be adjusted.


Relies
------

The HAL delivers a periodic interrupt on each CPU at period T when
interrupts are unmasked, and a one-shot interrupt at a requested
deadline, no earlier than requested and no later than requested plus
TIMER_SLOP. (arch/INVARIANTS.md)

The HAL provides a monotonic hardware counter readable on any CPU, and
the counters on all CPUs agree to within COUNTER_SKEW.
(arch/INVARIANTS.md)

The scheduler's tick entry is safe to call from interrupt context and
bounded. The stub wake is likewise. (scheduler/INVARIANTS.md)

The timer thread is scheduled under the rules in
scheduler/INVARIANTS.md, with the priority assigned there, and the
tick stub hands off to it by the no-lost-interrupts protocol in
concurrency/INVARIANTS.md.


Guarantees
----------

The scheduler's tick entry is called on each CPU at least once every T
whenever interrupts are unmasked. This is the scheduler's tick Rely.
T = 10 ms, bound by calibration (arch/x86_64/INVARIANTS.md).

The tick stub is bounded, and fits within INTR_OFF_MAX together with
the scheduler's tick entry. It counts, calls the scheduler's tick
entry, and if this CPU's earliest callout is due posts to the timer
thread by the handoff protocol (handoff.c, generated from
handoff.lean, proof 4). Nothing else.

No lost posts. Every post by the tick stub is followed by a handling
pass of the timer thread that begins after the post: handoff.lean,
blocked_clean and block_clean, with the thread pinned to the stub's
CPU.

Callouts are late by a bounded amount. A callout set for time t runs no
earlier than t, and no later than t + TIMER_SLOP + INTR_OFF_MAX + S +
(the time the timer thread waits for higher-priority threads on its
CPU), provided its CPU has interrupts unmasked. The last term is zero
if the timer thread has the highest priority on the CPU, which is the
default policy.

Callouts run exactly once, or not at all if cancelled, and
cancellation is synchronous: when cancel returns, the callout is not
running and will not run.

The monotonic clock never goes backwards, on any CPU, as seen by any
thread, including a thread migrated between CPUs.

Wall-clock adjustments affect only the wall clock. No scheduler,
callout, or timeout behaviour depends on the wall clock.
