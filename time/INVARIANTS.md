Time invariants.

The HAL provides one-shot and periodic timer interrupts. This directory
owns everything above that: the tick, callouts (deadlines), clocks, and
the scheduler's notion of a timeslice. The architecture-independent
half of the timer interrupt lives here.


Definitions
-----------

Tick: the periodic timer interrupt, as delivered by the HAL on each CPU
with period T, and the processing this directory does in it.

Callout: a function to be run no earlier than a given time, on a given
CPU, in an interrupt thread. Callouts are how the kernel implements
timeouts, nanosleep, and timers.

Monotonic clock: a count that never decreases and advances at the rate
the hardware counter advances, independent of wall-clock adjustments.

Wall clock: the monotonic clock plus an offset that may be adjusted.


Relies
------

The HAL delivers a periodic interrupt on each CPU at period T when
interrupts are enabled, and a one-shot interrupt at a requested
deadline, no earlier than requested and no later than requested plus
TIMER_SLOP. (arch/INVARIANTS.md)

The HAL provides a monotonic hardware counter readable on any CPU, and
the counters on all CPUs agree to within COUNTER_SKEW.
(arch/INVARIANTS.md)

The tick handler and callouts run as interrupt threads under the
rules in concurrency/INVARIANTS.md.


Guarantees
----------

The scheduler's tick entry is called on each CPU at least once every T
whenever interrupts are enabled. This is the scheduler's tick Rely.

Callouts are late by a bounded amount. A callout set for time t runs no
earlier than t, and no later than t + TIMER_SLOP + INTR_OFF_MAX + S,
provided its CPU has interrupts enabled.

Callouts run exactly once, or not at all if cancelled, and
cancellation is synchronous: when cancel returns, the callout is not
running and will not run.

The monotonic clock never goes backwards, on any CPU, as seen by any
thread, including a thread migrated between CPUs.

Wall-clock adjustments affect only the wall clock. No scheduler,
callout, or timeout behaviour depends on the wall clock.
