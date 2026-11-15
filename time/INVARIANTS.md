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
priority is the top one (time/callout_glue.c, TIMER_PRIO).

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
handoff.lean, proof 4). Nothing else. tick.c is generated from
time/tick.lean: the count is every CPU's together, and its one write
is the stub's fetch-and-add (`write_where`), so no CPU's increment
is lost; the scheduler's tick and the callouts' stub are calls.
The bound is arch/x86_64/hal/timer_stub.lean's `timer_stub_bounded`:
the timer's handler with tick.lean's text, sched_tick,
callout_tick_stub, callout.lean's `due`, the post and its wake and
the EOI in one program ends within STUB_TICK_MAX (46) of its CPU's
own model steps, whatever the other CPUs do (arch/x86_64/INVARIANTS.md,
STUB_MAX, has what is read). Its relation to INTR_OFF_MAX is not
proved: that constant is unbound.

No lost posts. Every post by the tick stub is followed by a handling
pass of the timer thread that begins after the post: handoff.lean,
blocked_clean and block_clean, with the thread pinned to the stub's
CPU. And a post wakes its thread only out of handoff_loop's own
block (`post_wakes_waiter`), never out of a block inside the handler
(`post_spares_handler`): the loop marks itself waiting under its mask
and the stub tests the mark. An interrupt thread's handler may
therefore take an adaptive lock (the terminal's input does); before
2026-11-12 a second interrupt could wake it off the lock's turnstile
while it was still queued there. time/handoff_sim.py explores every
state of the protocol, and of the one before, where it finds that.

Callouts are late by a bounded amount. A callout set for time t runs no
earlier than t, and no later than t + TIMER_SLOP + INTR_OFF_MAX + S +
(the time the timer thread waits for higher-priority threads on its
CPU), provided its CPU has interrupts unmasked. The last term is zero
if the timer thread has the highest priority on the CPU, which is the
default policy.

Who arms, and how many. A callout belongs to one thread: the only
callouts are a thread's sq_timer, in its record, armed by the thread
for its own wait and cancelled by it before the wait returns
(scheduler/sleepq.c, sleepq_wait_any), and sleep_ticks', on the
sleeper's stack, armed and blocked on under one mask
(callout_glue.c). callout_set has no other caller (by reading;
trusted), and a callout's function arms none. So a thread has two
callouts, at most one of them armed at a time, the idle threads
none, and with at most THREADS_MAX threads alive
(threads/INVARIANTS.md, "Threads are capped") at most CALLOUTS_MAX =
2 * THREADS_MAX callouts exist. Nothing arms without limit, and none
is armed for an event rather than for a thread. Proved of the
callouts' program for any number of CPUs (callout_cap.lean,
`armed_capped`; under x86-TSO `armed_capped_tso`): a CPU's list holds
at most CALLOUTS_MAX callouts, so callout_set's and callout_cancel's
walks, masked and under the list's lock, make at most that many
trips. The instance's NCO = 4 callouts stand in for CALLOUTS_MAX
(`nco_capped`); that a listed callout is one of them is proved there
(`ranged_reach`). The count of two a thread is not enforced by code.

The masked sections are bounded. A callout segment runs masked from
its intr_disable to its intr_restore. From the service of its
ticket to past the unmask a CPU takes at most CALLOUT_SET_MAX = 22
+ 6 * CALLOUTS_MAX of its own steps in callout_set (a trip of the
walk six instructions), CALLOUT_CANCEL_MAX = 21 + 5 * CALLOUTS_MAX
in callout_cancel, and CALLOUT_RUN_MAX = 19 in a round of
callout_run_due, the callout's function one step; the pass unmasks
between callouts, so a round is a segment. Proved of the callouts'
program for any number of CPUs and on every schedule, whatever the
other CPUs do between the CPU's steps (callout_bound.lean,
`set_bounded`, `cancel_bounded`, `run_bounded`; the ranking is the
list from the cursor on, which no other CPU's step changes while
the section's CPU holds the lock, `list_other`).
CALLOUT_SECTION_MAX is the largest, the set's. Not proved: the wait
for the lock, masked, behind at most n - 1 tenures (the ticket
lock's order; scheduler/whole2_live.lean's tenure_bounded is of the
run queue's lock), and the function's own run, a wake or a kick
(arch/x86_64/hal/intr_off_max.lean has both as terms,
CALLOUT_SEG_MAX and KICK_MAX; the kick's rounds are one of
INTR_OFF_MAX's two hypotheses).

Callouts run exactly once, or not at all if cancelled, and
cancellation is synchronous: when cancel returns, the callout is not
running and will not run.

callout.c is generated from time/callout.lean (callout_set,
callout_cancel and callout_run_due; with callout_due, one program,
the core lock inlined, any number of CPUs), and what follows is
proved of that program. callout_glue.c is the trusted remainder: the
locks' storage, the stub's unlocked callout_due, the timer thread
and sleep_ticks (arch/x86_64/INVARIANTS.md has its line).
time/callout_thm.lean: a function runs
only past its deadline, on a callout that is disarmed and off every
list, inside its CPU's lock section (`fn_due`), and no two CPUs run
one callout's function (`fn_alone`); every list is in deadline order,
without repetition, of armed callouts that name its CPU (`listed`),
and an armed callout is on the list its cpu word names or in the
window of the lock holder moving it (`armed_listed`); where
callout_cancel returns the callout is disarmed, on no list, and no
CPU has popped it (`cancel_sync`); callout_set never finds its
callout armed (`set_unarmed`); two CPUs inside one list's section are
one (`lock_exclusive`). The model Relies on its caller for one thing,
stated as the test's claim word: a callout has one owner at a time,
who sets it only knowing it unarmed and cancels it only having set
it. Under x86-TSO (time/callout_tso.lean, by model/Lag.lean) the
same theorems hold of the state with the store buffers drained
(`callout_tso`), and a CPU has nothing pending at a lock acquire or
after a release (`callout_buffers_tso`): the plain loads made with
stores pending are of the CPU's own tick count and, under a list's
lock, of that list, which the lock keeps other CPUs from writing.
The tick stub's unlocked peek of the head and its deadline is a read
of any value in the model, and nothing is proved of its answer but
that the stub goes on. Owed: "exactly once" as a count, the bound.
Read against model/Havoc.lean (2026-11-12): its designated reads are
`.load`s of the program the C is emitted from, each replaced by a
`choose` below a bound proved of every x86-TSO state (`havoc_reachT`),
whereas time/callout.lean's pcs 7 and 10 are already `choose`s
standing for the trusted callout_due of time/callout_glue.c, so there
is no load to replace and time/callout_tso.lean's windows rightly
never meet them. Were callout_due emitted, pc 7 would be such a load,
the head `chead[cpu]` with the bound NCO + 1 (every head written is a
callout or NULL, an invariant `reachT_range` is shaped for), but pc 10
would not as written: `dl` holds `ticks + dt` and a CPU's ticks grow
without bound, so no bound holds of the deadline read, and the
model's `choose` below 8 is narrower than the C's read, harmless only
because no instruction or proof reads the answer `r`. So
time/callout_tso.lean should not cite the lemma now; it should when
callout_due is emitted, with pc 7 a havocked load and pc 10's read
modelled so that its bound is true (the comparison's answer chosen,
or the deadline's bound taken from the tick count's).

The monotonic clock never goes backwards, on any CPU, as seen by any
thread, including a thread migrated between CPUs.

Wall-clock adjustments affect only the wall clock. No scheduler,
callout, or timeout behaviour depends on the wall clock.
