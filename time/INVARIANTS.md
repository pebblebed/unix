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
if a callout may be due. That is the entire stub. It is the one stub in
the kernel that does more than acknowledge and wake, because the
scheduler's tick cannot depend on a thread being scheduled.

Timer thread: the interrupt thread that runs expired callouts. One per
CPU, pinned to it (scheduler/INVARIANTS.md, "Pinned thread"). Its
priority is the top one (time/callout_glue.c, TIMER_PRIO).

Callout: a function to be run no earlier than a given time, on a given
CPU, by that CPU's timer thread. Callouts are how the kernel implements
timeouts, nanosleep, and timers. Deadlines are in the CPU's own ticks.
Guard of a CPU's callout list: a core lock per CPU (class callout,
concurrency/LOCKORDER), taken with interrupts masked by the thread
arming on that CPU, by a thread cancelling from any CPU, and by the
CPU's timer thread, which pops each due callout under it.
A CPU's list is doubly linked and in no order, and no masked section
walks a number of its links that grows with the number of callouts
(2026-11-15; PLAN.md, X12c; until then the list was in deadline
order, and callout_set and callout_cancel walked it masked under the
lock, CALLOUTS_MAX links at most). callout_set links at the head.
callout_cancel unlinks through the callout's back link. The timer
thread's pass walks the list from the head and examines at most
CALLOUT_BATCH (16; proposed, the owner's to change) callouts in one
masked section; then it leaves its place in the list's cursor
(callout_scan[cpu]; the model's `cscan`), releases, unmasks, and
comes back to the cursor. The cursor survives what happens meanwhile
because the pass is the only walker of its list and the lock's
holders keep its place right: a cancel that unlinks the callout at
the cursor moves the cursor on first, and a set links at the head,
never ahead of it. A pass is as many sections as the list's length
over CALLOUT_BATCH, and one more for each callout it runs.
The hint (callout_min[cpu]; the model's `cmin`): with no order the
head says nothing of what is due, so the list keeps a word that is
no later than the deadline of any callout the pass is past, all of
them between passes. A set lowers it before it links; a pass sets it
to CALLOUT_NEVER where it starts and lowers it at each callout it
finds not yet due; before it returns, with the list walked to its
end, it reads the hint against the tick count under the lock and
makes another pass if the hint has been reached. A cancel leaves the
hint as it is: a cancelled callout's deadline costs one pass that
finds nothing due.
A callout's function runs outside that lock (2026-11-15; PLAN.md,
X12a (i)): the timer thread disarms the callout, names it in its
CPU's running word (callout_running[cpu]; the model's `crun`), reads
the function and its argument, takes a second preemption count,
releases the lock and restores the mask, calls the function, clears
the word, and gives the count back. The count is what keeps the
wait short: the function's wake makes its thread runnable at once,
and without it the woken thread ran on the timer thread's CPU before
the word was cleared, and its own cancel waited a slice for a timer
thread that could not run (the boot test's sleeper, 2026-11-15: 55
ticks for 50; the first landing of X12a (i) had that). A cancel that finds
its callout disarmed reads the arming CPU's running word under the
list's lock and, while it names the callout, releases, unmasks and
goes round. So when callout_cancel returns, the function is not
running and will not run, from whichever CPU the cancel came, as
before: that is what a sleeper woken elsewhere relies on when it
cancels its timeout (scheduler/sleepq.c; PLAN.md, decision 15). What
changed is where the wait is spent: unmasked, holding no lock, by
the canceller, where it was masked behind the list's lock. A
function runs on the timer thread, unmasked and holding no callout
lock; it may take a sleepq lock, must not block, and never follows
the callout's pointer (a sleeper's callout is on a stack that its
wake frees). A canceller holds no sleepq lock and is unmasked, or
its wait would be masked or a deadlock with a kick; a callout's
owner arms it again only after a cancel of it has returned.
The tick stub reads the hint without the lock (a core lock's
release may schedule, which a stub must not do) and posts if the
tick count has reached it: a low reading costs a handoff that finds
nothing due, and the timer thread's own check is under the lock.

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
The offset is the epoch (time/epoch.h, boot_epoch): the seconds since
1970-01-01 00:00:00 UTC the CMOS clock gave at boot. Nothing adjusts
it yet (no clock_settime, no adjtime).


Relies
------

The HAL delivers a periodic interrupt on each CPU at period T when
interrupts are unmasked, and a one-shot interrupt at a requested
deadline, no earlier than requested and no later than requested plus
TIMER_SLOP. (arch/INVARIANTS.md)

The HAL reads the CMOS real-time clock once at boot, on the boot CPU
before the other CPUs start, and hands its register bytes, of one
second, to epoch_seconds (arch/x86_64/INVARIANTS.md, hal/rtc.c,
trusted). The clock holds UTC of the years 2000 to 2099.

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
the EOI in one program ends within STUB_TICK_MAX (171) of its CPU's
own model steps, whatever the other CPUs do (arch/x86_64/INVARIANTS.md,
STUB_MAX, has what is read). The interrupt head includes this bound
via STUB_ANY_MAX in arch/x86_64/hal/intr_off_max.lean.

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
(threads/INVARIANTS.md, "Threads are capped": the boot's cap is at
most this compile-time maximum) at most CALLOUTS_MAX =
2 * THREADS_MAX callouts exist. Nothing arms without limit, and none
is armed for an event rather than for a thread. Proved of the
callouts' program for any number of CPUs (callout_cap.lean,
`armed_capped`; under x86-TSO `armed_capped_tso`): a CPU's list holds
at most CALLOUTS_MAX callouts. Since X12c that bounds no masked
section (none walks the list); it bounds a pass of the timer thread,
which is unmasked between sections of CALLOUT_BATCH callouts. The
instance's NCO = 4 callouts stand in for CALLOUTS_MAX
(`nco_capped`); that a listed callout is one of them is proved there
(`ranged_reach`). The count of two a thread is not enforced by code.

The masked sections are bounded, by constants that do not grow with
the number of callouts. A callout segment runs masked from its
intr_disable to its intr_restore. From the service of its ticket to
past the unmask a CPU takes at most CALLOUT_SET_MAX = 25 of its own
steps in callout_set, CALLOUT_CANCEL_MAX = 25 in a round of
callout_cancel (a cancel that waits for a function makes more than
one round, each a segment, unmasked between), and CALLOUT_RUN_MAX =
39 + 13 * CALLOUT_BATCH in a section of callout_run_due, which
examines at most CALLOUT_BATCH callouts, thirteen steps each, and
ends before a callout's function is called; the pass unmasks between
sections. Proved of the callouts' program for any number of CPUs and
on every schedule, whatever the other CPUs do between the CPU's
steps (callout_bound.lean, `set_bounded`, `cancel_bounded`,
`run_bounded`; the ranking is a function of the CPU's own pc and the
count of callouts its section has examined, and reads no list).
CALLOUT_SECTION_MAX is the largest, the pass's. Until X12c the
figures were 22 + 6 * CALLOUTS_MAX, 21 + 5 * CALLOUTS_MAX and 22: a
set's walk to its place, a cancel's walk to its callout, and a pass
that looked at the head only.
The wait for the lock is bounded too, behind at most n - 1 tenures:
a CPU that holds a ticket for a callout lock is inside the section
within CALLOUT_WAIT_MAX n = 6 + (n - 1) * (6 + CALLOUT_SECTION_MAX)
steps of the CPUs whose tickets are served before then, each for the
end of its spin (six steps at most once served) and its section, and
last itself for the end of its own spin (callout_wait.lean,
`lock_wait_bounded`; the ranking `wait_ranked` sums, over the CPUs
with tickets ahead, the section's rank or a spin and a section). So a
callout segment, mask to unmask, is within CALLOUT_SEG_MAX n = 4 + n
* (6 + CALLOUT_SECTION_MAX) (arch/x86_64/hal/intr_off_max.lean,
`callout_seg_eq`; the four are the instructions from the mask to the
ticket, read). The bound is in steps of the CPUs awaited, as the
scheduler's are; owed until X12c, when it was the ticket lock's
order by reading. In the build the kernel is, the lock-order
checker's wrappers run inside a segment's mask (PLAN.md, G8p, L2a):
with a record and a drop charged in each tenure ahead and the
waiter's own record at its entry, the wait is within CALLOUT_WAIT_OF
K n = CALLOUT_WAIT_MAX n + record + (n - 1) * (record + drop)
(callout_wait_c.lean, `lock_wait_charged`, of this program; the
charges are at the step into a section and at the step that advances
the owner word), and the wrapper's admission before the ticket is
at most ADMISSION_CALLOUT (concurrency/lockorder_cost.lean). The
pass's bound below (`pass_ends`) is of the model's steps and has no
term for the checker; it is on no masked stretch. A pass ends
(2026-11-16; PLAN.md, t1;
time/callout_pass_thm.lean, `pass_ends`): one call of
callout_run_due on a CPU whose tick count is below CALLOUT_NEVER
returns within CALLOUT_PASS_MAX n = (CALLOUTS_MAX + 1) * (57 +
CALLOUT_WAIT_MAX n) steps of the CPUs it waits on (its own, and in
each section's lock wait those of the CPUs served first), whatever
the other CPUs arm and cancel meanwhile: a set links on the setter's
own list and a cancel only unlinks, so nothing joins the pass's list
(`list_step`); with the list's length L at the call it is (L + 1) *
(57 + CALLOUT_WAIT_MAX n) (`pass_ends_len`). The hypothesis is
needed: with the tick count at CALLOUT_NEVER every pass finds the
hint reached and goes round for ever (time/callout_sim.py `never`).
The ranking pays a section for each callout passed, L + 1 sections;
on executions a pass is at most L / CALLOUT_BATCH + D + 1 sections
for D due (time/callout_sim.py), which is not proved. The function's
own run, a wake or a kick, is no longer in a masked section.

Callouts run exactly once, or not at all if cancelled, and
cancellation is synchronous: when cancel returns, the callout is not
running and will not run.

callout.c is generated from time/callout.lean (callout_set,
callout_cancel and callout_run_due; with callout_due, one program,
the core lock inlined, any number of CPUs), and what follows is
proved of that program. callout_glue.c is the trusted remainder: the
storage of the locks, the running words, the cursors and the hints,
the stub's unlocked callout_due, the timer thread and sleep_ticks
(arch/x86_64/INVARIANTS.md has its line).
time/callout_thm.lean: a function runs
only past its deadline, on a callout that is disarmed and off every
list, named by its CPU's running word, outside every lock section
(`fn_due`; before 2026-11-15, inside its CPU's lock section); no two
CPUs have one callout popped at once, from its unlink to the
clearing of the running word (`fn_alone`), and through that window
past the exchange the word names it (`run_named`); every list is
without repetition, of armed callouts that name its CPU (`listed`;
until X12c also in deadline order, which nothing reads now), with
each callout's back link the callout before it outside a lock
holder's window (`back_links`),
and an armed callout is on the list its cpu word names or in the
window of the lock holder moving it (`armed_listed`); where
callout_cancel returns the callout is disarmed, on no list, and no
CPU has it popped (`cancel_sync`: the statement as it was, the
popped window now reaching past the lock's release to the clearing,
and the proof the cancel's reading of the running word,
`Inv.no_run`, where it was the lock); at the test that sends a
cancel round the callout is disarmed, and if the word read did not
name it no CPU has it popped, so a round is made only while a
function may still be running (`cancel_round`); a re-arm stores
into a callout that is disarmed and that no CPU has popped
(`set_fresh`), so a function of an earlier arming never runs beside
a later one; callout_set never finds its callout armed
(`set_unarmed`); two CPUs inside one list's section are one
(`lock_exclusive`). New with X12c: a cancel that finds its callout
armed finds it on the arming CPU's list (`cancel_found`) and unlinks
it there with no walk; while no pass has a list in hand its cursor
is null or a callout on the list, so a pass resumes at a listed
callout whatever was set or cancelled while it was unmasked
(`cursor_listed`); between passes the hint is no later than the
deadline of any listed callout, or that deadline is CALLOUT_NEVER or
later (`hint_low`); and a due callout is still run: where
callout_run_due decides to return, under the lock, no listed callout
was due at the tick count it read (`run_due_clean`). A due callout is run by
the pass (`due_run`, time/callout_pass_thm.lean): a callout due at
its CPU's tick count when callout_run_due is called is off that CPU's
list when the call returns, popped and its function called by the
call or unlinked by a cancel; one pass, since in the model nothing
falls due or joins the list while its CPU is in its pass (the kernel's
tick stub may advance the count between two sections, which is the
second pass time/callout_sim.py allows and the model does not have). What a cancel racing a function may see: the
callout armed, and it unlinks it (the function will not run); or
disarmed with the word naming it, and it waits; or disarmed with
the word not naming it, and the function has returned. It never
returns while the function runs. The cancel's wait ends (2026-11-16;
time/callout_round.lean): the timer thread clears the running word
within CALLOUT_POP_MAX = 16 of its own steps from its pop, the
function's call one of them (`pop_bounded`; 15 + F for a function of
F steps); a cancel's round is seventeen of its own steps at the
least (`rounds_le`), and once the callout is disarmed and no CPU has
it popped the cancel goes round once more at most (`after_clear`,
over `run_inv`: a running word names only a callout its CPU has
popped); so if the function returns within F steps of an execution
the cancel goes round at most (F + 16) / 17 + 1 times
(`cancel_rounds`, F the named hypothesis). For the kernel's two
functions F is a wake (sleep_ticks': sched_wake) and a kick (the
timeout's: sleepq_kick, round at most twice between two clearings of
its thread's mark, scheduler/sleepq_kick.lean), joined by reading,
not by a theorem over the two programs. The model Relies on its caller for one thing,
stated as the test's claim word: a callout has one owner at a time,
who sets it only knowing it unarmed and cancels it only having set
it. sleep_ticks follows it since 2026-11-15: it cancels its stack
callout, unmasked, after its wake and before its frame dies (it did
not cancel before; under the lock that was sound, and outside it the
frame would die with the running word still naming it). Under x86-TSO (time/callout_tso.lean, by model/Lag.lean) the
same theorems hold of the state with the store buffers drained
(`callout_tso`), and a CPU has nothing pending at a lock acquire or
after a release (`callout_buffers_tso`): the plain loads made with
stores pending are of the CPU's own tick count and, under its own
list's lock, of that list (its head and hint, and the links, back
links and deadlines of the callouts on it), which the lock keeps
other CPUs from writing.
The tick stub's unlocked peek of the hint is a read
of any value in the model, and nothing is proved of its answer but
that the stub goes on. Owed: "exactly once" as a count, the bound.
Read against model/Havoc.lean (2026-11-12, again 2026-11-15): its
designated reads are `.load`s of the program the C is emitted from,
each replaced by a `choose` below a bound proved of every x86-TSO
state (`havoc_reachT`), whereas time/callout.lean's pc 7 is already a
`choose` standing for the trusted callout_due of
time/callout_glue.c, so there is no load to replace and
time/callout_tso.lean's windows rightly never meet it. Were
callout_due emitted, pc 7 would be such a load, of the hint
`cmin[cpu]`; no bound holds of the value read but CALLOUT_NEVER
(`Inv.minLe`), and the model's `choose` below 8 is narrower than the
C's read, harmless only because no instruction or proof reads the
answer `r`. So time/callout_tso.lean should not cite the lemma now;
it should when callout_due is emitted.

The monotonic clock never goes backwards, on any CPU, as seen by any
thread, including a thread migrated between CPUs.

Wall clock. CLOCK_REALTIME is boot_epoch seconds plus the boot CPU's
ticks since the timer started (proc/sys.c, clock_ns), at the tick's
resolution T; the epoch is read just before the tick count's zero,
so the clock is the CMOS clock's second at boot plus the time since,
within a second at boot. boot_epoch is written once, before
smp_start, and never again, so the wall clock never goes backwards,
as the monotonic clock does not (the same ticks). epoch.c is
generated from time/epoch.lean, and of its program, epoch_seconds,
what follows is proved: from any bytes it ends and writes no memory
(`epoch_tr`); for bytes that decode (BCD or binary, 12- or 24-hour,
by register B) to a date of the years 2000 to 2099 with its month,
day, hours, minutes and seconds in range, its result is POSIX's
seconds since the Epoch of that date (`epoch_calendar`, against
`posixSeconds`, POSIX's formula, over the Gregorian `monthLen`). Not
proved: that the bytes are of one second (hal/rtc.c, trusted), and
anything of bytes that are not a date (some value, the program
ends).

Wall-clock adjustments affect only the wall clock. No scheduler,
callout, or timeout behaviour depends on the wall clock.
