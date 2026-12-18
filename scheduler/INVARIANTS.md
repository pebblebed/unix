Scheduler invariants.


Definitions
-----------

Runnable: a thread that is not blocked and is not currently running.
Runnable threads live on exactly one run queue (see the conservation
guarantee in the root INVARIANTS.md).

Running: a thread currently executing on a CPU.

Priority: a thread's effective priority as defined in
concurrency/INVARIANTS.md (base priority raised by lending). A lower
numeric value is a higher priority. Within a priority, threads are
peers. Interrupt
threads are assigned priorities by policy, in this directory, above
every user thread; the ordering among them (the timer thread above the
network thread, say) is set here and nowhere else. The hardware's
interrupt priorities play no part in it.

A stub wake wins the BLOCKED to WAKING transition and pushes the
thread onto the target CPU's wake list. It sets need-resched locally
or sends the target a reschedule IPI. It takes no lock.

Run queue lock: the core lock on each CPU's run queue, lock class rq
in concurrency/LOCKORDER. Taken by that CPU's scheduler, and by
another CPU's idle thread when stealing.

Pinned thread (PEB-1252). The creator records its CPU in pinned_cpu
under the same interrupt mask as the first enqueue. This pointer
stays fixed for the thread's lifetime. An unpinned thread has NULL.

The winner of the wake CAS uses pinned_cpu if set, even when a
lock release, sleep queue or timer wakes the thread from another
CPU. sched_stub_wake pushes and signals the same CPU. Only that CPU
drains its wake list and remainder. A pinned thread therefore never
appears on another CPU's wake list.

Each CPU has a stealable queue (index cpu) and a pinned queue
(index MAX_CPUS + cpu). On creation, drain and yield, enqueue_here
panics if the current CPU differs from a non-null pinned_cpu. It
links a pinned thread only on that CPU's pinned queue. A lender
can change the level within a queue only. The loop picks from its
own pinned queue first and steals only from stealable queues.
Thus only the home CPU can switch to a pinned thread.

The scheduler model allows either queue on enqueue and any wake
destination (whole4.lean). The pin narrows those choices. The
local decisions are proved in hal/masked_ends.lean (bind_pin) and
hal/stub_post.lean (wake_destination). Keeping the pointer fixed
between them is trusted C.

Interrupt threads rely on sharing their stub's CPU and interrupt
mask even after a handler blocks (time/handoff.lean). Only boot
exercises pin threads below the top priority.

Idle thread: one per CPU, created from the boot context, the record
embedded in the CPU's CCB (ccb.h, idle_thread) on the boot stack: the
one thread not from the thread cache, with no turnstile since it never
blocks. Never on a run queue or wake list, never blocked; its state
word stays RUNNING and it is run only when sched_pick finds nothing. The thread-table
invariants' "RUNNING threads have one owner" hold with its CPU as the
owner. Its initial RUNNING is the one state write outside the proved
transitions: sched_init stores it on a CPU that is already running
that context, before the CPU takes interrupts and before any other
CPU can name the thread.

Run queue: per CPU, a FIFO per priority level, heads and tails in the
CPU's block (an array indexed by cpu * NPRIO + level until the CCB
exists) and links in the thread. NPRIO is bound per architecture.

Timeslice (TS): the longest a thread runs before the scheduler
reconsiders. A fixed constant: SLICE_TICKS periods of the tick, T
each (time/INVARIANTS.md), since the tick's stub sets need-resched
when that many ticks have found the same thread running
(scheduler/sched.c, sched_tick, SLICE_TICKS = 5); one period where the
thread is the idle thread, whose loop enters the scheduler after
every interrupt. This file wrote T for both until 2026-11-11, which
understated the slice by the factor SLICE_TICKS.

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
correct under the run queue lock, and each completes in a bounded
number of steps. Core lock sections are bounded by CORE_MAX, and
spinning on one by (number of CPUs) times CORE_MAX.
(concurrency/INVARIANTS.md)

Priority is lent. Every thread's effective priority is maintained as
defined in concurrency/INVARIANTS.md, so the holder of a lock that a
higher-priority thread sleeps on runs at least at that priority, or
a thread of at least that priority is on its way to lend it.
(concurrency/INVARIANTS.md)

Checked core locks. On the paths that return, a CPU holding a
run-queue lock takes no other core lock, so the lock is the newest
entry of its record when released.
(concurrency/INVARIANTS.md, the end of "Rank order")

Wakeups are not lost. Every wakeup results in the thread being inserted
on some run queue. (concurrency/INVARIANTS.md)

Return from interrupt honours need-resched. If a stub marks the CPU as
needing to reschedule, the HAL's return from interrupt enters the
scheduler before resuming the interrupted thread, unless the
interrupted code had preemption disabled, in which case the scheduler
is entered when it re-enables preemption. (arch/INVARIANTS.md,
concurrency/INVARIANTS.md)


Guarantees
----------

scheduler/Guarantees.lean indexes these, in the root Guarantees.lean's
form: each backing theorem restated, its instance and trust, what no
theorem covers, and the status of each.

WHAT THE SCHEDULER PROMISES UPWARD (one page; G8p, Part 2, L4,
2026-11-28). For whoever builds on the core: the adaptive lock's
contract, the lending lock, a seal. Every statement here is of
scheduler/whole4.lean's program, the loop the kernel runs with the
kernel's enqueue (sched_enqueue_lent) at its three sites, on n <=
NCPU CPUs, twelve threads, NPRIO = 4, lending off, unless it says
"of the loop before". SINCE THE LENDING SWITCH (Linear PEB-1099,
2026-12-04) THE KERNEL LENDS: beside this loop, a thread that
blocks on an adaptive lock requeues the thread it lends to
(lend_changed, sched_relevel, sched_requeue_lent), which no
program of this page has. So each statement here is of the kernel
only as far as it does not depend on who else takes a queue's
lock; "With lending on", below, says which do.
WHAT THE LENDING SWITCH LEFT UNPROVED OF THE TWO TOGETHER, AND
WHAT IS NOW PROVED (Linear PEB-1171; the gap written 2026-12-04,
true from the switch on and not said till then; closed for the
queues' lists 2026-12-05). That the run queues' lists stay well
formed and no thread is in two of the queues' hands was proved of
the loop ALONE (this page's statements, by the loop's refinement to
the one before it) and of the requeue's own test ALONE
(runqueue3_thm.lean), and by nobody of the loop and a lender
running TOGETHER, which is what the kernel runs. IT IS NOW A
THEOREM OF THE TWO TOGETHER, at no more than NCPU = 4 CPUs, NWORK
= 8 worker threads, NPRIO = 4, any number of lenders
(whole4_lh.lean, queues_sound; the paragraphs below say how). What
remains unproved of the two together: more than four CPUs (the
kernel's MAX_CPUS is 8; PEB-1177); what the six do not say at an
enqueue's release (below); and the bounds and liveness theorems listed
below as "of the loop alone", each with its issue. (The kernel's figures
with a lender are landed, 2026-12-14: PEB-1165, below.)
The joint system is scheduler/whole4_la.lean (n CPUs of the loop,
m lenders on the requeue's path, one store). Proved of it so far:
a lender stays on that path (lpath_reach); and the queues' LOCKS
are sound of the two together (whole4_lt.lean, jsafe_reach: the
loop's own lock invariant over the CPUs and the lenders as n + m
parties), so a lender inside a queue's section and a CPU of the
loop inside a section of the same queue never coexist, nor two
lenders (lender_excludes, lenders_exclude). For the pass's bound
with lenders (PEB-1165) whole4_jf.lean has the facts the ranking
reads, of the joined system: bases are levels, saved contexts
resume at the entry, the wake links (jlink), every outstanding
ticket held by a CPU or a lender (jcovered), and a served lender's
rank positive, at most 69 and falling at each of its steps
(lender_work). The bounds built on them are stated in
whole4_jq.lean (a pass, an enqueue outside a pass and a lender's
call, each at n + m parties, with a build's `core` at least a
lender's tenure, 69) and PROVED, in their symbolic constants:
whole4_jl.lean's joint_pass_bounded and joint_work_bounded,
whole4_jw.lean's lender_call_bounded, and that a pass ends under a
fair schedule of CPUs and lenders (whole4_jy.lean's
joint_schedule_fair, in SCHED_MAX_L, a lender's tenure and nothing
charged), and that the drain is over within DRAIN_MAX_L (n + m)
(joint_drain_bounded; PEB-1183). COUNTED IN THE KERNEL'S STATED BOUNDS
SINCE 2026-12-14 (PEB-1165). The kernel's instance is whole4_jh.lean:
the pass, the enqueue outside a pass and a lender's call with the
lock-order checker's steps witnessed at a CPU's steps and at a lender's
(joint_checked_pass_bounded, joint_checked_work_bounded,
lender_checked_call_bounded), in the checked build's costs with a
tenure's `core` 69 (CHECKED_L) and, for a lender's own lent admission,
LEND_K. INTR_OFF_MAX, the pass's bound and their figures
(arch/x86_64/hal/intr_off_max.lean; "Bounds", below) are of the loop
with a lender for every CPU, n + n parties at a queue's lock. THAT COUNT
IS TWO-FOLD: a CPU is a party once in its pass and once lending though
it is never both at once, so the pass's figure is about twice what the
kernel can do. It is taken as it is (the owner, 2026-12-14); the tighter
count is PEB-1188.
PROVED of the loop with lenders, at the same four numbers, in the
plain lock's constants with a lender's tenure for a ticket's
(LPLAIN) and nothing charged for the lock-order checker, each on
the schedules of a discipline over CPUs and lenders:
the tick's three, that a CPU is at its drain within ENTER_MAX_L
(n + m) TS steps of those it waits on (whole4_jr.lean, the
discipline jtick; whole4_js.lean's joint_enter_bounded,
joint_arrival_bounded, joint_enter_fair; PEB-1180);
root liveness' six, that while a CPU's queue has a head and the
CPU has claimed none those it waits on take at most LIVE_MAX_L
(n + m) TS steps, that a thread just claimed is RUNNING, and that
the pop holds the head of the best list that is not empty
(whole4_jt.lean, the discipline jsched; whole4_ju.lean and
whole4_jv.lean; PEB-1179);
and the reschedule interrupt's five, that a CPU with a thread
listed has its clock running or is in its drain and is at its
pass's entry within SCHED_MAX_L (n + m) + IPI + WORK_L (n + m) + 1
steps of those it waits on (whole4_jx.lean, the discipline
jresched; whole4_jz.lean; PEB-1179). scheduler/Guarantees.lean
cites them in four rows: Liveness, Wakeup latency, Wake lists are
drained, The tick brings a CPU to the scheduler.
READ BESIDE THESE FOURTEEN, NOT PROVED: that the kernel's
schedules are the three disciplines' (the tick; smp_online() at
least 1; the reschedule interrupt delivered within IPI_MAX); that
a CPU's clock may count a lender's steps (a lender of the model is
a party of its own; the kernel's is a CPU inside the lender's
bracket, so the kernel's instance is m = n); and the count of
n + m parties at a lock where the kernel has at most n, an
over-count of about twice; and that the kernel's lender is the
model's, which makes one add to a lending count and then its
call, where the kernel's lock (concurrency/lend.c) makes two
adds before one call when a loan replaces a worse one, and
calls having made none when the loan in place is as good
(PEB-1192). Of the lists, WHAT IS
PROVED (PEB-1171) is written down in the joined system's own
terms as definitions (whole4_lq.lean, QueuesSound:
the lists are lists, tail word and back links with them; the
membership words say where a thread is,
outside two named windows; a lender about to unlink has its thread
on the list its words name; an enqueue's thread names no queue and
is on no list before the exchange; RUNNABLE is on a list, popped or
being moved; no thread in two hands) and concluded of every
reachable state by whole4_lh.lean's queues_sound. THE ROUTE, in
two sentences: every reachable state of the loop with lenders is
related (R, whole4_lr.lean) to a state of runqueue3's own program
in which a CPU of that program, a "seat", stands for each thing the
loop is doing at the queues and the lenders are themselves, and
that state has runqueue3's invariant, kept step by step by
runqueue3's own step theorem (whole4_lj.lean, rel_jreach); the six
statements are then that invariant's clauses read through the
relation (whole4_lh.lean). The related state is a state HAVING the
invariant and is not claimed reachable in runqueue3's own system.
THE FILES: whole4_ls (the loop's three enqueues and its pick are
runqueue3's text, decided), whole4_lv (the store as runqueue3's
program sees it), whole4_lo, _lp, _ly, _lz, _lw, _li (facts of the
loop's locals and a typing of thread ids, of every reachable
state), whole4_lx (the invariant survives giving a seat the loop's
locals at a pick's or an enqueue's first pc, and moving a seat's
place to a seat at rest), whole4_lf, _ll, _lc, _le, _lb, _lk (a
case for each of the loop's 284 pcs and for a lender's step and
call), whole4_w and whole4_lg (the wake list's words, an invariant
in step form, and which threads the wake lists hold), whole4_lj and
whole4_lh (the two theorems). WHAT THE SIX DO NOT SAY: one of them
was changed before it was proved (whole4_lq.lean, "Changed"): an
enqueue has its thread "in hand" up to its RUNNABLE store and no
longer through its release, one pc on, where runqueue3's invariant
says nothing; so at an enqueue's release the six do not say that no
second enqueue, pick or lender has the same thread (the queue's
lock excludes it: read, not proved). ONE PART IS NOT READ OFF THE
RELATED STATE: that an idle thread is never RUNNABLE is proved of
the loop itself (idle_state), the related state's view of the store
erasing those words. A RUNNING THREAD, A WAKE'S HAND AND THE WAKE
LISTS: that no thread is in two of these, or in one of them and at
the queues, is A THEOREM too, at the same four numbers
(whole4_lu.lean's four statements in the loop's own words;
whole4_lm.lean, one_place_all: each place has a seat of the
related state that owns the thread, and an owner is one seat). It
is AT MOST one place, but for the three overlaps whole4_lu.lean
names. AT LEAST one is A THEOREM too, at the same numbers
(whole4_lu.lean's P5 and P6; whole4_lm.lean, placed_all): a
thread that is not an idle thread and is WAKING is in a wake's
hand, on the wake lists or in a woken thread's enqueue (an
arrival's, a drain's); RUNNING, it is held by a CPU, in a pick's
hand after its claim or in a yielded thread's enqueue; and one
that is BLOCKED is in no place. (placed_all's P5 names two more
places for a RUNNING thread, which the machine never uses for
one; whole4_jc.lean's SomewhereTight is P5 without them, and
whole4_je.lean's stated_all has both: PEB-1178.) THE STATE WORD
FROM THE PLACE is A THEOREM too, at the same numbers
(whole4_jc.lean's statements; whole4_je.lean, by its own
induction over the joined system's steps): a thread a CPU holds
is RUNNING (whole4_lm.lean, held_running), and so is a thread
in a pick's hand past its claim (pop_running); a thread in a wake's
hand or on the wake lists is WAKING (wake_waking); a thread in
an enqueue's hand is WAKING in a woken thread's enqueue and
RUNNING in a yielded thread's, up to that enqueue's store of
RUNNABLE (enq_state); and a booted CPU's idle thread is RUNNING,
its CPU running it or a worker (idle_running: of a CPU past its
boot's store of that word, and nothing before it), so every
thread in a booted CPU's slot is RUNNING (slot_running). With
the six's fifth statement
for RUNNABLE: a thread that is not idle is in at least one place
unless BLOCKED and, but for the three named overlaps, in at most
one. Not "exactly one". That a drain's wait on a pending wake link
ends is not part of this (wakebatch_irq.lean, spin_awaits; "Stub
wake is safe and bounded" below; PEB-1174).
Also of the loop alone, each one:
(not the checked pass's bound as the kernel states it, nor INTR_OFF_MAX,
nor a ticket's tenure: those are of the loop with lenders since
2026-12-14, PEB-1165, above;)
the drain's takes and the count of passes a listed thread waits
through (PEB-1183; the drain's own bound with lenders is
whole4_jy.lean's joint_drain_bounded, DRAIN_MAX_L (n + m));
and the x86-TSO twins (PEB-1182).
THE BOUND BY LEVEL is A THEOREM of the two together
(whole4_jp.lean's statements, whole4_jk.lean: joint_prio_bounded,
joint_prio_bounded_top, joint_prio_fair, joint_leaves; PEB-1181),
of ONE STAY of a thread on one list: while it stays, those its
CPU waits on, CPUs and lenders, take at most PRIO_MAX_L (n + m)
TS R A steps, R the threads ahead of it in the lists as they
stand and A the links still to be made into better lists by an
enqueue or a requeue, a hypothesis that nothing bounds; on a
pinned queue at level 0 with no budget. A pop ends a stay and so
does a lender's unlink of the thread, after which it is at a
tail: NO BOUND ON A THREAD'S TOTAL WAIT ACROSS REQUEUES
(PEB-1190). A lender goes on to its unlink only if the level it
computed is not the thread's qlv at its test
(joint_move_differs), and nobody rewrites that qlv before the
lender's own store of it (move_stable): a lender never links a
thread into the list it took it from (requeue_other_list;
PEB-1190's first piece), and the thread is on the list it linked
it into up to its release of the queue's lock (moved_on_list).
Outside the windows a queued thread's list is its lent level's
(lent_is_list, with whole4_jo.lean's joint_lent_on_list).
Bounds are in steps of the CPUs waited on, by
name; scheduler/Guarantees.lean restates each theorem in full.
Not a seal: nothing here hides the program from a proof above it.

Bounds, by their symbolic names.
  S       a whole pass, drain to return. SCHED_MAX n in the model's
          own steps (whole4_live.lean, schedule_bounded); SCHED_MAX_CL n
          n in the kernel's build, the lock-order checker's work counted
          and a lender beside every CPU, of a kernel that has not
          panicked (whole4_jh.lean, joint_checked_pass_bounded);
          SCHED_MAX_C n of the loop alone (whole4_pass.lean,
          checked_pass_bounded). For any build's
          charges with a tenure's cost `core` a parameter:
          SCHED_MAX_OF K n (pass_bounded).
  CORE    a run-queue lock's tenure as those behind see it; a ticket
          is released within n * CORE (whole4_fair.lean,
          tenure_bounded).
  DRAIN_MAX n   the drain alone (drain_bounded).
  WORK n  one stretch of a thread's own code that the tick finds a
          CPU in, an enqueue outside a pass included (loop_irq4.lean;
          whole4_live.lean, work_bounded, for a build's charges).
  ENTER_MAX n TS = S + TS + WORK n + 1: a CPU anywhere is at its
          pass's entry, on the tick's schedules (enter_bounded).
  LIVE_MAX n TS = 2 S + TS + WORK n + 1: the root bound, below.
  IPI     the reschedule interrupt's delay, a parameter of its
          discipline: a CPU sent a wake, or with a listed thread, is
          at its pass's entry within S + IPI + WORK n + 1
          (loop_ipi4.lean).
  F       where every CPU steps in every F steps, a pass is over
          within F * S steps of all CPUs (schedule_fair). No theorem
          bounds F of the hardware.
  INTR_OFF_MAX n   the longest masked stretch. At four CPUs the
          default burst dominates (138 964 steps). Paths through
          the scheduler cost at most 61 345. The pass accounts for
          58 254 with compiler headroom in the checked costs of
          wrappers and sched_enqueue_home's qback and worse_picks
          outside the lock (arch/x86_64/hal/intr_off_max.lean, pass_eq
          and chain_bounded). The SCHED_MAX figures use source steps.
Liveness. While a CPU's queue has a thread its running thread yields
to (the running thread's own level or a better one; any level if
the CPU runs its idle thread), that CPU claims a thread that was
runnable within LIVE_MAX n TS, or the queue is emptied of such
threads by other CPUs' picks; the thread claimed is the head of
the best level's list that is not empty, the lists read under the
queue's lock, and its level is within the pass's limit
(root_live4.lean: claim_bounded, pick_best, pick_within, pick_none,
claimed_running; whole4_limit.lean: limit_is, what the limit is).
Those are of the loop alone; with lenders beside it their twins are
proved, with LIVE_MAX_L (n + m) TS and the goal by the limit a pass
READ (whole4_jv.lean, whole4_ju.lean: joint_claim_bounded,
joint_pick_best, joint_pick_within, joint_pick_none,
joint_claimed_running; PEB-1179, PEB-726), and the head is
then neither the oldest thread nor always the best by lent level
(PEB-1176). On
the tick's schedules, which the kernel's are read to be, not proved.
A queued thread of a worse level than its CPU's running thread
waits for it, by design (strict priority), and since the pick
limited by level (PEB-726) that is the proved program's own rule:
this bound and the next are not given it.
By level, of this loop (whole4_prio.lean, since 2026-11-30): a
thread queued at a level of one CPU's queue, R threads ahead of it
at that level or better, is popped by a pick within
PRIO_MAX n TS R A = (R + A + 2) * (LIVE_MAX n TS + 1), A a budget of
arrivals at better levels, no thread below its level counted
(prio_bounded, prio_bounded_top, prio_fair; "A thread is popped
within a bound of its level and better", below, has what each
assumes). Starvation freedom among peers is its case A = 0.
NOT promised of this loop: how many passes a listed thread waits
(whole3_pass's passes_bounded), and the peers' bound with requeues
beside it (whole3_q's): theorems of the loop before only (L3b, cut).
Conservation, of every reachable state (whole4_thm.lean): a RUNNABLE
thread is on exactly one FIFO and a thread on a FIFO is RUNNABLE or
at its enqueue's last store (runnable_queued, queued_runnable); a
WAKING thread is held by one waker, list or drain (waking_held,
listed_waking); the queues are disjoint and so are the lists
(queues_separate, lists_separate); a queue's lock has one holder
(lock_exclusive); the thread whose context a CPU is on is RUNNING,
a CPU's `current` names a RUNNING thread, and a worker is owned
(run, picked or switched to) by at most one CPU (context_running,
current_running, owner_unique); the idle thread is RUNNING and on
no queue or list (idle_honest). The same under
x86-TSO with a switch's save buffered (loop_tso4.lean, the twins;
resume_saved, pending_running).
What thread_self is. thread_self() reads this CPU's `current` (one
masked load: THREAD_SELF_MAX). The scheduler's promise about that
word is those three: at every reachable state a CPU's current names
a thread whose state is RUNNING, the context the CPU is on is that
of a RUNNING thread, and no worker is owned by two CPUs. With the
switch (ctx_switch, trusted asm: the code that resumes is the thread
whose context was loaded) it follows that a thread reading
thread_self reads itself, and that two CPUs running at once are two
threads. That following is an argument through the trusted switch,
not a theorem of one program.
Who takes what from here.
  The lock's convention "CPU c runs thread c + 1"
  (concurrency/adaptive_contract.lean; PEB-1123, piece 5) stands for
  exactly the last paragraph: `self` at a section's compare-and-swap
  is thread_self's answer, and "two CPUs are two threads" is
  owner_unique. The join is not a theorem: the lock's programs and
  this one are two programs, and the switch between them is the
  trusted line.
  `LendingOwes.lent` (the same file) reads: while a lock has a
  sleeper and a holder off its CPU and able to run, the holder is
  claimed within lendD R T, R the threads able to run at or above
  the best sleeper's effective priority. It was proved of the
  lending lock's own program (lending_lent, deleted with that lock
  at the hand-off switch, PEB-1144), in which this loop is not, and
  is OWED of the hand-off lock the kernel runs since (PEB-1192;
  concurrency/INVARIANTS.md, "The adaptive lock's contract"). From
  here it can take: the claim within
  LIVE_MAX n T of the head of the best list (above); a pop of a
  thread queued at a level within PRIO_MAX n TS R A, nothing below
  that level counted (whole4_prio.lean, prio_bounded); and that the
  enqueue files a thread at the level its counts say, read under the
  queue's lock (runqueue3_thm.lean, runqueue3_lent.lean). The
  lending lock's bound was JOINED to prio_bounded's (PEB-1138,
  lending_joined) over a joint run in which the holder's return is
  taken only with the pop of its thread, under an interface ASSUMED
  (JoinAssumes: the return is the pop, ctx_switch; the holder's
  thread queued at the level lent, sched_requeue_lent; the tick and
  the counts R and A); that join was deleted with the lending lock,
  and the hand-off lock has none yet (PEB-1142). The scheduler's
  side of it stands (whole4_prio_from.lean: prio_bounded_from,
  queued_reached); what is left is in "A thread is popped within a
  bound of its level and better" below and in
  concurrency/INVARIANTS.md, "The adaptive lock's contract". It CANNOT
  yet take the requeue beside the pass (whole3_q's family is of
  runqueue2.lean's sched_requeue, a model's: no C is printed from
  it): that lemma was the lending
  switch's to bring and the switch (PEB-1099, 2026-12-04) was made
  WITHOUT it, on the owner's word; it is proved since
  (whole4_jl.lean, below). RQ_UNDER is re-stated for a lender (PEB-1099,
  2026-12-04; concurrency/LOCKORDER, "Lending"): a lender, inside
  its bracket (scheduler/lender_prims.h: masked, ccb.lender set;
  S6), may take a queue's lock over RQ_UNDER_LENT = 2 sleep-queue
  locks, a pass keeps RQ_UNDER = 1 and its bound. A lender's hold
  of a queue's lock is MASKED since S6, so it is the requeue's
  section (requeue_section_bounded) and the checker's steps and no
  stub's; a pass's wait for a queue lock a lender holds is in
  whole4_jl.lean's joint_pass_bounded, in symbolic constants, and
  in the kernel's figures since 2026-12-14 (whole4_jh.lean;
  PEB-1165).

WHAT THE KERNEL RUNS, AND WHAT THE LOOP'S THEOREMS ARE OF (PLAN.md,
G8p). Since 2026-11-16 the kernel's home enqueue is
sched_enqueue_lent (runqueue3.c, emitted from runqueue3.lean; "Queued
at the level lent" below), at its three callers: the drain's trip,
the finish and make_runnable_here. The loop with that enqueue at its
three sites is scheduler/whole4.lean's program, 284 instructions.
Of it, since G8p's second part (2026-11-28):
  PROVED OF THE RUNNING TEXT. (1) It refines the loop before it:
  every state it reaches projects onto a state whole3.lean's program
  reaches, the same lock words, queues, wake lists, thread states and
  per-CPU words (whole4_r.lean, `refines`; for every assignment of
  the levels not yet computed, `refines_all`; "The loop refines the
  loop before it", below). (2) So where a thread is: whole3_thm's
  twelve statements at this program's pcs (whole4_thm.lean; "Switches
  publish late", below). (3) A pass is bounded, in the model's steps
  and in the default build's, the lock-order checker's work inside
  the pass and inside the tenures it waits behind counted
  (whole4_live.lean, `pass_bounded`, `schedule_bounded`;
  whole4_pass.lean, `checked_pass_bounded`; "The scheduler is
  bounded", below). (4) One enqueue outside a pass is bounded the
  same way (`work_bounded`): make_runnable_here's.
  (5) Since G8p's L3 (2026-11-28) the liveness family is of it too,
  each statement as whole3's was and at this program's pcs, in the
  model's own steps (nothing charged for the checker; the checked
  pass is (3)): the pass's ranking, the drain's and a tenure's
  bounds, that someone is always waited on, and the pass under a
  scheduler (whole4_fair.lean: `ranked`, `drain_bounded`,
  `tenure_bounded`, `waits`, `schedule_fair`); the tick brings a CPU
  to its drain (loop_irq4.lean: `enter_bounded`, `arrival_bounded`,
  `enter_fair`; loop_mark4.lean, `marked_bounded`); the root
  guarantee (root_live4.lean: `claim_bounded`, `claim_from_work`,
  `claim_in_pass`, `claim_fair`, `claimed_running`, `pick_best`);
  the reschedule interrupt (loop_ipi4.lean: `wake_enter_bounded`,
  `listed_enter_bounded`, `wake_enter_fair`); and x86-TSO with a
  switch's save buffered (loop_tso4.lean: `loop_tso`,
  `resume_saved`, `pending_running` and the twelve twins;
  whole4_live_tso.lean: the three bounds and `schedule_fair_tso`).
  At n = 4: SCHED_MAX 4 = 4 908, DRAIN_MAX 4 = 3 499, a tenure 212,
  WORK 4 = 226, ENTER_MAX 4 TS = 5 135 + TS, LIVE_MAX 4 TS = 10 043 +
  TS (25 more in SCHED_MAX since the pick's limit, LIMIT_MAX =
  7 + 6 * (NPRIO - 1), PEB-726; the loop before's were 5 748,
  4 059, 265, 259, 6 008 + TS and
  11 756 + TS: this ranking is the tighter). The facts of the loop
  before that these proofs need (the ghost's invariants at a state)
  are read across the refinement; the rankings are proved again on
  this program's pcs. The sections below still give the loop
  before's module names and expressions beside these; where a
  paragraph cites loop_irq3, loop_ipi3, loop_mark3, root_live3,
  loop_tso3, whole3_live or whole3_live_tso, the statement of the
  same name in the module above is the one of the running text.
  NOT OF THE RUNNING TEXT, and why (G8p's L3b, cut): the theorems
  that speak of the ghost queue or the ghost lists ALONG A TRACE:
  root_fair3.lean's peers_bounded and peers_fair as they are stated
  (starvation freedom among peers is of the running text since
  2026-11-30 by another proof, whole4_prio.lean's, with the FIFOs
  read through the refinement at each state: fifo_step,
  leaves_by_pop, prio_bounded), the wake list's count of passes and
  what leaves a list (whole3_pass.lean: passes_bounded,
  unlisted_runnable), and the drain's takes (whole3_live.lean:
  drain_takes_rest, drain_takes, drained, drain_leaves, chain_out).
  The refinement says that at each reachable state SOME related
  state of the loop before exists; these need the ghost carried step
  by step (the loop before moving by none or one step of the same
  CPU, its ghost's step commuting), and a bound in awaited steps
  does not cross even then, a lock holder's scan being a step of an
  awaited CPU that the loop before does not have: each ranking is
  proved again with the ghost read through the relation. Estimated
  at 8 to 11 hours with whole3_j's and whole3_w's invariants
  untouched beneath; not done. Also whole3_q's family, which is of
  runqueue2.lean's sched_requeue, a function the kernel does not
  have (the second family prints no C since PEB-726: the pop and
  the pick are runqueue3.c's, limited by level).
  INTR_OFF_MAX's chain is restated since L2 (2026-11-28): its pass
  is (3), its enqueue outside a pass is (4), and the heads that
  take the callout lock have the checker's terms
  (arch/x86_64/INVARIANTS.md, INTR_OFF_MAX).
With lending on, as the tree is since the lending switch
(PEB-1099, 2026-12-04): every blocker on an adaptive lock is a
lender, and calls sched_requeue_lent through sched_relevel, under
its lock's chain lock and at a hop one more. (1) and (2) hold
whatever the lending counts hold. (3) and (4) are stated for a
symbolic cost of a tenure, `core`, under the hypothesis that it is
at least the loop's own longest (CORE = 53, the pick's; the enqueue's
is 40, `enqueue_tenure_le_core`); a lender's requeue is a tenure of
69 by its own program's count (6 and REQUEUE_SECTION_MAX,
runqueue3_bound.lean, requeue_section_bounded; in Lean since
whole4_lt.lean as LENDER_TENURE_MAX, lender_tenure_four: there it
is the CEILING OF A RANK FUNCTION read off the listing; that a
lender in the joined system holds its section at most that many of
its own steps is whole4_jf.lean's lender_work, the rank falling at
each step; core_lt_lender, that the ceiling is above CORE,
shows the pass's bound as proved is not of the joined system, not
that it is false of it; 63 until the count
of loans taken back came into the section, PEB-1099's S6), taken MASKED
since PEB-1099's S6 (the lender's bracket, scheduler/lender_prims.h,
trusted), so no interrupt lengthens it. PROVED IN SYMBOLIC CONSTANTS
AND, SINCE 2026-12-14, IN THE KERNEL'S FIGURES (PEB-1165), and (3) and
(4) are of the kernel with it: that a lender's steps keep the pass's
ranking, with `core` at least the requeue's tenure (whole4_jl.lean,
joint_pass_bounded and joint_work_bounded, for any costs with `core` at
least LENDER_TENURE_MAX; whole4_jh.lean, the kernel's instance, `core`
69 and the checker's steps witnessed). The switch was to change `core`
and prove the lender's steps; it changed neither (PEB-1098, PEB-1099),
so from the switch until that day the pass's bound as a NUMBER was of
the kernel before the switch. The number now is of the loop with a
lender for every CPU, a two-fold count ("Bounds", below; the root
INVARIANTS.md, "Stubs are bounded").

The loop refines the loop before it. whole4.lean's program is
whole3.lean's with 41 instructions that write only what whole3 does
not have or never reads (the base level's choice and store at an
arrival; at each enqueue the exchange of qof, the load of the base
and the scan: the words prio, lent, back and qof, the locals ebs,
esq, ebk, eln, bp and the exchange's scratch local), and with two
whole3 instructions a site that have no twin (the level's choice
before the lock, qof's store near the section's end). Every other
instruction is the same instruction, its targets moved by `phi`
(whole4_r.lean, `ordinary_tbl`: a table over the 284). The relation
(`Rel e c a`, for an assignment `e` of a level to each CPU):

    rm.absS c = rm.projS a, and for each CPU k:
      whole3 has chosen and whole4 not yet computed  ->  a's ep = e k
      whole4 has computed and the section not yet read -> a's ep = c's

`refines_all`: for every `e` (levels below NPRIO) every reachable c
has a reachable a with `Rel e c a`. Why "for every e": whole3
chooses the level before it takes the ticket and whole4 computes it
after, from memory another CPU may still write, so one abstract
state cannot be named from c alone. The abstract choice may be any
level; at the choice the induction takes the level it is given, and
at the scan's end, where whole4 at last assigns its own, it takes
the induction's hypothesis at that value (`scan_end_step`). It is
sound because the abstract `ep` is a local no other CPU reads and
no instruction of whole3 reads between its choice and the section's
two uses (`ordinary`'s clause, checked over the listing: no
instruction outside the named ones assigns `ep` on either side; the
two that read it, `ei`'s assignment and the level's store, are
argued by name with the two sides' `ep` equal, `ei_step`,
`qlv_step`). No ownership of the thread is used. KEPT, so carried:
every word but prio, lent, back, qof; every local but ebs, esq,
ebk, eln, bp, ep and `_`; the pcs through `phi`. A theorem of
whole3's reachable states that speaks only of those is a theorem
here at `phi`'s preimages; one that mentions `ep`, qof or the level
words is not carried: of those, the level a thread is queued at is
runqueue3_thm.lean's own ("Queued at the level lent"), and qof is
read by nothing in this program.

Liveness. If a thread is runnable on one of a CPU's run queues, then
within TS + INTR_OFF_MAX + CORE_MAX + 2 * S that CPU has claimed a
thread that was runnable, to switch to it in the same pass, or the
queue is empty, each thread that was on it claimed by another CPU's
pick. From the CPU's thread's own code the bound is TS + INTR_OFF_MAX
+ CORE_MAX + S; the second S is the pass a CPU may be finishing,
having picked already, when the count begins. The thread claimed is
the oldest of the best level of the queue it is taken from. It
holds with a proviso, by design, and since the pick limited by
level (Linear PEB-726, 2026-12-12) the proviso is the theorem's own:
a pass a thread enters while it stays runnable (SCHED_YIELD: a
preemption or a yield), the thread not the idle thread, picks at
that thread's level or a better one and at no other, so a queued
thread of a worse level than the thread its CPU is running waits
for that thread to block or be outranked (strict priority: the
starvation "Starvation freedom among peers" below permits); a
thread of the running thread's OWN level is picked, the round among
equals. A thread that blocks, and the idle thread, pick at any
level. THE LIMIT is computed once a pass, after the drain and
before the selection, with no lock (sched_pick_limit, runqueue3.c):
the last level for an idle or a blocking thread, else the level of
the thread the CPU runs NOW, by its base and its lending counts
(lend_epri; not qlv, the level it was last queued at: Linear
PEB-1169). Of the loop alone that read is exact and stays so for
the pass: nothing there writes a lending count, and a base is
written only of a thread an arrival has just made WAKING, never of
a running one (whole4_limit.lean, limit_is, limit_yields). Beside
lenders it is not exact: a lender adds to the running thread's
counts under a chain lock the pass does not hold, and the scan
returns the base or a level lent at some instant of it
(concurrency/lend_scan.lean, of lend_epri in its own test; of the
loop's fifteen instructions with lenders beside them,
whole4_jm.lean: joint_limit, and joint_limit_base, the base read is
the thread's base throughout; that no better level had a loan
throughout is joint_limit_covers, on runs where what is given back
was lent, a hypothesis there). A limit read too strict costs
the pass (it takes nothing and its thread runs on to the next
tick); one read too lax lets one pass pick a level the thread no
longer yields to; neither is a state of the lists. So the theorems
with lenders are stated of the limit the pass read (whole4_jt.lean,
JStarved; "What these do not say" there). claim_bounded's goal is a
queue that holds a thread the running thread yields to (Starved:
Due and not Claimed). Until PEB-726 the program picked at any level
and the theorem said so; from 2026-12-02 (PEB-1137) the tick alone
kept a worse level off the CPU, and a pass a wake's drain entered
did not ("Preemption is bounded" below). Proved
(scheduler/root_live4.lean, of
the loop the kernel runs since 2026-11-28; root_live3.lean of the
loop before:
claim_bounded, claim_from_work, claim_in_pass, claim_fair;
claimed_running, pick_best) of the scheduler's program on n CPUs (n
at most NCPU), on the schedules of "The tick brings a CPU to the
scheduler" below with one more clause, smp_online() at least 1; in
steps of the CPUs waited on, LIVE_MAX n TS = 2 * SCHED_MAX n + TS +
WORK n + 1 from any state and TS + WORK n + 1 + SCHED_MAX n from
outside schedule. There "runnable on a queue" is "one of the queue's
four heads is not 0" (a thread on a FIFO is RUNNABLE or its enqueue is
at its last store, queued_runnable), and "claimed" is the pick's
compare-and-swap done, the thread RUNNING and the CPU's own. Without
the clause the guarantee fails: an idle CPU that reads an online
count of 0 makes one round of its pick, the pinned queue's, and never
looks at its own (scheduler/loop_irq3_sim.py, --nc0). Until 2026-11-11
this read "within T + INTR_OFF_MAX + CORE_MAX + S some CPU is running
a thread that was runnable": T for TS (Definitions), one S where the
worst case has two, and no word of which CPU or of the online count.

Starvation freedom among peers. A thread on a run queue with p threads
ahead of it at its level is taken off the queue, to run, within
(p + 2) * (TS + INTR_OFF_MAX + CORE_MAX + 2 * S), for as long as
nothing outranks its level on that CPU: no thread on a better level
of its queue, and, for the stealable queue, none on the CPU's pinned
queue, which the pick serves first. A thread leaves a queue only by
the pop of a pick that then claims it, and a thread is added to a
level at its tail, so the levels are FIFOs in fact. Threads of lower
priority than some runnable thread may be starved by it; that is by
design, and is the only form of starvation the scheduler permits.
Proved (scheduler/root_fair3.lean: peers_bounded, peers_fair;
fifo_step, leaves_by_pop) of the loop before on Liveness's
schedules, in steps of the CPUs waited on: (p + 2) * (LIVE_MAX n TS +
1), a round of Liveness for each thread ahead, one for the thread
itself, and one for a claim under way when the count begins. Of the
loop the kernel runs (scheduler/whole4_prio.lean, since 2026-11-30):
fifo_step and leaves_by_pop again, and the same bound as
prio_bounded's case A = 0, R being p when nothing is queued at a
better level (ahead_of_peers; "A thread is popped within a bound
of its level and better", below). The two
differ in what they ask: root_fair3's counts while nothing outranks
the thread and stops when something does; whole4_prio's asks of the
schedule that nothing arrive at a better level, before the count
began or during it. The file's header calls the case peers_bounded;
no theorem of that name is stated of whole4 (PEB-1130). Until
2026-11-11 this read "a runnable thread with N - 1 runnable peers on
the same CPU runs within N * T + INTR_OFF_MAX + CORE_MAX + S": the
masked stretch, the preemption-off stretch and the scheduler's pass
recur at every slice, not once, so they multiply with the slice; and
"peers" did not say that a pinned thread of any level outranks the
stealable queue.
Under requeues (sched_requeue, scheduler/runqueue2.lean): a requeue
moves a thread to the tail of another level of its queue, so the
bound runs from the last instant the thread itself was enqueued or
requeued, with p the threads ahead of it at its level at that
instant; other threads' moves into its level land behind it. Proved
(scheduler/whole3_qf.lean: Whole3Q.peers_bounded, peers_fair;
fifo_agent, leaves_by_pop_or_requeue, pos_step) of the same program
with requeues beside it (scheduler/whole3_qa.lean's joined system: n
CPUs, and m agents each forever calling sched_requeue on any thread
and any level, on one store and the same queue locks), on Liveness's
schedules read of that system, in steps of those the thread's CPU
waits on, who are CPUs and agents: a CPU that spins for a queue's
lock behind a requeue's ticket waits on that agent, the tick's clock
counts the agent's steps as it counts a holder CPU's, and the
requeue's tenure (its spin's exit and a section of at most 41 steps)
is in the ranking, within the CORE = 53 a CPU's tenure costs. The
bound is (p + 2) * (LIVE_MAX (n + m) TS + 1): Liveness's constants
with an agent one more party at each lock; Liveness, "The scheduler
is bounded" and "The tick brings a CPU to the scheduler" hold of the
joined system with n + m for n likewise (scheduler/whole3_qv.lean,
whole3_ql.lean, whole3_qt.lean). A requeue's step leaves a FIFO as it
was, adds a thread at its tail, or takes the requeue's own thread out
of it; so a thread leaves a FIFO only by a pick's pop or by its own
requeue, after which its count begins again at the tail of the level
asked, and a requeue of a thread ahead of it only moves it up.
"Nothing outranks its level" is of every instant of the wait: a
requeue may move a thread into a better level of the queue, and from
then on the thread is outranked. Under requeues Liveness's goal has
one more way to lapse: a queue whose only thread is in mid-move by a
requeue, off its level and not yet on the level asked, has no head
for those steps. Counting the CPUs' steps alone there is no bound:
behind a requeue's ticket a CPU waits on no CPU (Whole3Q.behind_agent;
scheduler/whole3_rq_sim.py --cpus fails at the first such instant).
So the guarantee rests on a thread inside a requeue's section being
run, which the section's preempt_disable is read, not proved, to
give; and the agents' calls are of any thread and any level, the
lending walk's being among them not yet a theorem (PLAN.md, row B1b,
G8).

A thread is popped within a bound of its level and better (Linear
PEB-1098, stage three; scheduler/whole4_prio.lean, of the loop the
kernel runs). A thread queued at a level of CPU d's queue, pinned or
stealable, is popped by a pick that then claims it within
PRIO_MAX n TS R A = (R + A + 2) * (LIVE_MAX n TS + 1) steps of the
CPUs d waits on (prio_bounded). R is `ahead`: the threads ahead of
it at its level, those on better levels of its queue, and for the
stealable queue every thread on d's pinned queue, which the pick
serves first; no thread on a worse level is counted. A is a budget
of arrivals onto those better queues and levels; arrivals at its own
level and at worse ones are not limited, and their threads may run.
What it assumes: n <= NCPU and a level below NPRIO; the thread stays
queued at that level of d's queue (`PrioQueued`) for as long as it
is counted; and the schedule is the tick's, sched TS, with the
budget as one discipline (`schedPrio`), from the start of the run:
the state the count begins at is reached by a run of that discipline
whose budget is A at both ends, so that run had no arrival at a
better level either. Not assumed: anything of lending, which was
off when this was proved and is on since PEB-1099's switch; a
requeue, which this program has none of and the kernel now makes
(so of the kernel this bound needs, beside its own hypotheses,
that no requeue moves a thread ahead of the one counted: the
arrivals A count wakes at better levels, not requeues to them). prio_bounded_top: at
level 0 of the pinned queue nothing is better, and every schedule of
sched TS keeps a budget of 0, so (p + 2) * (LIVE_MAX n TS + 1) holds
there with no hypothesis on arrivals. prio_fair: where every CPU
steps in every F steps, the thread leaves its queue within
F * PRIO_MAX n TS R A steps of all CPUs. prio_bounded_from
(scheduler/whole4_prio_from.lean): from ANY state the model
reaches from init under some boot budget A0, the bound is PRIO_MAX
with the budget REMAINING at that state; no other condition is asked
of the past. It was JOINED to the lending lock's `lent` (PEB-1138,
lending_joined, deleted with that lock at the hand-off switch,
PEB-1144; "Who takes what from here", at the head of these
Guarantees) over a joint run of the two programs in which the
holder's return is taken only together with the pop of its thread,
from an interface ASSUMED (JoinAssumes, H1 to H4: the return is the
pop; the holder's thread queued at the level lent; that level as
good as its effective priority; paced, with the budget remaining at
most A and `ahead` at most R). The hand-off lock has no `lent` in
steps yet and no join (PEB-1192, PEB-1142). What the join's prose
asked of the kernel since PEB-1137's fix is in the model since
PEB-726: the bound is of a queued thread only while no thread of a
strictly better level is RUNNING on the CPU and staying runnable
(PrioDue, below; a join made anew takes it from the theorem and
needs no prose for it); and for a stealable
thread `ahead` counts all of the CPU's pinned queue, lower levels
included. NOT in
any join: the requeue's stretch, from the lender's store of the
loan to the holder's thread standing on the FIFO of the level lent
(sched_requeue_lent, runqueue3.lean: requeue_moves,
requeue_section_bounded); closing it takes runqueue3's program as a
third side of the joint run with a second joined step. Nor is
this "Preemption is bounded" below: it bounds the pop of a queued
thread, not when the thread a CPU runs gives way to it.
Since the pick limited by level (PEB-726) the bound is stated of a
queued thread only while the thread d is running yields to its
level: the goal pending is PrioDue (whole4_prio.lean), the thread
queued at lvl AND d's running thread the idle thread or of level
lvl or worse; with lenders JPrioDue (whole4_jp.lean), the stay and
no selection of d under way whose limit excludes lvl. A better
thread that runs and stays runnable is as long as it runs, and no
bound is claimed across it; R and A count the queued and the
arriving, as before.

Fairness. Among peers that are continuously runnable or running on one
CPU, no thread's lag ever exceeds TS in magnitude. Time a thread spends
running at a lent priority counts as its own CPU time for this
purpose. This is the whole of the fairness guarantee. Statements about
long-run averages follow from it and are not stated separately. Not
proved, and not provable of the tick's discipline as it stands
(scheduler/loop_irq3.lean), which bounds a slice from above only: a
thread that yields before its slice is up, or whose slice a tick
cuts short, gets less than its share, and as written the guarantee
is false of such a thread. What is proved of peers is the guarantee
above (PLAN.md, the proof backlog, has what a proof of this one
needs).

Wakeup latency. If a thread wakes and some CPU is idle, that thread, or
another of equal or higher priority, is running within IPI_MAX +
INTR_OFF_MAX + CORE_MAX + S instructions. If no CPU is idle, the
starvation freedom bound applies instead. Proved in three stretches,
of the CPU the thread is woken onto, idle or not: that CPU is at its
drain within IPI_MAX + INTR_OFF_MAX + CORE_MAX of the wake, and S more
if it is in a pass ("Wake lists are drained"); the drain makes the
thread runnable, in that pass when it was woken alone and within
PASSES_MAX entries otherwise (the drain is in batches); and that
pass claims the best thread on the CPU's queues, the woken one or
one that outranks or precedes it
(Liveness). Owed: the three as one statement, which wants the two
disciplines as one, and the choice of an idle CPU, which is policy
the stub wake's callers make and no proof reads.

A thread's home (PLAN.md, sp2, 2026-12-01). A new thread that is not
pinned is made runnable on a CPU chosen in turn: a creator's first on
the CPU after the one the creator is on, each later one on the CPU
after the last's, over the CPUs online. So the threads one creator
makes in a row go to as many CPUs as there are. This initial
placement is trusted C (scheduler/sched.c, make_runnable, with
its assumptions in arch/x86_64/INVARIANTS.md). An idle CPU may
steal an unpinned thread before its first run. sched_wake puts it
on the waker's CPU. Pinned threads keep their creator's CPU as
described under "Pinned thread" above. Nothing moves a thread off
a CPU where it takes turns with a peer while another CPU runs a
worse level (level conservation is false, doc/sched-survey.md,
sp4). Measured, not proved (user/t_spread_c.c, 40 boots on four CPUs
under TCG): four spinners made in a row were all on a CPU at once in
78 makings of 80 (threads 40 of 40, forked processes 38 of 40), and
in none of 80 before; in the two, one had been stolen and a later one
placed beside it.
Owed to pull by level (sp4): moving a better thread from another
CPU's queue to a busy CPU. Its primitive is in place since PEB-726:
the pick takes a limit (sched_pick(q, lw), runqueue_take(q, lw):
the levels 0 to lw of any queue), and a pass computes its own from
the thread it would take the CPU from (sched_pick_limit), with
claim_bounded and prio_bounded restated once ("Liveness" above).
The pass a wake enters is closed by it: it no longer picks a worse
level over the thread it takes the CPU from.

Idle is honest. A CPU runs its idle loop only if its run queue and
wake list are empty, and it halts only with interrupts unmasked. The
idle thread never blocks and holds core locks only.

Stealing is atomic. An idle CPU, on waking from its tick, may pop a
runnable thread from another CPU's run queue and run it, holding that
queue's lock alone (sched_pick on another queue, runqueue2.lean); the
thread is never on two queues because it is on none while running.
A runnable thread does not wait on one CPU's run queue while another
CPU has been idle for longer than BALANCE_MAX. BALANCE_MAX is a
constant chosen in this directory.

Switches publish late. A thread switched away from is made RUNNABLE
(enqueued) or BLOCKED only after the switch has completed, by the
thread switched to, so a thread is never claimable while its stack is
still in use. Between the two, ccb.current is written in the order
that keeps "current names a thread, so it is RUNNING" true at every
store (scheduler/loop.c, sched_finish). Proved over the loop
program in loop.lean (context_running, owner_unique,
current_running, preempt_one_at_switch) and emitted from it as
loop.c (schedule, sched_finish). The emitted switch is two calls:
fpu_sync(cur), which saves the outgoing thread's floating-point
registers if this CPU holds them, then ctx_switch. In loop.lean the
switch is one instruction; the loop with the save's instructions
before it is arch/x86_64/hal/fpu_defer.lean's program, which
simulates this one with those instructions no step of it
(`rel_reach` there), so every theorem here holds of the C as
emitted and no pc of the loop moved. In loop.lean the run queue pick, the
home enqueue and the wake-list drain are calls whose bodies abstract
runqueue2.lean and wakebatch.lean; the two sides are linked by a proved
simulation (whole3_r.lean, `rel_reach`), so the same theorems hold of
the loop with the real pick, enqueue, push and drain in its calls
(whole3_thm.lean). Of that one program: a RUNNABLE worker is on a FIFO
or popped by a pick about to claim it (`runnable_queued`); a thread on
a FIFO is RUNNABLE, or its enqueue is between its link and its state
store (`queued_runnable`); a WAKING worker is held by the CPU that won
its wake, or is on a wake list or a drainer's chain (`waking_held`); a
thread on a wake list or a drainer's chain is WAKING
(`listed_waking`); no thread is on two FIFOs or two lists
(`queues_separate`, `lists_separate`); the idle thread is on neither
(`idle_honest`). OF THE RUNNING TEXT: each of these, and loop.lean's
four, holds of whole4.lean's program, the loop with the kernel's
enqueue, at that program's pcs (whole4_thm.lean, the same names,
read across whole4_r.lean's `refines`; `lock_exclusive` there is of
whole4's own ticket invariant, for any number of CPUs).
With sched_requeue beside it, called from a thread's
own code on the same store and the same queue locks while the loop's
CPUs run (whole3_q.lean; the system is whole3_qa.lean's `Joint` with
`JReach`, any number of callers): the same theorems hold of every
state the two reach together (`Scheduler.Whole3Q`), a RUNNABLE worker
being on a FIFO, popped by a pick, or in mid-move by a requeue
(`runnable_queued`); a queue's lock section holds one CPU or one
requeue (`lock_exclusive`); and a requeue that returns 1 has its
thread RUNNABLE on the list of the level asked, `qof` and `qlv`
saying so (`requeue_moves`). Of sequentially consistent memory, and
without the bounds: a requeue's tenure of a queue lock is a wait the
rankings of whole3_live do not count (PLAN.md, row B1b). Under
x86-TSO (loop_tso4.lean, of the loop the kernel runs since
2026-11-28; loop_tso3.lean of the loop before; on model/Switch.lean:
the store buffer stays with the CPU across the switch and the
switch's save is an entry in it) the same theorems hold of that
program's state with the buffers drained and the pending saves in the
table (`loop_tso`), and "publish late" holds of the buffers too: no
CPU is at a switch that resumes a thread whose save is in another
CPU's buffer (`resume_saved`), and while a thread's save is in a
buffer memory itself shows it RUNNING, the BLOCKED store being behind
the save (`pending_running`, `blocked_saved`), so a wake's
compare-and-swap succeeds only on a thread whose context is in the
table. Relies for these: at most NCPU CPUs, no interrupt inside a
window (the windows are inside schedule, preemption off, and the
tick's writes there are hints), and arch/x86_64/INVARIANTS.md,
"Memory model". A
thread that blocks on a sleep queue switches holding that queue's
core lock, having recorded it in ccb.block_lock, and sched_finish
clears the slot and serves the lock (corelock_serve) after the
BLOCKED and current stores, so the queue stays locked from the
blocker's test to its publish; the lock's preemption reference is the
one the switch runs under, and schedule stores the count 1 rather
than incrementing it, so the count is 1 across every switch
(concurrency/INVARIANTS.md, "Sleep queue"; PLAN.md, "Blocking across
CPUs"). The lock's protocol is proved with the first adaptive lock,
which also instantiates the queue.

Sleep queues. Each sleepq lock's list is a chain from its head without
repeats, the lists are disjoint, and a queued thread's sq_idx names its
list's lock (but for a requeue between its link on the new list and
its exchange of the index); every wake's compare-and-swap of a queued
thread's state finds it BLOCKED; a queued thread whose mark is set has
a kick in flight for it, which looks again if a requeue moves the
thread between its read of the index and its lock; and a wait returns
its reason, never 0, because a kick takes a thread off only if a mark
is still set and a wait clears the mark when it begins. Proved for any
number of CPUs under sequential consistency over the sleep queues'
program (scheduler/sleepq.lean; sleepq_inv.lean: lists_ok,
wake_blocked, kick_in_flight, wait_reason, lock_excl) and emitted from
it as sleepq.c: the program calls the bodies printed, the requeue's
the one term with its move share by the channel key (to the same
channel the count, to another the move; PEB-1145, until which the
program's requeue was the move alone and the printed one was not
it); and under x86-TSO (sleepq_tso.lean, the same theorems
of the state with the store buffers drained, and the lists in memory
well formed with the buffers as they are). The TSO form is of the
queues' own program, whose block is an exchange and a spin; the
block across the switch is the loop's (loop_tso3.lean, above: the
BLOCKED store is behind the save in the blocker's CPU's buffer, and
the serve, a read-modify-write in the C, drains both before the lock
is free). The two programs composed, the queues' wait with the loop's
switch and finish under it and the serve the lock's real release, is
owed: `wake_blocked` under x86-TSO is of the queues' own program
until then.

The bounds under x86-TSO (whole4_live_tso.lean, of the loop the
kernel runs since 2026-11-28, a tenure n * CORE there;
whole3_live_tso.lean of the loop before; on
model/SwitchRun.lean). Along any run of the machine the lagging
states are an SC run made of steps of the CPUs whose instructions and
flushes they are, and in it the CPUs waited on take at most
SCHED_MAX n, DRAIN_MAX n and (n + 1) * CORE steps while a CPU is in
schedule, in its drain, holds a ticket (`schedule_bounded_tso`,
`drain_bounded_tso`, `tenure_bounded_tso`). If in every Fq
consecutive events every CPU executes an instruction and every buffer
flushes, a CPU has returned from schedule, in the lagging state,
within 2 * Fq * SCHED_MAX n events of its drain's exchange
(`schedule_fair_tso`). Relies: Fq, that a store buffer drains within
a bound (arch/x86_64/INVARIANTS.md, the constants and "Memory
model": the owner's word, 2026-11-12, is that it drains eventually;
the bound is a symbolic constant with no number).
What the thread lifetime theorem takes of a wake
(threads/INVARIANTS.md, Relies) is stated in its shape
(sleepq_wakers.lean, of the same invariant): the thread in hand at
each of the four wakes (the wake's, the requeue's two, the kick's)
is asleep in its wait, BLOCKED, on no list
and in no other waker's hand (wake_takes_one), and a thread on a
list is in its own wait (listed_in_wait).
Relies: the core lock (inlined), sched_wake's exchange of BLOCKED for
WAKING, the switch's publish of BLOCKED before it serves the lock
(above), the channel hash as a function into the locks, and
callout_cancel waiting for a running function, so no timer kick
outlives its wait.

Poll wait queue. There is one shared sleep-queue channel every
pollable object wakes (scheduler/pollwait.c, poll_notify) when its
readiness may have changed. A waiter (sys_poll) reads the channel's
sequence word before it scans the descriptors and, finding nothing,
sleeps comparing the word, so an event between its scan and its sleep
moves the word and the sleep returns at once; an event while it
sleeps wakes it. The queue is woken by any pollable event, so a poll
may wake and re-scan when another file changed, never missing its
own: a wait list per file is the refinement that wakes only the
interested (PLAN.md item 16). poll_notify holds only the channel's
sleep-queue lock, below every object lock (concurrency/LOCKORDER), so
any layer calls it after releasing its own.

Wake lists are drained. Every entry to the scheduler on a CPU drains
that CPU's wake list onto its run queues before selecting, a batch
of DRAIN_BATCH threads a pass (scheduler/wakelist.h; 16, proposed):
the pass takes the remainder its last pass left, or the list when
there is none, and leaves what is over as the remainder, so that a
masked pass is bounded by the batch and not by the number of
threads. A waking thread is runnable within PASSES_MAX entries of
its CPU (whole3_pass.lean: passes_bounded, unlisted_runnable; "The
drain in batches" below has the count), one entry when it was woken
alone; until 2026-11-16 a pass took the whole list and the thread
was runnable within one entry. The drain's
RUNNABLE store is the home enqueue (sched_enqueue_home: pinned or
stealable queue of this CPU, under its lock), which is where
wakebatch.lean's proof hands over to runqueue2.lean's (in the loop's
program; the kernel's enqueue is runqueue3.lean's since G8p, "What
the kernel runs" above). And the entry
comes: a CPU with a thread on its wake list or left as its remainder
is at its pass's entry within SCHED_MAX n + IPI_MAX + WORK n + 1
steps of the CPUs it waits on, IPI_MAX + WORK n + 1 from its
thread's own code (scheduler/loop_ipi4.lean, of the loop the kernel
runs since 2026-11-28: listed_enter_bounded, wake_enter_bounded,
wake_enter_fair; loop_ipi3.lean of the loop before, with
wake_work_bounded); the pass's
first exchange takes the whole remainder and, with none, its second
the whole list (whole3_live.lean: drain_takes_rest, drain_takes),
the drain has at most a batch of that chain RUNNABLE on a FIFO
within DRAIN_MAX n more and the rest left as the remainder
(drain_bounded, drained, drain_leaves), where Liveness takes over,
that pass claiming within SCHED_MAX n of the entry (claim_in_pass).
Proved of the same program on the schedules of a second discipline, the reschedule
interrupt's: each CPU has a clock that a push onto its wake list
starts, its own drain's call for another pass starts, and its pass's
entry stops, counting the steps of the
CPU it waits on, and once it has reached IPI_MAX the CPU's choice to
stay in its thread's work is made for the drain; while a list or a
remainder is not empty its CPU's clock is running or the CPU is
inside its drain (listed_sent). Read, not proved:
that the kernel's schedules are that discipline's, which is the stub
wake's need-resched on its own CPU or its reschedule interrupt to
another (sched_stub_wake), the Inter-processor interrupt Rely, and
the return from interrupt honouring need-resched.

Queued at the level lent (PLAN.md, G8o; the run queue's third
family, scheduler/runqueue3.lean, emitted as runqueue3.c: the
kernel's enqueue since G8p's flip of 2026-11-16, its requeue called
by every lender since the lending switch, PEB-1099, 2026-12-04;
see "not yet" below). A thread's
level is its base or a better level lent to it, as its lending
counts say (concurrency/INVARIANTS.md, "Priority is lent"); the
counts move under chain locks, no run queue lock held, and the mover
then calls lend_changed. The third family reads the level under the
queue's lock: sched_enqueue_lent(q, t) names the queue in t->qof by
an exchange, then scans the counts, then links; sched_requeue_lent(t)
scans under the lock and moves the thread if it stands elsewhere;
t->qof names the queue from that exchange until the pop clears it,
a requeue's move included. Proved of that program (runqueue3's own
system: a lender with that program's own enqueuers and pickers; of
the scheduler's loop with lenders beside it the same is
whole4_jo.lean's joint_lent_queued and joint_lent_on_list, at no
more than NCPU = 4 CPUs under sequential consistency, with the
window named in the joined system's own pcs, whole4_jn.lean:
PEB-1176) for
any number of CPUs, under sequential consistency and x86-TSO
(runqueue3_lent_step.lean, lent_queued, lent_on_list, stale_owed;
runqueue3_tso.lean, the same names with _tso): a thread whose qof
names a queue stands at its level whenever no CPU is inside a
requeue or an enqueue of it (a lender from its count's add to its
requeue's store of the level; an enqueue from its exchange to its
store of the level). What holds at every instant is that staleness
is owed: a stale thread has a lender that will look, or a CPU in
the section whose reads still stand. Reading under the lock is not
enough by itself: with qof 0 during an enqueue's scan or a
requeue's move, a lender reads 0 and returns, and the thread is
linked at the level read before the count moved
(scheduler/runqueue3_sim.py, schedules 2 and 3; its mutants `late`
and `clear`; `plain`, the exchange a plain store, fails under
x86-TSO). The family's other theorems are the second's at its pcs
(runqueue3_thm.lean; runqueue3_zero.lean: a requeue that returns 0
wrote nothing), and the sections are bounded as before:
SECTION_MAX = 30 + 10 * NPRIO still, the pick's; the requeue's
section is at most REQUEUE_SECTION_MAX = 39 + 6 * NPRIO steps (41
in the second family; 33 + 6 * NPRIO until PEB-1099's S6, when the
count below came into the section, six steps) and the enqueue's
ENQUEUE_SECTION_MAX = 19 + 6 * NPRIO (15), the scan a trip of six
steps a level below the base (runqueue3_bound.lean,
section_bounded, requeue_section_bounded,
enqueue_section_bounded). SECTION_MAX is the largest of the three
for NPRIO of at least 3; proved at the kernel's 4.
A stay on a run queue counts its loans taken back (Linear PEB-1099,
S6, 2026-12-04; the owner's decision of 2026-12-03). A requeue
that moves a thread to a WORSE level, a loan taken back, puts it at
the tail of that level, behind peers that may never yield; nothing
proved bounds how many times one stay can suffer that (the bound
above runs from the last requeue). So the requeue counts: under
the queue's lock, after the move, one locked add to the thread's
word qback, and a panic if the count passes LEND_BACK_MAX
(scheduler/runqueue.h). The count is cleared when the thread is
next enqueued (sched_enqueue_home, scheduler/sched.c), which first
folds it into its CPU's high-water mark (ccb.qback_hw).
Proved: the listing with the count in it keeps every theorem of
the family, the add a step that writes a word no clause reads
(runqueue3_lock.lean, inv_pc138; runqueue3_lent_step.lean,
lent_pc138), and its section's bound. NOT proved, and nothing is:
anything about the count's value. It stands by reading: no loop,
one add, one test, under the lock the thread's qof names. Trusted:
the clear and the fold, in trusted C outside the emitted enqueue,
on a thread whose qof is 0 there: OF THE MODEL A THEOREM since
2026-12-05, at no more than NCPU = 4 CPUs (whole4_lh.lean,
queues_sound, its fourth statement: a CPU of the loop from its
enqueue's choice of the thread to the exchange has a thread whose
qof is 0 and that is on no list); BY READING still, that the
trusted clear sits inside that window (the C is outside the
listing) and that it holds on more than four CPUs (PEB-1177); so
that no
requeue is writing the word (what is a theorem, of the requeue's
program: one that read qof earlier looks again under the lock,
finds it changed and writes nothing, runqueue3_zero.lean,
requeue_zero); and that the mark is this CPU's alone, written in a
pass or masked. LEND_BACK_MAX is 1 since 2026-12-09, the owner's
figure, per wait for a CPU: a second loan taken back from a thread
in one stay is a panic. WHAT STANDS BEHIND THE 1. Of the lock the
kernel runs since the hand-off switch (PEB-1144, 2026-12-09), a
theorem of the model it is printed from: others take a loan back
from a thread at most once while it takes no step
(concurrency/gatelock2_waive.lean, backs_once), and a queued thread
takes none; under sequential consistency, on at most 8 CPUs and 3
locks, as every theorem of that lock (concurrency/INVARIANTS.md,
"The adaptive lock's contract"). Before the switch, of the lending
lock without hand-off, 1 was a measurement with a margin of one.
Measured on that lock, the reporter's line (boot word
"lendback"), a figure of stays that have ENDED (a thread still
queued when the line is printed is not in it): on the adaptive
locks' own loans, 0 in 22 boots of 22 when the count was built (20
under user/t_storm.c, 2 of the default init). The boot's requeue
exercise, whose movers lend and take back by hand without pause,
reaches thousands in one stay (3086 in one boot): its boot is set
apart, the panic doing nothing there (lender_prims.h,
lend_back_panic; the word sched_loans_by_hand, set by the boot word
"requeue" alone), and its figure is a note in the boot test, named
as not the locks'. The boot test's "lendback" cases
(test/boot/run.sh) boot the locks' own loans under the live limit:
a second loan taken back fails them by the panic, and the
reporter's figure is checked to be at most 1 (a run of the
kernel; the theorem is of the model).
A releaser reschedules. A running thread is on no list, so
lend_changed has nothing to requeue when a thread gives back a
level it was lent; its level may have fallen below a thread's that
waits on its queue. sched_relevel(t, self) then stores 1 in the
CPU's need-resched word (runqueue3_mark.lean, mark_set; in that
program the releaser is at its enqueue within RELEASE_MAX = 8 of
its own steps, release_rank), and of the scheduler's loop a CPU in
its thread's own code with need-resched set is at its pass's entry
within WORK n steps of those it waits on (loop_mark4.lean, of the
loop the kernel runs since 2026-11-28; loop_mark3.lean of the loop
before;
marked_bounded: the tick's discipline with the clock at the slice),
the pass enqueuing the thread at its level and claiming the best of
the queue. Read, not proved: that preempt_enable at the release of
the chain lock the releaser holds honours the mark.
A runner the requeue cannot reach is looked at (Linear PEB-1169,
(b), 2026-12-04). A thread running on ANOTHER CPU whose level
changes (a waive by a walker, a loan to a running holder) is on no
queue: the requeue answers 0, and sched_relevel then calls
sched_mark_runner(t) (scheduler/lender_prims.h): it finds the CPU
whose current thread is t, reads t's level now, and if a BETTER
level is queued on that CPU sends it the reschedule interrupt, the
tick's first rule asked now. Not an unconditional pass: a pass
picks before it queues the thread it takes the CPU from (PEB-1170),
so with nothing better queued it would give the CPU to a worse
thread, and a holder just lent a level would lose the CPU it was
lent it for. TRUSTED, read, in no theorem: the call is in the
listing (a primitive's step), its body is not. Every read in it is
one aligned load with no lock and may be stale: a miss is mended
by that CPU's next tick, which judges its runner by its level now
(below), a look that sees too much is one pass too many. Not
covered still: a requeue that RAISES a queued thread above what
its queue's CPU is running answers 1 and sends nothing; the tick
there finds a better level queued and asks, within T. And the
releaser's own mark above is a pass whatever is queued, PEB-1170's
shape, as before.
The look's judge (test/boot/run.sh, "selftest=stale"): the hand-made
state of the tick's case, the loan taken back from another CPU;
the look must have sent exactly one reschedule interrupt for it
(ccb.look_sends, counted where it sends) and the borrower be
queued again before its CPU's second tick, no tick kept. With the
boot word "nolook" the look does nothing (sched_look_off, read
first in it; set by that word alone) and the same state judges the
tick. What the judge does not show: the lock's own path to the
state, or the look's behaviour when what it reads is stale.
WHAT THE LOOK'S CALLER HOLDS: preemption off and its walk's chain
locks (sleep-queue class), unmasked. Its loads and its one wrmsr
are inside that hold, once for each requeue of the walk that
answers 0, in no masked stretch: INTR_OFF_MAX does not move. No
bound of a chain lock's hold is restated for it here, and none
covers it. The walk's section bound (concurrency/
gatelock2_bound.lean, tenure_bounded: LEND_SECTION_MAX) counts
lend_changed as ONE step, a primitive of gatelock2.lean's listing
at its nine sites (gatelock2_ws.lean, call_pcs); the body the kernel runs there, sched_relevel
with sched_requeue_lent's wait and section and this look, is in no
count. That bound is owed (Linear PEB-1187). Against this listing
it must count, at each lend_changed, the requeue's call (for the
loop with lenders, whole4_jq.lean's LEND_CALL_MAX_OF) and the
look's at most smp_online() + 2 * NPRIO loads, the scan and one
wrmsr. No figure is written here before that theorem.
Not yet: sched_enqueue_home calls sched_enqueue_lent (G8p), and
lend_changed is sched_relevel since PEB-1099 (S4), with the lending
lock its caller since the switch (S5). The loop with
this enqueue at its three sites is whole4.lean's; what is proved of
it and what is still of whole3.lean's text is "What the kernel
runs" at the head of these Guarantees (the pass's bound, where a
thread is, and since G8p's L3 the tick's, the root's, the
reschedule interrupt's and the x86-TSO theorems are of the running
text, and since 2026-11-30 the bound by level and starvation freedom
among peers, whole4_prio.lean's; the wake list's count of passes is
not, PLAN.md, G8p, L3b).
On a boot (test/boot's case "requeue"; arch/x86_64/INVARIANTS.md,
"boot/start.c's requeue exercise"): movers on every CPU count a
loan to a yielding thread, requeue it, count the loan back and
requeue it again, and with the movers stopped every thread found on
a queue under that queue's lock stands at its base.

Preemption is bounded. When a thread of higher priority than the
running thread becomes runnable on a CPU, the running thread is
preempted within INTR_OFF_MAX + CORE_MAX + S instructions. CORE_MAX
is the longest the running thread can hold preemption off.
The slice's end keeps the level (PEB-1137, 2026-12-02). A thread is
not displaced at a slice's end by a thread of a worse level queued
on its CPU: the tick asks for a pass at a slice's end, and at every
tick after it, only when a thread of the running thread's own level
is queued on the CPU; with only worse levels queued the thread runs
on, its slice spent, and each tick looks again. And a thread of a
worse level than one queued on its CPU does not keep the CPU past
the next tick: the tick that finds a better level queued asks for a
pass at once, whatever is left of the slice, so the bound there is T
+ INTR_OFF_MAX + CORE_MAX + S. Why the tick has both: a pass picks
before the thread it takes the CPU from is queued again (loop.c,
proved code; "Switches publish late" is why the enqueue is after
the switch), and until the pick limited by level (PEB-726,
2026-12-12) a pass entered while nothing of the running thread's
level or better was queued handed the CPU to a worse level; the
tick's first rule kept the slice's end from entering such a pass,
and a pass entered for another reason, a wake's drain, still picked
so (45 passes in 1 225 ticks of user/t_slice_c.c's boot; a waker
displaced by the worse-level thread it woke among them), each
mended within T. SINCE PEB-726 THE PASS ITSELF KEEPS THE LEVEL, by
theorem: whatever enters it, a pass of a thread that stays runnable
picks at that thread's level or better ("Liveness" above;
root_live4.lean, pick_within; whole4_limit.lean, limit_is). The
tick's first rule is now a consequence and an economy: a pass it
would have asked for with only worse levels queued takes nothing
and returns to the thread (schedule's keep arm), and the test
stays as the cheap way not to enter that pass, about S steps
masked, at every tick. The second rule (a better level queued: a
pass at once) is still the tick's alone and still trusted C: no
theorem says a better thread's arrival enters a pass.
The cases, as the tick has them (scheduler/sched.c, sched_tick):
the running thread is idle: nothing is asked here, the idle loop
enters the scheduler after every interrupt, as before; a better
level is queued on either of the CPU's queues: a pass, at every
tick; else the thread's own level is: a pass once the slice is
spent; else nothing. Level alone orders the two queues in this
test. The pick's order is the pinned queue first, whatever its
level, and the two differ where a pinned thread waits at a level no
better than a stealable one's: the tick asks for no pass on behalf
of a pinned thread of the running thread's level before the slice's
end, or of a worse level at all; a pass entered otherwise picks it
if its level is within the pass's limit, the running thread's level
or better (before PEB-726: whatever its level, the next tick
finding the better level queued and asking again). So the tick
and the pick agree on WHETHER a pass takes anything (both by the
running thread's level), and can differ only on WHICH due thread
goes first: a pinned thread of a level the running thread yields
to is taken before a strictly better stealable one, and two pinned
peers taking turns can keep a better stealable thread waiting. A
pick ordered by level across the two queues is pull by level's to
design (PEB-726), not done here.
Policy keeps only interrupt threads, of the best level, pinned,
where the two orders agree, and since PEB-726 the policy is a
CHECKED FACT in every boot but the exercises': thread_create_pinned
panics on a base level other than 0 unless sched_pins_below_top is
set, which the boot words "selftest=stale", "selftest=wakepass",
"storm" and "requeue" alone set, their exercises pinning threads
at levels 1 and 2 on purpose (scheduler/sched.c, sched.h; trusted,
read; tools/lendersites.py pins where the word is named; the
owner's rule, a panic before a state nobody has read). In those
four boots the two orders can differ as said. NO THEOREM leans on
the checked fact: prio_bounded's `ahead` counts every thread on
the pinned queue for a stealable thread, whatever its level (with
the limit a pass can take only the pinned threads within it, so
the count is an over-count there; not tightened).
THE STALE READ OF THE LIMIT (a named residual, PEB-726; filed as
Linear PEB-1201). The limit
is read once a pass, with no lock, before the selection; of the
kernel, where lenders move a running thread's lending counts, it
can be stale by the time the pick uses it, both ways. (1) A loan
ARRIVES after the read (the running thread's level gets better):
that one pass may still switch to a thread of the level read,
worse than the running thread's new level; the outgoing thread is
queued at its new level (the enqueue reads it under the queue's
lock) and nothing asks for a pass on its behalf until the next
tick finds the better level queued: late by at most T. The
lender's look at a running borrower (sched_mark_runner, "A runner
the requeue cannot reach") does not shorten this, by reading
(scheduler/lender_prims.h): it runs at the loan, before the pass
has switched, and sends the reschedule interrupt only if a level
BETTER than the borrower's new one is already queued on that CPU;
the borrower is not queued yet. Where it does send, the interrupt
is taken after the pass and the wait is a pass, not T. (2) A loan
is TAKEN BACK after the read (the level gets worse): the pass may
take nothing where a thread of the new level's rank was due, and
the thread runs one pass too long, to the next tick: T. Neither
is a state of the lists. Of the loop alone neither happens
(limit_is). With lenders the theorems are of the limit read
(JStarved, JPrioDue) and do not bound either window; the bounds
that assume the tick's discipline already have one T in them
(LIVE_MAX's TS term), but no theorem says the two windows are
inside it. Whether the lending join's bound and the hand-off
waiter's absorb it: they do not exist to absorb it. lending_joined
is deleted and the hand-off lock has no `lent` in steps and no join
(PEB-1192, PEB-1142; concurrency/INVARIANTS.md, (6) THE JOIN TO
THE SCHEDULER): a join made anew owes one T for each window, or a
hypothesis that excludes them. The running thread's level is ITS LEVEL
NOW, by its base and its lending counts (lend_epri(cur, cur->prio);
since Linear PEB-1169, 2026-12-04). Until then the tick judged it by
qlv, the level it was last queued at, and that was a fault of the
kernel that lends: a loan taken back by ANOTHER thread while the
borrower runs reaches no queue (sched_requeue_lent finds the thread
on none and does nothing, and only a thread that gives back its own
loan marks its CPU, "A releaser reschedules" above), so the
borrower's qlv stayed the lent level, the tick saw every queued
thread as worse, and a borrower that never blocked or yielded was
never asked for a pass: "Preemption is bounded" unbounded, not late
by a tick. The boot's case selftest=stale makes that state by hand
and judges it (22 boots of 24 ran on before the mend; the case
shows the tick's fault, not the lock's own path to the state, a
barger and a blocker in a releaser's window; it can pass on a
kernel with the fault, a wake landing on that CPU inside the
borrower's slice queuing it again by luck, 2 boots of 24, and
cannot fail on one without it; a VOID, the state not made, fails
the boot run: test/boot/run.sh has the case's meaning; since
sched_mark_runner the case has two forms, "selftest=stale nolook"
with the look turned off, which judges this rule alone, and
"selftest=stale", which judges the look: below). The counts
are read
with no lock: prio is never written after creation; lent and back
move by locked adds on any CPU, under chain locks the tick does not
hold, and lend_epri's answer is the base or a level lent at some
instant of the scan (concurrency/lend.h; lend_scan.lean), so a
stale answer is a pass too many or one tick late, never neither:
the next tick reads again, and the counts do not move while nothing
lends. NOT MENDED BY THIS: the delay until the next tick, up to T,
after a level falls or rises under a running thread (shortened
since PEB-1099's S6 where a better level is queued there:
sched_mark_runner, "A runner the requeue cannot reach" above,
trusted and best effort; the tick remains the rule);
and an IDLE CPU, whose tick asks for nothing whatever is queued
(the case above). THE KNOWN WAY THE STATE ARISES in the lock itself
(concurrency/gatelock2.c, read; not made on purpose by any test):
a borrower B, lent through a lock it holds, releases; between its
exchange of the owner word and its taking of the chain lock to give
the loan back, a barger takes the lock and a third thread blocks on
it, whose walk finds the record lending to B with another owner,
waives it (lend_waive: the requeue finds B on no queue) and lends
to the barger; B then finds the record not its own and returns
nothing, so the arm that would have marked B's own CPU never runs.
(A waive of a WOKEN thread's loan changes no level: the woken
thread is the best waiter, lent the next best's level, no better
than its own.) Three threads in a window of a few instructions of
a release. How often: in the lending lock's simulator (deleted
with that lock at the hand-off switch; waive_rel) 109 of 120 waives in 40
runs fell on a thread inside its own release, 19 008 acquisitions:
a rate of that simulator's schedule, which says the window is
entered and not how often a machine enters it. Since PEB-1099's S6
sched_relevel looks at the CPU of a thread it finds on no queue
(sched_mark_runner, above), so the state is asked about at its
source as well as at the next tick. The heads are read with no lock, one
aligned load each, on the CPU that alone adds to those queues, so a
read is stale only by a stealer's pop: one pass that finds nothing
better, which keeps the thread (since PEB-726 it picks no worse
level). With lending on (it is, since PEB-1099's switch), a
requeue from another CPU can raise a queued thread after the look:
one more tick.
Backing: trusted C, read (arch/x86_64/INVARIANTS.md, STUB_MAX's
line); the stub with these lines in it is bounded by a theorem
(arch/x86_64/hal/timer_stub.lean, timer_stub_bounded: STUB_TICK_MAX);
the tick's two rules are NOT theorems of the loop, whose theorems
are of the tick's discipline as it was ("The tick brings a CPU to
the scheduler"); that a pass keeps the level IS one, since PEB-726.
Measured (user/t_slice_c.c, the boot test's case; the kernel's own
counts of ticks, /dev/null's MEM_GETSCHED, four user spinners beside
the boot exercise's busy threads of a worse level, four CPUs under
TCG, 40 boots each, about 1 200 ticks a boot, the host loaded): a
better level was waiting at 17 to 32 of every hundred ticks before
(23 at the median) and at 2.5 to 3.3 after (3.0); after, a thread
ran on past its slice over a worse level at 33 to 65 of every
hundred. The case passed in 40 of 40 after and in none before.
Since PEB-726 the case also counts the passes that gave a CPU to a
worse level than the thread they took it from (the kernel's count
in sched_enqueue_home, trusted) and requires none: 45 in 1 225
ticks on the kernel of 2026-12-11, a better level waiting at 36 of
those ticks; 0 and 0 in 1 221 after (one boot each quoted; three
boots after, all 0). The boot's case selftest=wakepass judges the
window alone: a level-1 runner, a level-2 thread queued behind it
and twelve level-2 threads woken onto its CPU from another, each
wake entering a pass by its drain; a worse-level thread ran in 4
boots of 4 before (14 to 18 such passes) and in none of 4 after.

Conservation. The scheduler never duplicates or drops a thread: a
thread is on at most one run queue, is running on at most one CPU, and
is never both. Proved in runqueue3_thm.lean (queues_separate,
runnable_iff, active_owned, owned_off_fifo, blocked_nowhere) over
sched_enqueue_lent, sched_requeue_lent and
sched_pick for any number of CPUs, with threads/thread.lean's state
word as the spine; the pop is of the oldest thread at the highest
non-empty level (take_is_best) and its claim never fails
(claim_wins). That is the kernel's run queue since G8p (the pick is
runqueue2's text: runqueue3_gen.lean, pick_same, take_same);
runqueue2_thm.lean proves the same seven under the same names of
the enqueue before it. The lock sections of the rq class are
bounded by SECTION_MAX model steps (runqueue3_bound.lean,
section_bounded; the enqueue's and the requeue's by
ENQUEUE_SECTION_MAX and REQUEUE_SECTION_MAX), the first CORE_MAX
instance.

Stub wake is safe and bounded. The stub wake operation may be called
with interrupts masked, from a stub, on any CPU; it completes within a
bounded number of steps, takes no lock, and leaves the woken thread
on the target CPU's wake list with that CPU marked as needing to
reschedule if the thread outranks what it is running. The list half
is wakebatch.lean: the push is a wake CAS (threads/thread.lean) and
then three straight-line instructions, and the drain that observes it
is exactly one. Stub wake is called only from a stub or with
preemption disabled; this is what bounds the drainer's wait on a
pending link (concurrency/INVARIANTS.md, "Wake list"): one step of
the pusher, in the model (whole3_live.lean, `pn`). Preemption off does
not keep a stub out of the push; the wait is bounded under interrupts
because the drain runs only in schedule, masked, and a stub never
drains, so a pusher interrupted at its link store waits only for the
stub over it, a straight-line wake of at most STUB_WAKE_MAX steps
(wakebatch_irq.lean, `spin_awaits`). Under x86-TSO with the stub on
its CPU's own store buffer the same holds, the wait being for a
flush or for such a linker (wakebatch_tso_irq.lean,
`spin_awaits_irq`); there the masking of the drain does a second
job: it is why no stub's pending store is in the buffer a drainer
loads through (`drainer_alone`).

The scheduler is bounded. A pass through schedule and sched_finish,
from the wake-list drain to the return, takes a bounded number of
steps, and so does each part of it that waits on another CPU. Proved
over the program of the conservation theorems (whole3.lean), on n CPUs
(n at most NCPU, twelve threads, NPRIO = 4), in whole3_live.lean. A
ticket at a run queue lock is released within (n + 1) * CORE steps of
being taken (tenure_bounded; CORE = 53). The drain is over within
DRAIN_MAX n = DRAIN_BATCH * (41 + 53 * n) + 11 (drain_bounded; a
trip a thread of the chain, at most DRAIN_BATCH of them, counted,
the program's batch of two standing in; THREADS_MAX * (40 + 53 * n)
+ 2 until X12b, a trip for every thread of the list), with at most
a batch of the chain RUNNABLE and on a FIFO and the rest left as
the remainder: the pass's exchanges take the whole remainder or the
whole list (drain_takes_rest, drain_takes), a thread leaves the
drainer's chain only by the store that makes it RUNNABLE, after its
insert, or with the chain's rest as the remainder (drained,
drain_leaves), and the chain is empty outside the drain
(chain_out). The whole pass is over within SCHED_MAX n =
DRAIN_BATCH * (41 + 53 * n) + 428 + 318 * n (schedule_bounded): the
model's value for S, lock waits included; THREADS_MAX is in neither
(THREADS_MAX * (40 + 53 * n) + 419 + 318 * n until X12b).
The steps counted are those of the
CPU waited on at the time: the CPU itself, or the holder of the
ticket being served while it spins, or the pusher of a link it reads
as pending. That is what can be bounded with nothing assumed about
how the CPUs are interleaved; where every CPU steps at least once in
every F steps, the pass is over within F * SCHED_MAX n steps of all
CPUs (schedule_fair). That a CPU reaches its drain is the next
guarantee.
OF THE RUNNING TEXT (whole4.lean's program, the kernel's enqueue at
the three sites; whole4_live.lean, whole4_pass.lean; PLAN.md, G8p,
Part 2, L1). A pass, from the remainder's exchange to the return, in
the same unit (steps of the CPU waited on at the time) and with what
the build charges those steps (`Costs`: `adm` at the pass's own
entry to an acquire, `record` at the step into a lock section, `drop`
at a release, `serve` at the finish's corelock_serve; `core`, a
served tenure's cost to those behind it), is within

    SCHED_MAX_OF K n = DRAIN_BATCH * TB + 11 + B142, where
      W    = (n - 1) * (core + record + drop)
      LKE  = 40 + record + drop + W     an enqueue's wait and tenure
      LKP  = 53 + record + drop + W     a pick's
      TB   = 19 + adm + LKE             a drained thread
      B142 = 150 + 6 * adm + LKE + 5 * LKP    (25 of it the pick's
                                              limit, LIMIT_MAX)

(`pass_bounded`, for every K with CORE <= core and serve <= adm +
51; n at most NCPU): DRAIN_BATCH + 6 queue operations, each at most
adm + n * (core + record + drop) with its own tenure among the n,
and the pass's own steps between them. Its instances:
  with nothing charged (the model's own steps, for comparison),
  SCHED_MAX n = DRAIN_BATCH * (6 + 53 * n) + 148
  + 318 * n (`schedule_bounded`, `sched_max_eq`): 4 908 at n = 4.
  It is below whole3_live's expression although the section is 19
  longer, because that ranking budgeted n tenures ahead of a ticket
  and this one the n - 1 there can be (`wait_le`);
  with the permanent lock-order checker's counts
  (concurrency/lockorder_cost.lean: record 22; drop 18 of a run-queue
  lock, the newest held; admission ADMISSION_RQ = 54: constant-time
  ccb[] offset lookup, 9, independent of MAX_CPUS; the way in and to
  the ticket, 30; the test below, 3; one trip of the order check, 12;
  PEB-1129),
  SCHED_MAX_C n = DRAIN_BATCH * (60 + 93 * n) + 472 +
  558 * n (`checked_pass_bounded`, `sched_max_c_eq`), 9 616 at
  n = 4 (`sched_max_c_four`; 10 383 before PEB-1129). The order check
  makes a trip a core lock the CPU holds, and nothing is assumed of
  how many those are:
  the checker panics where a run-queue-class lock is taken by a
  masked caller, as a pass is, over
  more than RQ_UNDER = 1 core lock (concurrency/lockorder.c,
  core_check's first test, since 2026-11-28; the owner, 2026-11-27:
  a panic before a state nobody has read). The one is the
  sleep-queue lock a blocker holds across its pass, to the finish's
  serve. So the bound is of a kernel that has not panicked, and
  the witness of a returning admission carries the test passed
  (whole4_checked.lean, `Admission.gate`). Were a trip charged for
  every entry of the record, 16, the same pass would be 13 576
  (`sched_max_unasserted_four`).
  with the checker's counts and m lenders beside the n CPUs
  (whole4_jh.lean; PEB-1165, 2026-12-14): the costs are the same but for
  a tenure's `core`, 69, a lender's requeue being the longest section of
  any party (CHECKED_L), and the parties at a queue's lock are n + m:
  SCHED_MAX_CL n m = DRAIN_BATCH * (44 + 109 * (n + m)) + 376 + 654 * (n
  + m) (`joint_checked_pass_bounded`, `sched_max_cl_eq`), 20 264 at n =
  m = 4 (`sched_max_cl_44`), WHICH IS THE KERNEL'S: a lender for every
  CPU. The checker's steps at a lender's are witnessed as a CPU's are
  (`LenderExtra`: the lent admission at its ticket's fetch, the record
  at the poll that finds the ticket served, the drop at a release). A pass never waits
  on a lender's admission (it awaits a lender only while the lender
  holds a ticket), so the pass keeps ADMISSION_RQ; a lender's own call
  is charged its lent admission, within ADMISSION_MAX = 231 (LEND_K):
  LEND_CALL_MAX_C n m, 1 126 at n = m = 4
  (`lender_checked_call_bounded`, `lend_call_max_c_44`). The count of
  parties is two-fold where m = n (each CPU once in its pass, once
  lending, never both): sound, and about twice what the kernel can do;
  the tighter system is PEB-1188.
The finish's corelock_serve is the wrapper's and then the real serve,
one `prim` step of the program. The wrapper panics unless the lock is
the one core lock the CPU holds, and empties the record: no search
and no copy, 13 steps (`servePath`), charged `serve` on the finish's
blocked arm, which is shorter than the yielding arm's enqueue, so it
is in no figure. One enqueue outside a pass, from the thread's
assignment through the preempt_enable after its release: WORK_OF K n
= 9 + adm + LKE (`work_bounded`), 208 at n = 4 with nothing charged,
422 with the checker's counts and 906 with the kernel's lenders too
(WORK_CL 4 4, `joint_checked_work_bounded`, `work_cl_44`). On executions (whole4_sim.py: 3 529
passes of one to four CPUs, both builds ranked at every step): the
ranking never rose; the longest pass seen was 1 077 of the 3 831 the
bound is at the program's own batch of two and n = 4 (1 108 of 2 343
at n = 2), so on random and crowding schedules the bound is slack by
more than 2: every one of the 22 operations is budgeted behind n - 1
whole tenures. On the kernel (the checker's record probed at every core
lock's acquire, release and serve over every boot case and every
differential program, 110 boots, before the assertion was placed): no
run-queue-class lock was taken over more than one core lock, the one
a sleep-queue lock; every serve was of the one lock held; every drop
of every class found its lock the newest.
The parts of the pass, of the running text since G8p's L3
(whole4_fair.lean, in the model's own steps): a ticket at a run
queue lock is released within n * CORE of being taken
(`tenure_bounded`: the n - 1 ahead and its own, where the loop
before's ranking had n + 1); the drain is over within DRAIN_MAX n =
DRAIN_BATCH * (6 + 53 * n) + 11 (`drain_bounded`), 3 499 at n = 4;
someone is always waited on (`waits`), so where every CPU steps in
every F steps the pass is over within F * SCHED_MAX n steps of all
CPUs (`schedule_fair`). What the drain takes and leaves
(drain_takes_rest, drain_takes, drained, drain_leaves, chain_out)
is still of the loop before: "What the kernel runs", above.

Shared futexes (PEB-1207). The two-word channel uses an odd file ID and
byte offset or an aligned space address and VA. WAIT samples the word
and validates the mm sequence under the source lock. CMP_REQUEUE does so
under the ordered pair before any wake or move. sleepq_checked proves
the failure branch skips both operations. The sample and header pins are
trusted primitives.

A move to a private key takes a destination space header pin. The caller
drops displaced pins outside the locks. The returning waiter disposes of
its last pin on every dequeue path, including timeout and signal.
Batches may interleave.

A masked wake scans the locked bucket in list order. next_on tests
both channel words and skips disjoint masks without using a wake.
The safety proof allows either result for the mask test. Its C
expression reads a field the waiting thread sets before enqueue and
leaves unchanged while linked. The internal zero mask disables the
filter for kernel wakes and requeue. Kicks never use next_on.

What the cap on threads bounds. At most THREADS_MAX threads are
alive (threads/INVARIANTS.md, "Threads are capped": at most
thread_cap, the number the boot fixed, which is at most THREADS_MAX,
the compile-time maximum; the bounds here are in the maximum and so
hold for every cap the boot can fix, and for none past it), and the
loops
here that make a trip a thread are bounded in that name, each a
theorem of the program that has the loop, no discipline assumed
where the module assumes none (PLAN.md, X11c; X11d builds the
masked stretches' bounds on them):

  the pass's drain: a CPU's wake list holds at most THREADS_MAX
    threads, and so does the chain a drainer has taken, of the
    scheduler's whole loop (whole3_cap.lean, `wake_list_capped`,
    `drain_chain_capped`; n at most NCPU) and of the wake list's own
    program for any number of CPUs (wakebatch_cap.lean, the same two
    names);
  the sleep queues: a queue's list holds at most THREADS_MAX waiters
    (sleepq_cap.lean, `queue_capped`). Distinct-channel moves and wakes run
    over their counts, which the caller bounds (the futex's
    FUTEX_BATCH; trusted), and inside each trip scans the list from
    its head: counts times list, quadratic in the cap at worst. The
    trips themselves are not stated. For requeue to the same channel
    only the wake share uses that loop. Under the same lock the move
    share counts the lesser of the request and the number of remaining
    matching waiters. It preserves shared memory and takes at most
    8 * list length + 4 model instructions (sleepq_same.lean,
    `count_same`, the count run alone on a chain that does not
    change). In the concurrent program the chain does not change:
    while a CPU holds a lock no other CPU's step writes the lock's
    head or the link or the channel of a thread on its list
    (sleepq_count.lean, `bucket_stable`), and the count's own
    instructions store nothing (`count_quiet`). So at the instruction
    that adds the count to the answer, what is added is the number of
    threads on the held lock's list whose channel is the one asked
    for, both words, capped at the move budget (`count_moved`,
    `count_added`), and `count_same`'s hypothesis holds where the
    count begins, of a list at most THREADS_MAX long
    (`count_same_held`). Under x86-TSO the counting CPU's store
    buffer is empty throughout the scan (`count_buf_empty`). Memory
    and the drained view agree on the held list's head, links and
    channel words (`count_bucket_tso`). The count and the addition
    use that list in the drained view (`count_moved_tso`,
    `count_added_tso`), as does the run alone at entry
    (`count_same_held_tso`). A thread whose kick is in flight is counted
    if its channel still matches: it is still queued, as Linux
    counts it. The trusted syscall gives this scan its move budget
    once, in the last wake batch.
    The scan is a run with preemption off, under the sleep-queue
    lock and unmasked, of at most 8 * THREADS_MAX + 4 model
    instructions: the longest section of a sleep-queue lock. No
    bound charges it: INTR_OFF_MAX has no term for it (no masked
    stretch takes a sleep-queue lock), and CORE_MAX, which would,
    is backed by no theorem (PEB-1148).

The sizes the instances fix are the cap's stand-ins, each compared
with THREADS_MAX by one `decide` and read nowhere else in these
modules: whole3's twelve thread records (`twelve_capped`),
wakebatch.lean's NTHREADS = 64 (`nthreads_capped`), sleepq.lean's
NTH = 4 (`nth_capped`). From X11d to X12b the pass's SCHED_MAX n
and DRAIN_MAX n held the cap (`THREADS_MAX * TB n`); since X12b they
hold DRAIN_BATCH and the cap is in the count of passes instead
(whole3_pass.lean, PASSES_MAX, by `LH_len` and
`drain_chain_capped`). The theorems are still of the program with
twelve records and a batch of two; the bounds' expressions are the
kernel's.

The drain in batches (PLAN.md, X12b; the kernel's since the switch
of 2026-11-16: scheduler/wakelist.c is emitted from wakebatch.lean).
A pass takes the remainder its CPU's last pass left (the CCB's
wake_rest; in the model a second word of the heads' array, at the
CPU's index plus MAX_CPUS, so a remainder is a wake list to every
invariant), or its list when there is none, makes at most
DRAIN_BATCH threads of that chain runnable, leaves the rest as the
remainder and asks for another pass (wakelist_rearm: the reschedule
interrupt to itself, latched while the pass is masked) when a
remainder is left or the pass began with one and so did not look at
its list. Proved, of the wake list's own program for any number of
CPUs (wakebatch.lean, with wakebatch_irq, wakebatch_tso,
wakebatch_tso_irq, wakebatch_cap) and of the scheduler's whole loop
on at most NCPU (whole3.lean and the modules over it;
whole3_renum.py is the map from the pcs of the program before, the
whole-list drain's, whose modules are gone):
  a remainder is a wake list like any other: the lists, the
    remainders and the drainers' chains are duplicate-free and
    pairwise disjoint, a WAKING thread is on exactly one of them or
    with its waker, and the store that leaves a remainder is to an
    empty word (wakebatch.lean: `chains_separate`,
    `waking_in_flight`, `rest_empty`; whole3_w.lean: `JW`, `WC.rz`,
    `JW.leaveStep`);
  a thread stops being on its CPU's list, remainder or chain by one
    step only, the drain's store that makes it RUNNABLE on a run
    queue (whole3_pass.lean, `unlisted_runnable`);
  while it stays there its CPU enters at most PASSES_MAX = ceil
    (THREADS_MAX / BATCH) + 1 + (THREADS_MAX - 1) / BATCH passes
    (whole3_pass.lean, `passes_bounded`, by a count no step raises
    and the pass's entry lowers, `passes_step`): the passes a
    remainder found at the push can take, the pass that takes the
    list, and the passes its chain then needs. A thread woken alone
    waits one pass. BATCH is the program's batch, 2, and the
    kernel's DRAIN_BATCH is 16: PASSES_MAX is proved with 2, and with
    16 in its place it is read, not proved (PLAN.md, X12b, "What is
    left" (4));
  and a pass comes: while a CPU has a thread on its list or as its
    remainder, its reschedule clock is running or it is inside its
    drain, the drain's own call a start of the clock (loop_ipi3.lean,
    `listed_sent`), and from outside the drain it is at a pass's
    entry within SCHED_MAX n + IPI + WORK n + 1 awaited steps
    (`listed_enter_bounded`).
Not proved: the count of passes, the bound to a pass's entry and the
pass's own bound as one bound in steps from the wake. The
simulators run the batched program with these checks
(whole3_sim.py: every listed thread runnable within the passes
named; loop_irq3_sim.py, whole3_d_sim.py, loop_tso3_sim.py,
whole3_rq_sim.py).

The requeue is not masked. The sleep-queue lock is taken unmasked,
so no trip of a requeue or a wake is inside a masked stretch of its
own CPU. Before 2026-11-15 a masked stretch met them as the holder
a kick made by a callout's function waited behind, under the
callout lock; a callout's function is called outside that lock and
unmasked now (time/INVARIANTS.md; PLAN.md, X12a (i)), so a timeout's
kick waits for the sleep-queue lock unmasked.

The kick's rounds. sleepq_kick goes round its loop when the thread's
queue index changed between the kick's read of it and its taking of
that queue's lock. Until 2026-11-15 a requeue moved a marked thread
like any other and nothing limited the rounds: one kick, two
thousand of them (sleepq_kick_sim.py as it was). The owner chose
X11c's (3)(a) (PLAN.md, X12a (ii)): sleepq_requeue reads the mark
of the thread it found, under the lock and after a fence, and where
it is set does not move the thread but ends its wait with the mark
it has (dequeue_wake), counting it as one of the moved. Proved of
the emitted program for any number of CPUs, under sequential
consistency and x86-TSO (sleepq_inv.lean, `requeue_moves_unmarked`;
the family's theorems stand over the new program: lists_ok,
wake_blocked with the fourth wake, kick_in_flight, wait_reason,
lock_excl, wake_takes_one, queue_capped, and their _tso forms): a
requeue is in its move only having read the mark clear, and in the
other arm with the mark it read, not 0, as the reason.
So, while a kicked thread's mark stays set, which is until its next
wait begins, its index changes at most three times: its own
publication (then its own retraction: it reads the mark), one move
by a requeue that read the mark before the kick set it, and one
dequeue; a round needs a change after a read that was not 0, and a
read of 0 ends the loop. KICK_ROUNDS_MAX = 2. A timeout's kick never
sees its thread begin a new wait: the wait cancels its callout
before it returns, and callout_cancel returns only when the function
has (time/callout_thm.lean, cancel_sync). A signal's kick may: the
thread can return and wait again while the sender's kick is in
flight, the new wait clears the mark, and requeues may then move it
again; such a kick is for a wait that has ended, and its rounds are
bounded only until that clearing.
Proved since X12f, of this program for any number of CPUs up to NTH
(scheduler/sleepq_kick.lean, `kick_rounds`): from a kick's
compare-and-swap of the mark until the first clearing of its
thread's mark after it, the kick's CPU goes round at most
KICK_ROUNDS_MAX = 2 times for that thread, whatever every CPU does.
Not "between two clearings", as first asked: after a clearing the
mark is 0, requeues move the thread freely, and a kick in flight
with a stale read goes round once a move (sleepq_kick_sim.py,
schedule D, five rounds against five requeues); such a kick is for
a wait that has ended. The ranking is the one written here before,
`mu`: the changes left to the thread's index (`chg`: 1 while it is
not 0; 1 for a requeue past its read of a clear mark with the thread
in hand; 2 for the thread's own CPU between its clearing and its
publication) plus 1 while the kick holds a stale read. While the
mark is set no step raises it but the thread's own clearing, and a
round lowers it (`mu_step`, `mark_step`); `chg` is at most 2 in
every reachable state (`chg_le`: one requeue at most has the thread
in hand, and none while its CPU is before its publication), and the
kick's read is fresh just past its compare-and-swap. The step is a
table of the text (`kOK`, `k_tbl`) with ten pcs by name. A timeout's
kick: given callout_cancel's synchrony as a named hypothesis
(`CancelSync`: its thread begins no wait while the kick is in
flight; time/callout_thm.lean's cancel_sync, another program's
theorem, not joined), every round of the kick to its return is
counted, at most 2 (`timeout_kick_rounds`). A signal's kick has the
first theorem only.
On executions (scheduler/sleepq_kick_sim.py, every clause of the
invariant checked at every step, and `mu` after every step for
every CPU as the kick and every thread): the old schedule, a
hundred requeues against one kick, one round; a requeue that read
the mark before the kick, one; that and a wake between the kick's
second read and its lock, two (mu 2, 1, 0 from the kick's
compare-and-swap in both); and on random runs no kick goes round
more than twice before its thread's next clearing. No masked
stretch needs the count: since X12a (i) a timeout's kick runs
unmasked on the timer thread, and a signal's runs under proc_lock,
unmasked.

The tick brings a CPU to the scheduler. A CPU in its thread's own
code is at its drain's exchange within TS + WORK n + 1 steps, and a
CPU anywhere within ENTER_MAX n TS = SCHED_MAX n + TS + WORK n + 1:
the rest of the pass it is in, the slice, and the stretch the tick
finds it in, which it finishes. Proved of the same program (n at most
NCPU) on the schedules the tick allows (scheduler/loop_irq4.lean, of
the loop the kernel runs since 2026-11-28: enter_bounded,
arrival_bounded, enter_fair; scheduler/loop_irq3.lean of the loop
before:
enter_bounded, work_bounded; enter_fair, F times as many steps of all
CPUs where every CPU steps in every F). The tick is a discipline on
the schedules, since the program has no interrupt: each CPU has a
clock, which counts the steps of the CPU it waits on from the last
reset of its slice (schedule's stores of SLICE_TICKS) and may run
faster, and once it has reached TS the choice that keeps a CPU in its
thread's work is made for the drain. The steps counted, and the
clock's, are those of the CPU waited on at the time, as above. In the
program a thread's work is the test's arrivals (a thread made
runnable here, or pushed to another CPU's wake list), a tick ends it
between two of them, and WORK n = 47 + 53 * n is one arrival with its
run queue's lock and the waits for it: the model's value, outside
schedule, for the stretch INTR_OFF_MAX and CORE_MAX bound. Without
the discipline there is no bound: on one CPU a schedule that never
makes the choice keeps the CPU from its drain for ever, every step
its own (lax_runs_on). Read, not proved: that the kernel's schedules
are the discipline's, which is the Tick and the return from interrupt
honouring need-resched (Relies), sched_tick's count of SLICE_TICKS
(and since 2026-12-02 only where a thread of the running thread's
level or better is queued on the CPU: with only worse levels queued
the kernel's tick does not enter the pass at the slice's end, by
design, and this guarantee is then not given of the kernel;
"Preemption is bounded", the slice's end),
the idle loop's entry after every interrupt, and no masked stretch
outlasting a period T, a tick raised while one is latched being lost;
and that a period is at most so many steps of the CPUs waited on (at
any instant a CPU waits on one CPU, and none executes more than a
bounded number of instructions in a period). The reschedule
interrupt needs no clause of its own here: it sets need-resched
early, and the discipline's clock may run fast. What it promises, a
wake answered within IPI_MAX, is "Wake lists are drained" below.

Interrupt threads preempt. Because interrupt threads outrank user
threads and the stub wake marks need-resched, a device's interrupt
thread is running within INTR_OFF_MAX + CORE_MAX + S instructions of
its stub completing, if it outranks everything runnable on its CPU.
This is the "preemption is bounded" guarantee applied to the stub
wake, and it is the whole of the kernel's interrupt-response latency
beyond the stub.
