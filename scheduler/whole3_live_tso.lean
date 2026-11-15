-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole3_live
import scheduler.loop_tso3
import model.SwitchRun

/-!
# scheduler/whole3_live_tso.lean

The third family's twin of scheduler/whole2_live_tso.lean (PLAN.md, X12b):
that module's statements and proofs over scheduler/whole3.lean's
program, the scheduler loop with the wake list's drain in batches, at
that program's pcs (scheduler/whole3_renum.py is the map), in
`Scheduler.Whole3`. What follows is that module's account with the
names and the pcs this family's: where it says "the second family" it
is this one that is meant, and where it says what the drain does
(that it takes its CPU's whole list and empties it), scheduler/
whole3_live.lean's header is the account that holds: a pass takes the
remainder or the list and makes at most a batch runnable.

PLAN's 7e under x86-TSO: scheduler/whole3_live.lean's bounds, of the
loop's program on the store-buffer machine with a switch's save in
the buffer (model/Switch.lean; scheduler/loop_tso3.lean has the
state theorems).

The bounds are counts of steps, and a state theorem does not carry a
count: an instruction of the machine is an SC step made later, at its
store's flush or its CPU's next locked instruction. What carries it is
how the lagging state moves (model/SwitchRun.lean): along any run of
the machine the lagging states are an SC run made of steps of the
CPUs whose events they are, so the ranking bounds it as it stands;
and a machine in which every CPU executes and every buffer flushes
reaches the goal in a bounded number of events.

* `schedule_bounded_tso`, `drain_bounded_tso`, `tenure_bounded_tso`:
  along every run of the machine, in the lagging run, the CPUs waited
  on take at most `SCHED_MAX n`, `DRAIN_MAX n`, `(n + 1) * CORE` SC
  steps between them while `d` is in `schedule`, in its drain, holds
  a ticket. Who is waited on is read in the lagging state: there the
  drain's wait for a PENDING link ends when the pusher's store of the
  link is in memory, which is when a drainer on the machine can read
  it.
* `schedule_fair_tso`: if in every `Fq` consecutive events of the
  machine every CPU executes an instruction and every buffer flushes
  an entry (or is empty), then within `2 * Fq * SCHED_MAX n` events of
  the drain's exchange `d` has returned from `schedule` in the lagging
  state: it has executed every instruction of the pass and every
  store before its return is in memory. The 2 is the store buffer's:
  an awaited CPU's instruction may leave a store pending and move
  nothing until its next flush.

The lagging state exists for every state the machine reaches
(`lag_exists`). Not here: `Fq` in the hardware's terms. That a buffer
drains within a bound is a line of arch/x86_64/INVARIANTS.md's kind,
as INTR_OFF_MAX is, and is not yet one.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Scheduler.Whole3
open Model Model.Switch

variable {n : Nat} {F : SysF n} {s : Sys n}

/-- Every state the machine reaches has a lagging state. -/
theorem lag_exists (hn : n ≤ Scheduler.Loop.NCPU) (h : ReachF prog (initF n) F) :
    ∃ s : Sys n, LagInv prog (fun pc => Wb pc = true) F s :=
  switch_tso windows (stable hn) h

/-- **`schedule` is bounded, on the machine.** From the drain's
exchange in the lagging state, along any run of the machine, the
lagging run is made of steps of the CPUs that moved, and in it the
CPUs `d` waits on take at most `SCHED_MAX n` steps between them
before `d` has returned. -/
theorem schedule_bounded_tso (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n)
    (hL : LagInv prog (fun pc => Wb pc = true) F s) (hp : (s.cpu d).pc = 70) (τ : TraceT n) :
    ∃ σ : Trace n, LagInv prog (fun pc => Wb pc = true) (runF prog F τ) (runTrace prog s σ) ∧
      (∀ x ∈ σ, ∃ e ∈ τ, evCpu e = x.1) ∧
      ∀ c, Awaited prog (InSched d) (Aw d) s σ c → c ≤ SCHED_MAX n := by
  obtain ⟨σ, h1, h2⟩ := lag_run windows (stable hn) τ hL
  exact ⟨σ, h1, h2, fun c ha => schedule_bounded hn d hL.reach hp ha⟩

/-- **The drain is bounded, on the machine.** -/
theorem drain_bounded_tso (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n)
    (hL : LagInv prog (fun pc => Wb pc = true) F s) (hp : (s.cpu d).pc = 70) (τ : TraceT n) :
    ∃ σ : Trace n, LagInv prog (fun pc => Wb pc = true) (runF prog F τ) (runTrace prog s σ) ∧
      (∀ x ∈ σ, ∃ e ∈ τ, evCpu e = x.1) ∧
      ∀ c, Awaited prog (InDrain d) (Aw d) s σ c → c ≤ DRAIN_MAX n := by
  obtain ⟨σ, h1, h2⟩ := lag_run windows (stable hn) τ hL
  exact ⟨σ, h1, h2, fun c ha => drain_bounded hn d hL.reach hp ha⟩

/-- **A ticket's tenure is bounded, on the machine.** -/
theorem tenure_bounded_tso (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n)
    (hL : LagInv prog (fun pc => Wb pc = true) F s) (τ : TraceT n) :
    ∃ σ : Trace n, LagInv prog (fun pc => Wb pc = true) (runF prog F τ) (runTrace prog s σ) ∧
      (∀ x ∈ σ, ∃ e ∈ τ, evCpu e = x.1) ∧
      ∀ c, Awaited prog (Holding d) (Aw d) s σ c → c ≤ (n + 1) * CORE := by
  obtain ⟨σ, h1, h2⟩ := lag_run windows (stable hn) τ hL
  exact ⟨σ, h1, h2, fun c ha => tenure_bounded hn d hL.reach ha⟩

/-- **Under a machine that keeps moving.** If in every `Fq` consecutive
events every CPU executes an instruction and every buffer flushes, `d`
has returned from `schedule`, in the lagging state, within
`2 * Fq * SCHED_MAX n` events of the drain's exchange. -/
theorem schedule_fair_tso (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n) {Fq : Nat}
    (hL : LagInv prog (fun pc => Wb pc = true) F s) (hp : (s.cpu d).pc = 70) {τ : TraceT n}
    (hF : FairF Fq τ) (hlen : 2 * Fq * SCHED_MAX n ≤ τ.length) :
    Gone prog (fun pc => Wb pc = true) (InSched d) F s τ :=
  lag_fair_exit windows (stable hn) (ranked hn d) (waits hn d) _ F s τ hL
    (by unfold InSched inSched; omega) (meas_entry hn d hL.reach hp) hF hlen

/-- info: 'Scheduler.Whole3.schedule_bounded_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms schedule_bounded_tso

/-- info: 'Scheduler.Whole3.schedule_fair_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms schedule_fair_tso

end Scheduler.Whole3
