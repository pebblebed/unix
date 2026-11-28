-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole4_fair
import scheduler.loop_tso4
import model.SwitchRun

/-!
# scheduler/whole4_live_tso.lean

The pass's bounds under x86-TSO, of the program the kernel runs
(PLAN.md, G8p, Part 2, L3): scheduler/whole3_live_tso.lean's
statements over scheduler/whole4.lean's program, the loop whose
enqueue reads the thread's level under the queue's lock, on the
store-buffer machine with a switch's save in the buffer
(model/Switch.lean; scheduler/loop_tso4.lean has the state theorems).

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
  on take at most `SCHED_MAX n`, `DRAIN_MAX n`, `n * CORE` SC steps
  between them while `d` is in `schedule`, in its drain, holds a
  ticket (scheduler/whole4_live.lean and whole4_fair.lean's bounds).
  Who is waited on is read in the lagging state: there the drain's
  wait for a PENDING link ends when the pusher's store of the link is
  in memory, which is when a drainer on the machine can read it.
* `schedule_fair_tso`: if in every `Fq` consecutive events of the
  machine every CPU executes an instruction and every buffer flushes
  an entry (or is empty), then within `2 * Fq * SCHED_MAX n` events of
  the drain's exchange `d` has returned from `schedule` in the lagging
  state. The 2 is the store buffer's.

The enqueue's scan of the levels reads the thread's base and its
lending counts under the queue's lock with the reader's buffer empty
(the exchange before it drains it), so it is in no window, and
loop_tso4's per-instruction check passes on this listing as it stood
on whole3's. The bounds are of the model's steps; the lock-order
checker's work under TSO is not counted here.

The lagging state exists for every state the machine reaches
(`lag_exists`). Not here: `Fq` in the hardware's terms.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Scheduler.Whole4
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
    (hL : LagInv prog (fun pc => Wb pc = true) F s) (hp : (s.cpu d).pc = 83) (τ : TraceT n) :
    ∃ σ : Trace n, LagInv prog (fun pc => Wb pc = true) (runF prog F τ) (runTrace prog s σ) ∧
      (∀ x ∈ σ, ∃ e ∈ τ, evCpu e = x.1) ∧
      ∀ c, Awaited prog (InSched d) (Aw d) s σ c → c ≤ SCHED_MAX n := by
  obtain ⟨σ, h1, h2⟩ := lag_run windows (stable hn) τ hL
  exact ⟨σ, h1, h2, fun c ha => schedule_bounded hn d hL.reach hp ha⟩

/-- **The drain is bounded, on the machine.** -/
theorem drain_bounded_tso (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n)
    (hL : LagInv prog (fun pc => Wb pc = true) F s) (hp : (s.cpu d).pc = 83) (τ : TraceT n) :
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
      ∀ c, Awaited prog (Holding d) (Aw d) s σ c → c ≤ n * Whole3.CORE := by
  obtain ⟨σ, h1, h2⟩ := lag_run windows (stable hn) τ hL
  exact ⟨σ, h1, h2, fun c ha => tenure_bounded hn d hL.reach ha⟩

/-- **Under a machine that keeps moving.** If in every `Fq` consecutive
events every CPU executes an instruction and every buffer flushes, `d`
has returned from `schedule`, in the lagging state, within
`2 * Fq * SCHED_MAX n` events of the drain's exchange. -/
theorem schedule_fair_tso (hn : n ≤ Scheduler.Loop.NCPU) (d : Fin n) {Fq : Nat}
    (hL : LagInv prog (fun pc => Wb pc = true) F s) (hp : (s.cpu d).pc = 83) {τ : TraceT n}
    (hF : FairF Fq τ) (hlen : 2 * Fq * SCHED_MAX n ≤ τ.length) :
    Gone prog (fun pc => Wb pc = true) (InSched d) F s τ :=
  lag_fair_exit windows (stable hn) (ranked hn d) (waits hn d) _ F s τ hL
    (by unfold InSched inSched; omega) (meas_entry d hp) hF hlen

/-- info: 'Scheduler.Whole4.schedule_bounded_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms schedule_bounded_tso

/-- info: 'Scheduler.Whole4.schedule_fair_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms schedule_fair_tso

end Scheduler.Whole4
