-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole4_jr
import scheduler.loop_ipi4

/-!
# scheduler/whole4_jx.lean

THE RESCHEDULE INTERRUPT WITH LENDERS BESIDE THE LOOP: WHAT IS TO BE
PROVED (Linear PEB-1179). STATEMENTS ONLY, as scheduler/whole4_jr.lean's
are: the discipline over the joined system and five statements.
NOTHING IN THIS FILE IS A THEOREM but that the discipline stops
nobody (`jresched_total`); the five are proved in
scheduler/whole4_jz.lean. The system is scheduler/whole4_la.lean's
(`Joint n m`); the count is whole4_jq.lean's (`jact`).

scheduler/loop_ipi4.lean has these five of the loop ALONE.

## The discipline

`jresched IPI` is loop_ipi4's `resched IPI` with the lenders in the
count:

* CPU `c`'s clock is started by a push onto `c`'s wake list (a CPU's
  exchange at pc 78 with `d = c`) and by `c`'s own call for another
  pass (pc 140); it counts the steps of whoever `c` waits on, a CPU
  or a lender (`JAw c`), never slower; and it is stopped by the
  exchange that begins `c`'s pass (pc 83).
* Once the clock has reached `IPI`, `c`'s choice of `more` is 0.
* A lender starts no clock, stops none, and its steps are never
  refused. (A lender pushes on no wake list: its path writes no
  `whead`, decided in scheduler/whole4_jz.lean.)

## The statements

* `JointListedSent`: while a CPU has a thread on its wake list or
  left as its remainder, its clock is running or it is inside its
  drain (84 to 140), on every schedule from no clock running.
* `JointWakeEnterBounded`: a CPU whose clock is running is at its
  pass's entry before those it waits on, CPUs and lenders, have
  taken `SCHED_MAX_L (n + m) + IPI + WORK_L (n + m) + 1` steps.
  `JointWakeWorkBounded`: `IPI + WORK_L (n + m) + 1` from outside
  `schedule`.
* `JointListedEnterBounded`: so is a CPU with a thread listed or
  left over that is outside its drain.
* `JointWakeEnterFair`: `F` times as many steps of all, where every
  CPU and every lender moves in every `F`.

The constants are whole4_jr.lean's: the plain lock with a lender's
tenure, `n + m` parties.

## What is read of the kernel, not proved

That the kernel's schedules are this discipline's: the reschedule
interrupt delivered within IPI_MAX of the push and of the drain's
call (scheduler/loop_ipi4.lean's header says where the target is
unmasked); and, as whole4_jr.lean's header says of the tick, that a
clock may count a lender's steps (the `m = n` reading) and the
count of `n + m` parties.

## What these do not say

How many passes a listed thread waits through. Nothing of more
than NCPU = 4 CPUs (Linear PEB-1177) or of x86-TSO (PEB-1182).
-/

set_option warningAsError true
set_option autoImplicit false

namespace Scheduler.Whole4
open Model

variable {n m : Nat}

/-! ## The discipline -/

/-- The reschedule interrupt of the joined system, delivered within
`IPI`. -/
def jresched (IPI : Nat) : Actors.Pace (Joint n m) (Fin n ⊕ Fin m) (Sent n) where
  ok c x b v := ∀ k, b = .inl k → atMore (x.p.cpu k).pc → ∀ t, c k = some t → IPI ≤ t → v ≠ 1
  next c x b _ c' := ∀ d : Fin n, ¬ (b = .inl d ∧ (x.p.cpu d).pc = 83) →
    (∀ t, c d = some t → ∃ t', c' d = some t' ∧ t ≤ t' ∧ (JAw d x b → t < t')) ∧
    (∀ k, b = .inl k → pushTo (x.p.cpu k) d.val → c' d ≠ none) ∧
    (b = .inl d → rearms (x.p.cpu d) → c' d ≠ none)

/-- The discipline stops no CPU and no lender. -/
theorem jresched_total (IPI : Nat) (c : Sent n) (x : Joint n m) (b : Fin n ⊕ Fin m) :
    ∃ c', (jresched IPI : Actors.Pace (Joint n m) (Fin n ⊕ Fin m) (Sent n)).ok c x b 0 ∧
      (jresched IPI : Actors.Pace (Joint n m) (Fin n ⊕ Fin m) (Sent n)).next c x b 0 c' := by
  refine ⟨fun d => some ((c d).getD 0 + 1), fun _ _ _ _ _ _ => by decide,
    fun d _ => ⟨fun t ht => ?_, fun _ _ _ => by simp, fun _ _ => by simp⟩⟩
  exact ⟨t + 1, by simp [ht], Nat.le_succ _, fun _ => Nat.lt_succ_self _⟩

/-! ## The statements -/

/-- I1. A LISTED CPU HAS ITS CLOCK RUNNING, OR IS IN ITS DRAIN. -/
def JointListedSent (n m : Nat) : Prop :=
  n ≤ Scheduler.Loop.NCPU → ∀ (IPI : Nat) (c : Sent n) (x : Joint n m),
    Actors.PReach jact (jresched IPI) (fun _ => none) (jinit n m) c x →
    ∀ d : Fin n, (x.p.g "whead" d.val ≠ 0 ∨ x.p.g "whead" (d.val + 8) ≠ 0) →
      c d ≠ none ∨ covered (x.p.cpu d)

/-- I2. THE RESCHEDULE INTERRUPT BRINGS A CPU TO ITS DRAIN, WITH
LENDERS: a CPU whose clock is running is at the exchange that begins
its drain before those it waits on have taken `SCHED_MAX_L (n + m) +
IPI + WORK_L (n + m) + 1` steps between them. -/
def JointWakeEnterBounded (n m : Nat) : Prop :=
  n ≤ Scheduler.Loop.NCPU → ∀ (d : Fin n) (IPI : Nat) (c0 c : Sent n) (x : Joint n m),
    Actors.PReach jact (jresched IPI) c0 (jinit n m) c x → ∀ t, c d = some t →
    ∀ (σ : Actors.Trace (Fin n ⊕ Fin m)) (k : Nat), Actors.Paced jact (jresched IPI) c x σ →
      Actors.Awaited jact (OutJ d) (JAw d) x σ k →
      k ≤ SCHED_MAX_L (n + m) + IPI + WORK_L (n + m) + 1

/-- I3. FROM A THREAD'S OWN WORK, outside `schedule`: the delivery
and one arrival. -/
def JointWakeWorkBounded (n m : Nat) : Prop :=
  n ≤ Scheduler.Loop.NCPU → ∀ (d : Fin n) (IPI : Nat) (c0 c : Sent n) (x : Joint n m),
    Actors.PReach jact (jresched IPI) c0 (jinit n m) c x → ∀ t, c d = some t →
    ¬ inSched (x.p.cpu d).pc →
    ∀ (σ : Actors.Trace (Fin n ⊕ Fin m)) (k : Nat), Actors.Paced jact (jresched IPI) c x σ →
      Actors.Awaited jact (OutJ d) (JAw d) x σ k → k ≤ IPI + WORK_L (n + m) + 1

/-- I4. A LISTED THREAD'S CPU COMES TO ITS NEXT PASS: a CPU with a
thread on its wake list or left as its remainder, outside its drain,
is at its next pass's entry within the same bound. -/
def JointListedEnterBounded (n m : Nat) : Prop :=
  n ≤ Scheduler.Loop.NCPU → ∀ (d : Fin n) (IPI : Nat) (c : Sent n) (x : Joint n m),
    Actors.PReach jact (jresched IPI) (fun _ => none) (jinit n m) c x →
    (x.p.g "whead" d.val ≠ 0 ∨ x.p.g "whead" (d.val + 8) ≠ 0) → ¬ covered (x.p.cpu d) →
    ∀ (σ : Actors.Trace (Fin n ⊕ Fin m)) (k : Nat), Actors.Paced jact (jresched IPI) c x σ →
      Actors.Awaited jact (OutJ d) (JAw d) x σ k →
      k ≤ SCHED_MAX_L (n + m) + IPI + WORK_L (n + m) + 1

/-- I5. UNDER A SCHEDULER: if every CPU and every lender moves in
every `F` consecutive steps of such a schedule, a CPU whose clock is
running is at its drain within `F` times the bound. -/
def JointWakeEnterFair (n m : Nat) : Prop :=
  n ≤ Scheduler.Loop.NCPU → ∀ (d : Fin n) (IPI F : Nat) (c0 c : Sent n) (x : Joint n m),
    Actors.PReach jact (jresched IPI) c0 (jinit n m) c x → ∀ t, c d = some t → OutJ d x →
    ∀ σ : Actors.Trace (Fin n ⊕ Fin m), Actors.Paced jact (jresched IPI) c x σ →
      Actors.Fair F σ → F * (SCHED_MAX_L (n + m) + IPI + WORK_L (n + m) + 1) ≤ σ.length →
      ∃ τ r, σ = τ ++ r ∧ ¬ OutJ d (Actors.runTrace jact x τ)

end Scheduler.Whole4
