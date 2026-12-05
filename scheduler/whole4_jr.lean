-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole4_jq
import scheduler.loop_irq4

/-!
# scheduler/whole4_jr.lean

WHAT BRINGS A CPU TO ITS PASS, WITH LENDERS BESIDE THE LOOP: WHAT IS
TO BE PROVED (Linear PEB-1180). STATEMENTS ONLY, as
scheduler/whole4_jq.lean's are: the tick's discipline over the
joined system, the bound's constants, and three statements. NOTHING
IN THIS FILE IS A THEOREM but that the discipline stops nobody
(`jtick_total`). The system is scheduler/whole4_la.lean's (`Joint n
m`: n CPUs of the loop, m lenders, one store); the count is
whole4_jq.lean's (`jact`: a step of a CPU or of a lender).

scheduler/loop_irq4.lean has these three of the loop ALONE
(`enter_bounded`, `arrival_bounded`, `enter_fair`); the precedent
with a requeue beside the loop is scheduler/whole3_qt.lean, of the
loop before this one.

## The discipline

`jtick TS` is loop_irq4's `tick TS` with the lenders in the count:

* CPU `c`'s clock counts the steps of whoever `c` waits on, a CPU
  or a lender (`JAw c`, whole4_jq.lean), from the last reset of its
  slice (the stores at pcs 202 and 215). It may run faster, never
  slower.
* Once the clock has reached `TS`, the CPU's choice of `more` (pcs
  21 and 81) is 0: it goes to its drain.
* A lender has no clock and its steps are never refused.

## The statements

* `JointEnterBounded`: from any state a schedule of the discipline
  reaches, CPU `d` is at its drain's exchange (pc 83) before those
  it waits on, CPUs and lenders, have taken `ENTER_MAX_L (n + m) TS`
  steps between them.
* `JointArrivalBounded`: from a state outside `schedule`, within
  `TS + WORK_L (n + m) + 1`.
* `JointEnterFair`: if every CPU and every lender moves in every
  `F` consecutive steps, within `F * ENTER_MAX_L (n + m) TS` steps
  of all of them.

## The constants

`ENTER_MAX_L N TS = SCHED_MAX_L N + TS + WORK_L N + 1` and
`WORK_L N = 27 + LKE LPLAIN N`: loop_irq4's `ENTER_MAX` and `WORK`
with whole4_jq.lean's `LPLAIN` for `PLAIN`, the plain lock with a
lender's tenure (`LENDER_TENURE_MAX`) for a ticket's. `N` is the
number of parties at a queue's lock, `n + m` here.

In the model's own steps, nothing charged for the lock-order
checker. That is parity with the loop alone and loses nothing the
kernel states: loop_irq4's three, and root_live4's and loop_ipi4's
that are built on them, are of the plain lock only, and no bound of
arch/x86_64/hal/intr_off_max.lean reads any of them.

## What is read of the kernel, not proved

* That the kernel's tick is this discipline (as loop_irq4.lean and
  arch/x86_64/INVARIANTS.md say of the loop alone).
* That a CPU's clock may count a lender's steps. The kernel's clock
  counts ticks of the CPU's own timer. A lender of the model is a
  party of its own; in the kernel a lender is a CPU inside the
  lender's bracket (scheduler/lender_prims.h, trusted: masked, one
  a CPU), so the kernel's instance is `m = n` and a lender's steps
  are some CPU's steps. The model does not tie lender `j` to CPU
  `j`.
* The count of parties: a bound here counts `n + m` parties at a
  lock where the kernel has at most `n` (a CPU inside the bracket
  is not also in a pass). An over-count, about twice at `m = n`,
  as in whole4_jq.lean.

## What these do not say

Nothing of more than NCPU = 4 CPUs (Linear PEB-1177) or of x86-TSO
(PEB-1182). Not that a queued thread is claimed (root liveness) or
that a woken CPU reaches its pass (the reschedule interrupt): those
are PEB-1179's, built on these. Not the bound by level (PEB-1181).
-/

set_option warningAsError true
set_option autoImplicit false

namespace Scheduler.Whole4
open Model

variable {n m : Nat}

/-! ## The discipline -/

/-- The tick, with timeslice `TS`, of the joined system: a clock for
each CPU that runs at least as fast as whoever that CPU waits on
steps, a CPU or a lender, reset with the slice, and a CPU's choice
of `more` forced to 0 once its clock has reached `TS`. -/
def jtick (TS : Nat) : Actors.Pace (Joint n m) (Fin n ⊕ Fin m) (Clock n) where
  ok c x b v := ∀ k, b = .inl k → atMore (x.p.cpu k).pc → TS ≤ c k → v ≠ 1
  next c x b _ c' :=
    ∀ d, (b = .inl d ∧ atReset (x.p.cpu d).pc) ∨ (c d ≤ c' d ∧ (JAw d x b → c d < c' d))

/-- The discipline stops no CPU and no lender: each has an allowed
step in every state. -/
theorem jtick_total (TS : Nat) (c : Clock n) (x : Joint n m) (b : Fin n ⊕ Fin m) :
    ∃ c', (jtick TS : Actors.Pace (Joint n m) (Fin n ⊕ Fin m) (Clock n)).ok c x b 0 ∧
      (jtick TS : Actors.Pace (Joint n m) (Fin n ⊕ Fin m) (Clock n)).next c x b 0 c' :=
  ⟨fun d => c d + 1, fun _ _ _ _ => by decide,
    fun d => Or.inr ⟨Nat.le_succ _, fun _ => Nat.lt_succ_self _⟩⟩

/-- `d` is not at its drain's exchange: the goal pending. -/
def OutJ (d : Fin n) (x : Joint n m) : Prop := (x.p.cpu d).pc ≠ 83

/-! ## The constants -/

/-- A thread's work that a tick does not cut short, with lenders:
one arrival, its enqueue's lock and the waits for it at `N`
parties, and the way to the drain. loop_irq4's `WORK` with a
lender's tenure for a ticket's. -/
def WORK_L (N : Nat) : Nat := 27 + LKE LPLAIN N

/-- The bound: the rest of a pass, the slice, the work the tick
finds. -/
def ENTER_MAX_L (N TS : Nat) : Nat := SCHED_MAX_L N + TS + WORK_L N + 1

/-! ## The statements -/

/-- T1. A CPU IS BROUGHT TO ITS DRAIN, WITH LENDERS: on every
schedule of the joined system the tick's discipline allows, from
any state it reaches, CPU `d` is at the exchange that begins its
drain before those it waits on, CPUs and lenders, have taken
`ENTER_MAX_L (n + m) TS` steps between them. -/
def JointEnterBounded (n m : Nat) : Prop :=
  n ≤ Scheduler.Loop.NCPU → ∀ (d : Fin n) (TS : Nat) (c0 c : Clock n) (x : Joint n m),
    Actors.PReach jact (jtick TS) c0 (jinit n m) c x →
    ∀ (σ : Actors.Trace (Fin n ⊕ Fin m)) (k : Nat), Actors.Paced jact (jtick TS) c x σ →
      Actors.Awaited jact (OutJ d) (JAw d) x σ k → k ≤ ENTER_MAX_L (n + m) TS

/-- T2. FROM A THREAD'S OWN WORK, outside `schedule`: within the
slice and one arrival. -/
def JointArrivalBounded (n m : Nat) : Prop :=
  n ≤ Scheduler.Loop.NCPU → ∀ (d : Fin n) (TS : Nat) (c0 c : Clock n) (x : Joint n m),
    Actors.PReach jact (jtick TS) c0 (jinit n m) c x → ¬ inSched (x.p.cpu d).pc →
    ∀ (σ : Actors.Trace (Fin n ⊕ Fin m)) (k : Nat), Actors.Paced jact (jtick TS) c x σ →
      Actors.Awaited jact (OutJ d) (JAw d) x σ k → k ≤ TS + WORK_L (n + m) + 1

/-- T3. UNDER A SCHEDULER: if every CPU and every lender moves in
every `F` consecutive steps of a schedule the tick allows, `d` is
at its drain within `F * ENTER_MAX_L (n + m) TS` steps. -/
def JointEnterFair (n m : Nat) : Prop :=
  n ≤ Scheduler.Loop.NCPU → ∀ (d : Fin n) (TS F : Nat) (c0 c : Clock n) (x : Joint n m),
    Actors.PReach jact (jtick TS) c0 (jinit n m) c x → OutJ d x →
    ∀ σ : Actors.Trace (Fin n ⊕ Fin m), Actors.Paced jact (jtick TS) c x σ → Actors.Fair F σ →
      F * ENTER_MAX_L (n + m) TS ≤ σ.length →
      ∃ τ r, σ = τ ++ r ∧ ¬ OutJ d (Actors.runTrace jact x τ)

end Scheduler.Whole4
