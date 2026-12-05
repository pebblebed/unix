-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole4_jr
import scheduler.root_live4

/-!
# scheduler/whole4_jt.lean

ROOT LIVENESS WITH LENDERS BESIDE THE LOOP: WHAT IS TO BE PROVED
(Linear PEB-1179). STATEMENTS ONLY, as scheduler/whole4_jq.lean's
and whole4_jr.lean's are: the discipline, the goal, the bound's
constant and six statements. NOTHING IN THIS FILE IS A THEOREM but
that the discipline stops nobody (`jsched_total`); the six are
proved in scheduler/whole4_ju.lean (L5, L6) and whole4_jv.lean (L1
to L4). The system is
scheduler/whole4_la.lean's (`Joint n m`); the count is
whole4_jq.lean's (`jact`).

scheduler/root_live4.lean has these six of the loop ALONE; the
precedent with a requeue beside the loop is scheduler/whole3_qv.lean,
of the loop before this one.

## The discipline and the goal

`jsched TS` is whole4_jr.lean's `jtick TS` with root_live4's one
clause more: a CPU's choice of the online count at pc 142 is at
least 1 and below 5.

The goal pending is root_live4's `Starved d q`, of the loop's half
of the state (`JStarved`): queue `q` has a head that is not 0 and
CPU `d` is not just past its claim. A lender moves a thread from one
level of its queue to another, and between its unlink and its link
the thread is on neither list; so a queue's only thread in
mid-move leaves all four heads 0 for those steps and the goal is
then not pending, as it is not when another CPU's pick has emptied
the queue.

## The statements

* `JointClaimBounded`: while the goal is pending, those `d` waits
  on, CPUs and lenders, take at most `LIVE_MAX_L (n + m) TS` steps
  between them.
* `JointClaimFromWork`, `JointClaimInPass`: from outside `schedule`,
  `TS + WORK_L (n + m) + 1 + SCHED_MAX_L (n + m)`; from a pass that
  has the queue's round ahead, `SCHED_MAX_L (n + m)`.
* `JointClaimFair`: `F` times `LIVE_MAX_L` steps of all, where every
  CPU and every lender moves in every `F`.
* `JointClaimedRunning`: a thread just claimed is RUNNING.
* `JointPickBest`: at its pop the pick holds the head of the best
  level's list that is not empty, the lists read under the queue's
  lock. root_live4's `pick_best`, its conclusion word for word.

`JointPickBest` does NOT say the thread is the oldest in its queue,
nor that it is the best by lent level: a lender moves a queued
thread to another level's tail, and between a lender's add to a
thread's lending count and its relink the thread stands on a worse
level's list than its lent level (Linear PEB-1176). What it says is
of the four lists as they stand under the queue's lock at the pop.

## The constant

`LIVE_MAX_L N TS = 2 * SCHED_MAX_L N + TS + WORK_L N + 1`:
root_live4's `LIVE_MAX` with whole4_jr.lean's constants, the plain
lock with a lender's tenure for a ticket's, at `N = n + m` parties.

## What is read of the kernel, not proved

What whole4_jr.lean's header lists (the tick; a clock counting a
lender's steps, the `m = n` reading; the count of `n + m` parties)
and that `smp_online()` is at least 1.

## What these do not say

Nothing of more than NCPU = 4 CPUs (Linear PEB-1177) or of x86-TSO
(PEB-1182). Not the bound by level nor fairness among peers:
those are scheduler/whole4_jp.lean's, of one stay of a thread on
one list (PEB-1181). Not which CPU, which thread, or the switch
itself.
-/

set_option warningAsError true
set_option autoImplicit false

namespace Scheduler.Whole4
open Model

variable {n m : Nat}

/-! ## The discipline -/

/-- The tick, and an online count of at least 1, of the joined
system. -/
def jsched (TS : Nat) : Actors.Pace (Joint n m) (Fin n ⊕ Fin m) (Clock n) where
  ok c x b v := (jtick TS : Actors.Pace (Joint n m) (Fin n ⊕ Fin m) (Clock n)).ok c x b v ∧
    (∀ k, b = .inl k → (x.p.cpu k).pc = 142 → 1 ≤ v ∧ v < 5)
  next := (jtick TS : Actors.Pace (Joint n m) (Fin n ⊕ Fin m) (Clock n)).next

/-- The discipline stops no CPU and no lender. -/
theorem jsched_total (TS : Nat) (c : Clock n) (x : Joint n m) (b : Fin n ⊕ Fin m) :
    ∃ v c', (jsched TS : Actors.Pace (Joint n m) (Fin n ⊕ Fin m) (Clock n)).ok c x b v ∧
      (jsched TS : Actors.Pace (Joint n m) (Fin n ⊕ Fin m) (Clock n)).next c x b v c' := by
  by_cases hp : ∃ k, b = .inl k ∧ (x.p.cpu k).pc = 142
  · obtain ⟨k, rfl, hk⟩ := hp
    refine ⟨2, fun d => c d + 1, ⟨fun k' e ha _ => ?_, fun _ _ _ => by decide⟩,
      fun d => Or.inr ⟨Nat.le_succ _, fun _ => Nat.lt_succ_self _⟩⟩
    cases e
    unfold atMore at ha; omega
  · exact ⟨0, fun d => c d + 1, ⟨fun _ _ _ _ => by decide, fun k e h => absurd ⟨k, e, h⟩ hp⟩,
      fun d => Or.inr ⟨Nat.le_succ _, fun _ => Nat.lt_succ_self _⟩⟩

/-! ## The goal and the constant -/

/-- The goal pending, of the loop's half of the state. -/
def JStarved (d : Fin n) (q : Nat) (x : Joint n m) : Prop := Starved d q x.p

/-- The bound: a pass that came too soon, the slice and the work the
tick finds, and the pass that claims; with lenders. -/
def LIVE_MAX_L (N TS : Nat) : Nat := 2 * SCHED_MAX_L N + TS + WORK_L N + 1

/-! ## The statements -/

/-- L1. THE ROOT GUARANTEE, WITH LENDERS: on every schedule `jsched
TS` allows, while one of CPU `d`'s run queues has a head that is not
0 and `d` has claimed none, those `d` waits on, CPUs and lenders,
take at most `LIVE_MAX_L (n + m) TS` steps between them. -/
def JointClaimBounded (n m : Nat) : Prop :=
  n ≤ Scheduler.Loop.NCPU → ∀ (d : Fin n) (pin : Bool) (TS : Nat) (c0 c : Clock n) (x : Joint n m),
    Actors.PReach jact (jsched TS) c0 (jinit n m) c x →
    ∀ (σ : Actors.Trace (Fin n ⊕ Fin m)) (k : Nat), Actors.Paced jact (jsched TS) c x σ →
      Actors.Awaited jact (JStarved d (qOf d pin)) (JAw d) x σ k → k ≤ LIVE_MAX_L (n + m) TS

/-- L2. FROM A THREAD'S OWN WORK: the slice, the work the tick
finds, and one pass. -/
def JointClaimFromWork (n m : Nat) : Prop :=
  n ≤ Scheduler.Loop.NCPU → ∀ (d : Fin n) (pin : Bool) (TS : Nat) (c0 c : Clock n) (x : Joint n m),
    Actors.PReach jact (jsched TS) c0 (jinit n m) c x → ¬ inSched (x.p.cpu d).pc →
    ∀ (σ : Actors.Trace (Fin n ⊕ Fin m)) (k : Nat), Actors.Paced jact (jsched TS) c x σ →
      Actors.Awaited jact (JStarved d (qOf d pin)) (JAw d) x σ k →
      k ≤ TS + WORK_L (n + m) + 1 + SCHED_MAX_L (n + m)

/-- L3. FROM A PASS WITH THE QUEUE'S ROUND AHEAD: the pass. -/
def JointClaimInPass (n m : Nat) : Prop :=
  n ≤ Scheduler.Loop.NCPU → ∀ (d : Fin n) (pin : Bool) (TS : Nat) (c0 c : Clock n) (x : Joint n m),
    Actors.PReach jact (jsched TS) c0 (jinit n m) c x → willClaim pin (x.p.cpu d) →
    ∀ (σ : Actors.Trace (Fin n ⊕ Fin m)) (k : Nat), Actors.Paced jact (jsched TS) c x σ →
      Actors.Awaited jact (JStarved d (qOf d pin)) (JAw d) x σ k → k ≤ SCHED_MAX_L (n + m)

/-- L4. UNDER A SCHEDULER: if every CPU and every lender moves in
every `F` consecutive steps of such a schedule, then within
`F * LIVE_MAX_L (n + m) TS` steps `d` has claimed a thread or its
queue has no head. -/
def JointClaimFair (n m : Nat) : Prop :=
  n ≤ Scheduler.Loop.NCPU → ∀ (d : Fin n) (pin : Bool) (TS F : Nat) (c0 c : Clock n)
    (x : Joint n m),
    Actors.PReach jact (jsched TS) c0 (jinit n m) c x → JStarved d (qOf d pin) x →
    ∀ σ : Actors.Trace (Fin n ⊕ Fin m), Actors.Paced jact (jsched TS) c x σ → Actors.Fair F σ →
      F * LIVE_MAX_L (n + m) TS ≤ σ.length →
      ∃ τ r, σ = τ ++ r ∧ ¬ JStarved d (qOf d pin) (Actors.runTrace jact x τ)

/-- L5. A THREAD JUST CLAIMED IS RUNNING: past the pick's
compare-and-swap with a thread in hand, that thread's state is
RUNNING. -/
def JointClaimedRunning (n m : Nat) : Prop :=
  n ≤ Scheduler.Loop.NCPU → ∀ (d : Fin n) (x : Joint n m), JReach x → Claimed d x.p →
    x.p.g "state" ((x.p.cpu d).l "next") = Threads.RUNNING

/-- L6. THE PICK TAKES THE BEST LIST'S HEAD: at its pop (pc 173) the
pick holds the head of a list of its queue, every better level's
list being empty. -/
def JointPickBest (n m : Nat) : Prop :=
  n ≤ Scheduler.Loop.NCPU → ∀ (d : Fin n) (x : Joint n m), JReach x → (x.p.cpu d).pc = 173 →
    (x.p.cpu d).l "next" ≠ 0 ∧ (x.p.cpu d).l "lvl" < 4 ∧
    x.p.g "qhead" ((x.p.cpu d).l "q" * 4 + (x.p.cpu d).l "lvl") = (x.p.cpu d).l "next" ∧
    ∀ j, j < (x.p.cpu d).l "lvl" → x.p.g "qhead" ((x.p.cpu d).l "q" * 4 + j) = 0

end Scheduler.Whole4
