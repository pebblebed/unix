-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole4_prio

/-!
# scheduler/whole4_prio_from.lean

The scheduler's side of a join of a lock's bound to the pop of a
queued thread: `prio_bounded` (scheduler/whole4_prio.lean) from ANY
state the loop reaches under the tick's discipline, with the budget
remaining at that state (`prio_bounded_from`), and a reached state
with a thread queued (`queued_reached`, its non-vacuity).

Moved here unchanged from concurrency/adaptive_lending_join.lean
(Linear PEB-1138), whose join of the lending lock's `lent` to this
bound was deleted with that lock at the hand-off switch (PEB-1144,
2026-12-09). Nothing here is of a lock: it is what a join of the
hand-off lock's own `lent`, owed (PEB-1192, PEB-1142), will take
from the scheduler.
-/

set_option warningAsError true

/-! ## The scheduler's side: the bound from any paced state -/

namespace Scheduler.Whole4
open Model Scheduler.Fifo

variable {p : Nat}

/-- What is known of the scheduler when thread `τ` is found on the
FIFO `(qOf d pin, lvl)`: at most `R` threads are ahead of it at that
level or better (`ahead`). -/
def Entered (R : Nat) (d : Fin p) (pin : Bool) (lvl τ : Nat) (s : Sys p) : Prop :=
  ∃ Q : Nat → List Nat, (∀ i, QAt s i (Q i)) ∧ ahead Q d pin lvl τ ≤ R

theorem PRIO_MAX_mono {T R R' A A' : Nat} (hR : R ≤ R') (hA : A ≤ A') :
    PRIO_MAX p T R A ≤ PRIO_MAX p T R' A' := by
  unfold PRIO_MAX
  exact Nat.mul_le_mul_right _ (by omega)

/-- `prio_bounded` from ANY state the model reaches from boot under
the discipline, with the budget REMAINING at that state (`m.2`): the
boot budget `A0` is arbitrary and nothing else is asked of what
arrived before. (`prio_bounded` itself asks that the budget at the
state be the boot budget, so that no better arrival came before.) -/
theorem prio_bounded_from (hp : p ≤ Scheduler.Loop.NCPU) (d : Fin p) (pin : Bool) (lvl τ : Nat)
    (hlvl : lvl < 4) {T : Nat} {m0 m : Clock p × Nat} {s : Sys p}
    (hr : PReach prog (schedPrio T d pin lvl) m0 (init p) m s)
    {Q : Nat → List Nat} (hQ : ∀ i, QAt s i (Q i))
    {σ : Trace p} {c : Nat} (hd : Paced prog (schedPrio T d pin lvl) m s σ)
    (ha : Awaited prog (PrioQueued d pin lvl τ) (Aw d) s σ c) :
    c ≤ PRIO_MAX p T (ahead Q d pin lvl τ) m.2 := by
  obtain ⟨r0, hlm, hle, -⟩ := lmeas_reach hp d pin (schedPrio_preach hr)
  have hpm : PMeas T d pin lvl τ m s
      ((ahead Q d pin lvl τ + m.2 + popFlag pin (s.cpu d)) * (LIVE_MAX p T + 1) + r0) :=
    ⟨Q, r0, hQ, hlm, hle, rfl⟩
  have hb := (prio_ranked hp T m0 d pin lvl τ hlvl).bound hr hpm hd ha
  have hfl := flag_le pin (s.cpu d)
  have hmul : (ahead Q d pin lvl τ + m.2 + popFlag pin (s.cpu d)) * (LIVE_MAX p T + 1) +
      (LIVE_MAX p T + 1) ≤ (ahead Q d pin lvl τ + m.2 + 2) * (LIVE_MAX p T + 1) := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  unfold PRIO_MAX; omega

/-! ### A reached state with a thread queued -/

/-- A schedule's steps are none the tick's discipline names a choice
at (the creation's choice, pc 142) and none an arrival at a level
better than `(qOf d pin, lvl)`. -/
def quietTr (d : Fin p) (pin : Bool) (lvl : Nat) : Sys p → Trace p → Bool
  | _, [] => true
  | s, (k, v) :: σ =>
    decide ((s.cpu k).pc ≠ 142) && !decide (isHigherEnq d pin lvl s k) &&
      quietTr d pin lvl (step prog s k v) σ

theorem quietTr_cons {d : Fin p} {pin : Bool} {lvl : Nat} {s : Sys p} {k : Fin p} {v : Nat}
    {σ : Trace p} : quietTr d pin lvl s ((k, v) :: σ) = true ↔
      (s.cpu k).pc ≠ 142 ∧ ¬ isHigherEnq d pin lvl s k ∧
        quietTr d pin lvl (step prog s k v) σ = true := by
  simp [quietTr, and_assoc]

/-- A quiet schedule shorter than the slice is one the discipline
allows, with every clock run at one a step and no budget spent. -/
theorem preach_quiet {T : Nat} {d : Fin p} {pin : Bool} {lvl : Nat} {m0 : Clock p × Nat}
    {A : Nat} :
    ∀ (σ : Trace p) (s : Sys p) (c : Nat),
      PReach prog (schedPrio T d pin lvl) m0 (init p) (fun _ => c, A) s →
      c + σ.length ≤ T → quietTr d pin lvl s σ = true →
      PReach prog (schedPrio T d pin lvl) m0 (init p) (fun _ => c + σ.length, A)
        (runTrace prog s σ)
  | [], _, _, hr, _, _ => hr
  | (k, v) :: σ, s, c, hr, hT, hq => by
    obtain ⟨h142, hne, hrest⟩ := quietTr_cons.1 hq
    rw [List.length_cons] at hT
    have hok : (schedPrio T d pin lvl).ok (fun _ => c, A) s k v :=
      ⟨⟨fun _ hle => absurd (show T ≤ c from hle) (by omega), fun h => absurd h h142⟩,
        fun h => absurd h hne⟩
    have hnx : (schedPrio T d pin lvl).next (fun _ => c, A) s k v (fun _ => c + 1, A) :=
      ⟨fun _ => Or.inr ⟨Nat.le_succ c, fun _ => Nat.lt_succ_self c⟩, by simp [hne]⟩
    have ih := preach_quiet σ (step prog s k v) (c + 1) (hr.next k v hok hnx) (by omega) hrest
    have e : c + 1 + σ.length = c + (σ.length + 1) := by omega
    rw [runTrace_cons, List.length_cons, ← e]
    exact ih

/-- One CPU from boot through an enqueue's link (pc 65): 46 steps. -/
def qTrace : Trace 1 := List.replicate 14 (0, 0) ++ (0, 1) :: List.replicate 31 (0, 0)

/-- The state it reaches: thread 5 is on CPU 0's stealable queue at
level 0. -/
def sQueued : Sys 1 := runTrace prog (init 1) qTrace

theorem qTrace_quiet : quietTr (0 : Fin 1) false 0 (init 1) qTrace = true := by decide +kernel

theorem sQueued_heads : sQueued.g "qhead" 0 = 5 ∧
    ∀ j, j < 4 → sQueued.g "qhead" (((0 : Fin 1).val + 8) * 4 + j) = 0 := by decide +kernel

/-- **A thread queued, reached under the discipline** (non-vacuity of
the scheduler's side): on one CPU, for every slice `T` of at least
the 46 steps taken and every budget `A`, the scheduler reaches a
state in which thread 5 stands on the FIFO `(qOf 0 false, 0)` with
no thread ahead of it. -/
theorem queued_reached {T : Nat} (hT : 46 ≤ T) (A : Nat) :
    PReach prog (schedPrio T (0 : Fin 1) false 0) (fun _ => 0, A) (init 1)
        (fun _ => 0 + qTrace.length, A) sQueued ∧
      PrioQueued (0 : Fin 1) false 0 5 sQueued ∧
      ∀ R, Entered R (0 : Fin 1) false 0 5 sQueued := by
  have hlen : qTrace.length = 46 := by decide
  have hr := preach_quiet (T := T) (d := (0 : Fin 1)) (pin := false) (lvl := 0)
    (m0 := (fun _ => 0, A)) qTrace (init 1) 0 .refl (by rw [hlen]; omega) qTrace_quiet
  obtain ⟨Q, hQ⟩ := fifo_exists (s := sQueued) (by decide) (schedPrio_preach hr).reach
  obtain ⟨hh, hz⟩ := sQueued_heads
  have e : qOf (0 : Fin 1) false * 4 + 0 = 0 := by decide
  have hc : Chain (Nx sQueued.g) 5 (Q 0) := by
    have h0 : Chain (Nx sQueued.g) (sQueued.g "qhead" 0) (Q 0) := hQ 0
    rw [hh] at h0
    exact h0
  have hmem : 5 ∈ Q (qOf (0 : Fin 1) false * 4 + 0) := by
    rw [e]
    exact hc.head_mem (by decide)
  have hpos : pos 5 (Q (qOf (0 : Fin 1) false * 4 + 0)) = 0 := by
    rw [e]
    generalize Q 0 = L at hc ⊢
    cases hc with
    | cons _ _ _ => simp [pos]
  have hpeers : Peers (0 : Fin 1) false 0 sQueued :=
    ⟨fun j hj => absurd hj (Nat.not_lt_zero j), fun _ j hj => hz j hj⟩
  refine ⟨hr, ⟨Q, hQ, hmem⟩, fun R => ⟨Q, hQ, ?_⟩⟩
  rw [ahead_of_peers hQ hpeers, hpos]
  exact Nat.zero_le R

end Scheduler.Whole4
