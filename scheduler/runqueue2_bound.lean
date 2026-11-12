-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.runqueue2_thm

/-!
# scheduler/runqueue2_bound.lean

The section bound of scheduler/runqueue2.lean's program, as
the first runqueue.lean's: a ranking function over the pcs of a lock
section that every step inside the section decreases, so a CPU takes
at most `SECTION_MAX` of its own steps between its ticket being
served and its release (`section_bounded`). The scan is the only
loop; its rank counts the levels not yet visited. The removal and the
insert go forward only, so the requeue's section, a removal and an
insert in one tenure, is ranked by its pc.

`SECTION_MAX` is `30 + 10 * NPRIO`: the pick's section, four steps
longer than runqueue.lean's (the new head's `qprev` and the thread's
`qof` are cleared). The requeue's section is at most 41 steps and
the enqueue's 15, whatever `NPRIO` is.
-/

set_option warningAsError true

namespace Scheduler.RunQueue2
open Model

variable {n : Nat}

/-- Steps remaining, at most, in the lock section. -/
def rank (c : Cpu) : Nat :=
  if 19 ≤ c.pc ∧ c.pc ≤ 59 then 60 - c.pc
  else if c.pc = 81 then 30 + 10 * NPRIO
  else if c.pc = 82 then 29 + 10 * NPRIO
  else if 83 ≤ c.pc ∧ c.pc ≤ 91 then
    (if c.l "t" ≠ 0 then
       (if c.pc = 86 then 18 else if c.pc = 87 then 17 else if c.pc = 88 then 16
        else if c.pc = 89 then 15 else if c.pc = 91 then 14 else 13)
     else 18 + (NPRIO - c.l "p") * 10 +
       (if c.pc = 83 then 9 else if c.pc = 84 then 8 else if c.pc = 85 then 7
        else if c.pc = 86 then 6 else if c.pc = 90 then 2 else if c.pc = 91 then 10 else 0))
  else if 92 ≤ c.pc ∧ c.pc ≤ 103 then 104 - c.pc
  else if 125 ≤ c.pc ∧ c.pc ≤ 139 then 140 - c.pc
  else 0

/-- The bound, in model steps: the run-queue lock class is held for
at most this many. -/
def SECTION_MAX : Nat := 30 + 10 * NPRIO

theorem rank_le (c : Cpu) : rank c ≤ SECTION_MAX := by
  unfold rank SECTION_MAX
  (split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;>
   (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;>
   (try split) <;> (try split)) <;> (unfold NPRIO; omega)

/-- Every step inside a lock section decreases the rank. -/
theorem rank_dec {s : Sys n} (h : Inv s) (k : Fin n) (v : Nat)
    (hin : inCrit (s.cpu k)) (hin' : inCrit ((step prog s k v).cpu k)) :
    rank ((step prog s k v).cpu k) < rank (s.cpu k) := by
  obtain ⟨Q, hQ⟩ := h.q
  have hk := hQ.cpus k
  have hN := NPRIO_pos
  rcases (by unfold inCrit at hin; omega :
      (s.cpu k).pc = 19 ∨ (s.cpu k).pc = 20 ∨ (s.cpu k).pc = 21 ∨ (s.cpu k).pc = 26 ∨
      (s.cpu k).pc = 27 ∨ (s.cpu k).pc = 28 ∨ (s.cpu k).pc = 33 ∨ (s.cpu k).pc = 34 ∨
      (s.cpu k).pc = 35 ∨ (s.cpu k).pc = 36 ∨ (s.cpu k).pc = 37 ∨ (s.cpu k).pc = 38 ∨
      (s.cpu k).pc = 39 ∨ (s.cpu k).pc = 40 ∨ (s.cpu k).pc = 41 ∨ (s.cpu k).pc = 42 ∨
      (s.cpu k).pc = 43 ∨ (s.cpu k).pc = 44 ∨ (s.cpu k).pc = 45 ∨ (s.cpu k).pc = 46 ∨
      (s.cpu k).pc = 47 ∨ (s.cpu k).pc = 48 ∨ (s.cpu k).pc = 49 ∨ (s.cpu k).pc = 50 ∨
      (s.cpu k).pc = 51 ∨ (s.cpu k).pc = 52 ∨ (s.cpu k).pc = 53 ∨ (s.cpu k).pc = 54 ∨
      (s.cpu k).pc = 55 ∨ (s.cpu k).pc = 56 ∨ (s.cpu k).pc = 57 ∨ (s.cpu k).pc = 58 ∨
      (s.cpu k).pc = 59 ∨ (s.cpu k).pc = 81 ∨ (s.cpu k).pc = 82 ∨ (s.cpu k).pc = 83 ∨
      (s.cpu k).pc = 84 ∨ (s.cpu k).pc = 85 ∨ (s.cpu k).pc = 86 ∨ (s.cpu k).pc = 87 ∨
      (s.cpu k).pc = 88 ∨ (s.cpu k).pc = 89 ∨ (s.cpu k).pc = 90 ∨ (s.cpu k).pc = 91 ∨
      (s.cpu k).pc = 92 ∨ (s.cpu k).pc = 93 ∨ (s.cpu k).pc = 94 ∨ (s.cpu k).pc = 95 ∨
      (s.cpu k).pc = 96 ∨ (s.cpu k).pc = 97 ∨ (s.cpu k).pc = 98 ∨ (s.cpu k).pc = 99 ∨
      (s.cpu k).pc = 100 ∨ (s.cpu k).pc = 101 ∨ (s.cpu k).pc = 102 ∨ (s.cpu k).pc = 103 ∨
      (s.cpu k).pc = 125 ∨ (s.cpu k).pc = 126 ∨ (s.cpu k).pc = 127 ∨ (s.cpu k).pc = 128 ∨
      (s.cpu k).pc = 129 ∨ (s.cpu k).pc = 130 ∨ (s.cpu k).pc = 131 ∨ (s.cpu k).pc = 132 ∨
      (s.cpu k).pc = 133 ∨ (s.cpu k).pc = 134 ∨ (s.cpu k).pc = 135 ∨ (s.cpu k).pc = 136 ∨
      (s.cpu k).pc = 137 ∨ (s.cpu k).pc = 138 ∨ (s.cpu k).pc = 139) with
    hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp
  · step_simp hp; simp [rank, hp]
  · by_cases hc : (s.cpu k).l "on" = (s.cpu k).l "q" + 1
    · step_simp hp; simp [hc, rank, hp]
    · step_simp hp; simp [hc, rank, hp]
  · exfalso
    simp [step, prog_eq, hp, execInstr, Expr.eval, Ref.eval, Ref.at, inCrit] at hin'
  · step_simp hp; simp [rank, hp]
  · by_cases hc : (s.cpu k).l "lv" = (s.cpu k).l "p"
    · step_simp hp; simp [hc, rank, hp]
    · step_simp hp; simp [hc, rank, hp]
  · exfalso
    simp [step, prog_eq, hp, execInstr, Expr.eval, Ref.eval, Ref.at, inCrit] at hin'
  · step_simp hp; simp [rank, hp]
  · step_simp hp; simp [rank, hp]
  · step_simp hp; simp [rank, hp]
  · step_simp hp; simp [rank, hp]
  · by_cases hc : (s.cpu k).l "pv" = 0
    · step_simp hp; simp [hc, rank, hp]
    · step_simp hp; simp [hc, rank, hp]
  · step_simp hp; simp [rank, hp]
  · step_simp hp; simp [rank, hp]
  · step_simp hp; simp [rank, hp]
  · by_cases hc : (s.cpu k).l "nx" = 0
    · step_simp hp; simp [hc, rank, hp]
    · step_simp hp; simp [hc, rank, hp]
  · step_simp hp; simp [rank, hp]
  · step_simp hp; simp [rank, hp]
  · step_simp hp; simp [rank, hp]
  · step_simp hp; simp [rank, hp]
  · step_simp hp; simp [rank, hp]
  · step_simp hp; simp [rank, hp]
  · step_simp hp; simp [rank, hp]
  · by_cases hc : (s.cpu k).l "hh" = 0
    · step_simp hp; simp [hc, rank, hp]
    · step_simp hp; simp [hc, rank, hp]
  · step_simp hp; simp [rank, hp]
  · step_simp hp; simp [rank, hp]
  · step_simp hp; simp [rank, hp]
  · step_simp hp; simp [rank, hp]
  · step_simp hp; simp [rank, hp]
  · step_simp hp; simp [rank, hp]
  · step_simp hp; simp [rank, hp]
  · step_simp hp; simp [rank, hp]
  · step_simp hp; simp [rank, hp]
  · exfalso
    simp [step, prog_eq, hp, execInstr, Expr.eval, Ref.eval, Ref.at, inCrit] at hin'
  · step_simp hp; simp [rank, hp]
  · have h0 := hk.p82 hp
    step_simp hp; simp [rank, hp, h0, NPRIO]
  · have hs := hk.s21 (Or.inl hp)
    by_cases hlt : (s.cpu k).l "p" < 4
    · step_simp hp; simp [hlt, rank, hp]
      rcases hs with ⟨ht, _, _⟩ | ⟨ht, hpN, _⟩
      · simp [ht]
      · exact absurd hpN (by unfold NPRIO; omega)
    · step_simp hp; simp [hlt, rank, hp]
      rcases hs with ⟨ht, hpN, _⟩ | ⟨ht, hpN, _⟩
      · (simp [ht]) <;> omega
      · (simp [ht]) <;> omega
  · have hs := hk.s22 hp
    step_simp hp; simp [rank, hp, hs.1.1]
  · have hs := hk.s23 hp
    step_simp hp; simp [rank, hp, hs.1.1]
    by_cases ht : s.g "qhead" ((s.cpu k).l "i") = 0 <;> simp [ht] <;> omega
  · have hs := hk.s24 (Or.inl hp)
    by_cases ht : (s.cpu k).l "t" = 0
    · step_simp hp; simp [ht, rank, hp]
    · step_simp hp; simp [ht, rank, hp]
  · have ht := hk.s25 hp
    step_simp hp; simp [rank, hp, ht]
  · have hs := hk.s26 hp
    step_simp hp; simp [rank, hp, hs.1]
  · have hs := hk.s27 hp
    step_simp hp; simp [rank, hp, hs.1]
  · have hs := hk.s28 hp
    step_simp hp; simp [rank, hp, hs.1]; omega
  · have hs := hk.s21 (Or.inr hp)
    step_simp hp; simp [rank, hp]
    rcases hs with ⟨ht, _, _⟩ | ⟨ht, _, _⟩ <;> simp [ht]
  · by_cases hc : (s.cpu k).l "t" = 0
    · step_simp hp; simp [hc, rank, hp]
    · step_simp hp; simp [hc, rank, hp]
  · step_simp hp; simp [rank, hp]
  · step_simp hp; simp [rank, hp]
  · by_cases hc : (s.cpu k).l "nx" = 0
    · step_simp hp; simp [hc, rank, hp]
    · step_simp hp; simp [hc, rank, hp]
  · step_simp hp; simp [rank, hp]
  · step_simp hp; simp [rank, hp]
  · step_simp hp; simp [rank, hp]
  · step_simp hp; simp [rank, hp]
  · by_cases hc : (s.cpu k).l "t" = 0
    · step_simp hp; simp [hc, rank, hp]
    · step_simp hp; simp [hc, rank, hp]
  · step_simp hp; simp [rank, hp]
  · step_simp hp; simp [rank, hp]
  · exfalso
    simp [step, prog_eq, hp, execInstr, Expr.eval, Ref.eval, Ref.at, inCrit] at hin'
  · step_simp hp; simp [rank, hp]
  · step_simp hp; simp [rank, hp]
  · step_simp hp; simp [rank, hp]
  · by_cases hc : (s.cpu k).l "hh" = 0
    · step_simp hp; simp [hc, rank, hp]
    · step_simp hp; simp [hc, rank, hp]
  · step_simp hp; simp [rank, hp]
  · step_simp hp; simp [rank, hp]
  · step_simp hp; simp [rank, hp]
  · step_simp hp; simp [rank, hp]
  · step_simp hp; simp [rank, hp]
  · step_simp hp; simp [rank, hp]
  · step_simp hp; simp [rank, hp]
  · step_simp hp; simp [rank, hp]
  · step_simp hp; simp [rank, hp]
  · step_simp hp; simp [rank, hp]
  · exfalso
    simp [step, prog_eq, hp, execInstr, Expr.eval, Ref.eval, Ref.at, inCrit] at hin'

/-- Running CPU `k` alone for the choices `vs`. -/
def runK (k : Fin n) : Sys n → List Nat → Sys n
  | s, [] => s
  | s, v :: vs => runK k (step prog s k v) vs

/-- `k` is inside a lock section at every state the run passes
through, the start included and the end excluded. -/
def allIn (k : Fin n) : Sys n → List Nat → Prop
  | _, [] => True
  | s, v :: vs => inCrit (s.cpu k) ∧ allIn k (step prog s k v) vs

theorem Inv.runK {s : Sys n} (h : Inv s) (k : Fin n) (vs : List Nat) : Inv (runK k s vs) := by
  induction vs generalizing s with
  | nil => exact h
  | cons v vs ih => exact ih (inv_step s k v h)

theorem rank_trace {s : Sys n} (h : Inv s) (k : Fin n) (vs : List Nat)
    (hin : allIn k s vs) (hend : inCrit ((runK k s vs).cpu k)) :
    vs.length + rank ((runK k s vs).cpu k) ≤ rank (s.cpu k) := by
  induction vs generalizing s with
  | nil => simp [runK]
  | cons v vs ih =>
    obtain ⟨hc, hin'⟩ := hin
    have hmid : inCrit ((step prog s k v).cpu k) := by
      cases vs with
      | nil => simpa [runK] using hend
      | cons v' vs' => exact hin'.1
    have hd := rank_dec h k v hc hmid
    have := ih (inv_step s k v h) hin' (by simpa [runK] using hend)
    simp only [runK, List.length_cons]
    omega

/-- A CPU inside a lock section leaves it within `SECTION_MAX` of its
own steps: a run of `k` alone that stays in the section is that
short. This is the run-queue lock class's CORE_MAX, in model steps,
with the requeue's section among those bounded. -/
theorem section_bounded {s : Sys n} (h : Reach prog (init n) s) (k : Fin n) (vs : List Nat)
    (hin : allIn k s vs) (hend : inCrit ((runK k s vs).cpu k)) : vs.length ≤ SECTION_MAX := by
  have := rank_trace (inv_reach h) k vs hin hend
  have := rank_le (s.cpu k)
  omega

/-- info: 'Scheduler.RunQueue2.section_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms section_bounded

end Scheduler.RunQueue2
