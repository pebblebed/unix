-- Copyright 2026 Pebblebed Management Company, LLC.
import time.callout_thm
import model.Progress

/-!
# time/callout_bound.lean

The callout's masked sections bounded, with no term in the number of
callouts (PLAN.md, X12c; the first family's bound, X9d and X12a, is
time/callout_bound.lean): of time/callout.lean's program, for any
number of CPUs, a CPU whose ticket for a callout lock has been served
leaves the section and unmasks within a constant of its own steps, on
every schedule, whatever the other CPUs do between them:

* `set_bounded`: `callout_set`, from its first instruction under the
  lock (pc 100) to past its `intr_restore`, at most
  `CALLOUT_SET_MAX = 25` own steps. It was `22 + 6 * CALLOUTS_MAX`:
  the walk to the callout's place is gone, the callout is linked at
  the head;
* `cancel_bounded`: a round of `callout_cancel`, from pc 143, at most
  `CALLOUT_CANCEL_MAX = 25`. It was `21 + 5 * CALLOUTS_MAX`: the walk
  to the callout is gone, it is unlinked through its back link;
* `run_bounded`: one section of `callout_run_due`, from pc 27, at
  most `CALLOUT_RUN_MAX = 39 + 13 * CALLOUT_BATCH`, to past its
  `intr_restore` (pc 77). It was 22, of a section that looked at the
  head only; a section now examines up to `CALLOUT_BATCH` callouts,
  thirteen steps each at most, and then ends whether or not the pass
  is whole. The callout's function is not in it: it is called after
  the unmask.

`CALLOUT_SECTION_MAX` is the largest, the pass's. `CALLOUT_BATCH` is
the number the program's text has (`batch_is`), 16: proposed, and the
owner's to change.

The ranking (model/Progress.lean, recipe 9; `seg_ranked`) is a
function of the section's own CPU alone, its pc and, in the pass's
loop, the count `n` of callouts examined in this section: the
distance to the unmask with thirteen steps budgeted for each callout
the batch has left. No list is read, so a step of another CPU leaves
it as it was (`step_other`), where the first family's needed that the
list walked does not change under its walk. A step of the CPU itself
is checked instruction by instruction (`own_run`, `own_set`,
`own_can`).

What is not here. The wait for the lock, which is
time/callout_wait.lean's. That a pass, which is as many sections as
the list needs, ends: its sections are unmasked between and each is
bounded here; time/callout_sim.py counts them on executions.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Time.Callout
open Model

variable {n : Nat} {s : Sys n}

/-- The links a pass examines in one masked section, at most. -/
def CALLOUT_BATCH : Nat := 16

/-- It is the program's. -/
theorem batch_is : cBATCH = .sym "CALLOUT_BATCH" CALLOUT_BATCH := rfl

/-! ## The ranking -/

/-- A masked section with the ticket served: the pass's from its
first instruction under the lock to its `intr_restore`,
`callout_set`'s, the cancel's. -/
def inSeg (p : Nat) : Prop := (27 ≤ p ∧ p ≤ 77) ∨ (100 ≤ p ∧ p ≤ 124) ∨ (143 ≤ p ∧ p ≤ 167)

/-- The pass at its loop's test with `m` callouts examined in this
section: thirteen steps for each the batch has left, then the way
out. -/
def lp (m : Nat) : Nat := 31 + 13 * (CALLOUT_BATCH - m)

/-- Steps left to the unmask, at most. -/
def rk (c : Cpu) : Nat :=
  if c.pc ≤ 34 then 1 + lp 0 + (34 - c.pc)
  else if c.pc = 35 then (if c.l "due" = 1 then 31 else lp (c.l "n"))
  else if c.pc ≤ 44 then lp (c.l "n" + 1) + (48 - c.pc)
  else if c.pc = 45 then lp (c.l "n") + 3
  else if c.pc = 46 then 33
  else if c.pc = 47 then (if c.l "due" = 1 then 32 else lp (c.l "n") + 1)
  else if c.pc ≤ 77 then 78 - c.pc
  else if c.pc ≤ 124 then 125 - c.pc
  else 168 - c.pc

set_option hygiene false in
/-- One step of the section's CPU: the rank is lower. -/
syntax "ck " ident (" with " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
set_option hygiene false in
macro_rules
  | `(tactic| ck $hp:ident) =>
    `(tactic| (step_simp $hp prog_eq with [progL]
               first
                | (simp [rk, lp, CALLOUT_BATCH, inSeg, $hp:ident, upd_apply]; done)
                | (simp [rk, lp, CALLOUT_BATCH, inSeg, $hp:ident, upd_apply] <;> omega)
                | (simp [rk, lp, CALLOUT_BATCH, inSeg, $hp:ident, upd_apply] <;> split <;> omega)))
  | `(tactic| ck $hp:ident with [$ls,*]) =>
    `(tactic| (step_simp $hp prog_eq with [progL]
               first
                | (simp [rk, lp, CALLOUT_BATCH, inSeg, $hp:ident, upd_apply, $ls,*]; done)
                | (simp [rk, lp, CALLOUT_BATCH, inSeg, $hp:ident, upd_apply, $ls,*] <;> omega)
                | (simp [rk, lp, CALLOUT_BATCH, inSeg, $hp:ident, upd_apply, $ls,*] <;> split <;> omega)))

theorem own_run (k : Fin n) (v : Nat) (hr : 27 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 77) :
    inSeg ((step prog s k v).cpu k).pc → rk ((step prog s k v).cpu k) < rk (s.cpu k) := by
  pc_cases (s.cpu k).pc : 27 .. 78 with hp
  · omega
  · by_cases hc0 : (s.cpu k).l "st" = 0   -- 27
    · ck hp with [hc0]
    · ck hp with [hc0]
  · ck hp   -- 28
  · ck hp   -- 29
  · ck hp   -- 30
  · ck hp   -- 31
  · ck hp   -- 32
  · ck hp   -- 33
  · ck hp   -- 34
  · by_cases hc0 : (s.cpu k).l "cu" = 0   -- 35
    · by_cases hc1 : (s.cpu k).l "due" = 0
      · by_cases hc2 : (s.cpu k).l "n" < 16
        · ck hp with [hc0, hc1, hc2]
        · ck hp with [hc0, hc1, hc2]
      · by_cases hc2 : (s.cpu k).l "n" < 16
        · ck hp with [hc0, hc1, hc2]
        · ck hp with [hc0, hc1, hc2]
    · by_cases hc1 : (s.cpu k).l "due" = 0
      · by_cases hc2 : (s.cpu k).l "n" < 16
        · ck hp with [hc0, hc1, hc2]
        · ck hp with [hc0, hc1, hc2]
      · by_cases hc2 : (s.cpu k).l "n" < 16
        · ck hp with [hc0, hc1, hc2]
        · ck hp with [hc0, hc1, hc2]
  · ck hp   -- 36
  · ck hp   -- 37
  · by_cases hc0 : (s.cpu k).l "now" < (s.cpu k).l "rd"   -- 38
    · ck hp with [hc0]
    · ck hp with [hc0]
  · ck hp   -- 39
  · by_cases hc0 : (s.cpu k).l "rd" < (s.cpu k).l "mn"   -- 40
    · ck hp with [hc0]
    · ck hp with [hc0]
  · ck hp   -- 41
  · ck hp   -- 42
  · ck hp   -- 43
  · ck hp   -- 44
  · ck hp   -- 45
  · ck hp   -- 46
  · ck hp   -- 47
  · by_cases hc0 : (s.cpu k).l "due" = 1   -- 48
    · ck hp with [hc0]
    · ck hp with [hc0]
  · ck hp   -- 49
  · ck hp   -- 50
  · ck hp   -- 51
  · ck hp   -- 52
  · by_cases hc0 : (s.cpu k).l "pv" = 0   -- 53
    · ck hp with [hc0]
    · ck hp with [hc0]
  · ck hp   -- 54
  · ck hp   -- 55
  · ck hp   -- 56
  · by_cases hc0 : (s.cpu k).l "nx" = 0   -- 57
    · ck hp with [hc0]
    · ck hp with [hc0]
  · ck hp   -- 58
  · ck hp   -- 59
  · ck hp   -- 60
  · ck hp   -- 61
  · ck hp   -- 62
  · ck hp   -- 63
  · ck hp   -- 64
  · ck hp   -- 65
  · ck hp   -- 66
  · by_cases hc0 : (s.cpu k).l "cu" = 0   -- 67
    · ck hp with [hc0]
    · ck hp with [hc0]
  · ck hp   -- 68
  · ck hp   -- 69
  · by_cases hc0 : (s.cpu k).l "now" < (s.cpu k).l "mn"   -- 70
    · ck hp with [hc0]
    · ck hp with [hc0]
  · ck hp   -- 71
  · ck hp   -- 72
  · ck hp   -- 73
  · ck hp   -- 74
  · ck hp   -- 75
  · ck hp   -- 76
  · ck hp   -- 77
  · omega

theorem own_set (k : Fin n) (v : Nat) (hr : 100 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 124) :
    inSeg ((step prog s k v).cpu k).pc → rk ((step prog s k v).cpu k) < rk (s.cpu k) := by
  pc_cases (s.cpu k).pc : 100 .. 125 with hp
  · omega
  · ck hp   -- 100
  · by_cases hc0 : (s.cpu k).l "a" = 0   -- 101
    · ck hp with [hc0]
    · ck hp with [hc0]
  · ck hp   -- 102
  · ck hp   -- 103
  · ck hp   -- 104
  · ck hp   -- 105
  · ck hp   -- 106
  · ck hp   -- 107
  · ck hp   -- 108
  · ck hp   -- 109
  · ck hp   -- 110
  · by_cases hc0 : (s.cpu k).l "d" < (s.cpu k).l "mn"   -- 111
    · ck hp with [hc0]
    · ck hp with [hc0]
  · ck hp   -- 112
  · ck hp   -- 113
  · ck hp   -- 114
  · ck hp   -- 115
  · ck hp   -- 116
  · ck hp   -- 117
  · by_cases hc0 : (s.cpu k).l "cu" = 0   -- 118
    · ck hp with [hc0]
    · ck hp with [hc0]
  · ck hp   -- 119
  · ck hp   -- 120
  · ck hp   -- 121
  · ck hp   -- 122
  · ck hp   -- 123
  · ck hp   -- 124
  · omega

theorem own_can (k : Fin n) (v : Nat) (hr : 143 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 167) :
    inSeg ((step prog s k v).cpu k).pc → rk ((step prog s k v).cpu k) < rk (s.cpu k) := by
  pc_cases (s.cpu k).pc : 143 .. 168 with hp
  · omega
  · ck hp   -- 143
  · by_cases hc0 : (s.cpu k).l "a" = 0   -- 144
    · ck hp with [hc0]
    · ck hp with [hc0]
  · ck hp   -- 145
  · ck hp   -- 146
  · ck hp   -- 147
  · by_cases hc0 : (s.cpu k).l "sc" = (s.cpu k).l "co"   -- 148
    · ck hp with [hc0]
    · ck hp with [hc0]
  · ck hp   -- 149
  · ck hp   -- 150
  · by_cases hc0 : (s.cpu k).l "pv" = 0   -- 151
    · ck hp with [hc0]
    · ck hp with [hc0]
  · ck hp   -- 152
  · ck hp   -- 153
  · ck hp   -- 154
  · by_cases hc0 : (s.cpu k).l "nx" = 0   -- 155
    · ck hp with [hc0]
    · ck hp with [hc0]
  · ck hp   -- 156
  · ck hp   -- 157
  · ck hp   -- 158
  · ck hp   -- 159
  · ck hp   -- 160
  · ck hp   -- 161
  · by_cases hc0 : (s.cpu k).l "rn" = (s.cpu k).l "co"   -- 162
    · ck hp with [hc0]
    · ck hp with [hc0]
  · ck hp   -- 163
  · ck hp   -- 164
  · ck hp   -- 165
  · ck hp   -- 166
  · ck hp   -- 167
  · omega

/-! ## Positive inside -/

macro "rp " hp:ident : tactic =>
  `(tactic| first
     | (simp [rk, lp, $hp:ident]; done)
     | (simp [rk, lp, $hp:ident] <;> omega)
     | (simp [rk, lp, $hp:ident] <;> split <;> omega))

theorem rk_pos_run (c : Cpu) (hr : 27 ≤ c.pc ∧ c.pc ≤ 77) : 0 < rk c := by
  pc_cases c.pc : 27 .. 78 with hp
  · omega
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · omega

theorem rk_pos_set (c : Cpu) (hr : 100 ≤ c.pc ∧ c.pc ≤ 124) : 0 < rk c := by
  pc_cases c.pc : 100 .. 125 with hp
  · omega
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · omega

theorem rk_pos_can (c : Cpu) (hr : 143 ≤ c.pc ∧ c.pc ≤ 167) : 0 < rk c := by
  pc_cases c.pc : 143 .. 168 with hp
  · omega
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · rp hp
  · omega

theorem rk_pos (c : Cpu) (h : inSeg c.pc) : 0 < rk c := by
  rcases h with h | h | h
  · exact rk_pos_run c h
  · exact rk_pos_set c h
  · exact rk_pos_can c h

theorem step_other (j k : Fin n) (v : Nat) (hjk : j ≠ k) :
    (step prog s j v).cpu k = s.cpu k := by
  unfold step
  split
  · rfl
  · simp [upd_apply, Ne.symm hjk]
  · simp [Ne.symm hjk]
  · simp [Ne.symm hjk]

/-! ## The ranking is one -/

/-- In a masked section with its ticket served. -/
def InSeg (k : Fin n) (s : Sys n) : Prop := inSeg (s.cpu k).pc

/-- `m` is `k`'s rank in `s`. -/
def Meas (k : Fin n) (s : Sys n) (m : Nat) : Prop := m = rk (s.cpu k)

/-- A step of the section's own CPU lowers its rank. -/
theorem meas_own (k : Fin n) (v : Nat) (hP : inSeg (s.cpu k).pc)
    (hP' : inSeg ((step prog s k v).cpu k).pc) :
    rk ((step prog s k v).cpu k) < rk (s.cpu k) := by
  rcases hP with h | h | h
  · exact own_run k v h hP'
  · exact own_set k v h hP'
  · exact own_can k v h hP'

/-- **The ranking** (recipe 9), the CPU awaited being the section's
own: positive in the section, raised by no step of any CPU, lowered
by every step of its own. -/
theorem seg_ranked (k : Fin n) :
    Ranked prog (init n) (InSeg k) (fun _ j => j = k) (Meas k) where
  pos := by
    intro s m _ hP hm
    rw [hm]; exact rk_pos _ hP
  step := by
    intro s m j v _ hP hm hP'
    subst hm
    by_cases hjk : j = k
    · subst hjk
      have hlt := meas_own j v hP hP'
      exact ⟨_, rfl, Nat.le_of_lt hlt, fun _ => hlt⟩
    · refine ⟨_, rfl, ?_, fun e => absurd e hjk⟩
      rw [step_other j k v hjk]; exact Nat.le_refl _

/-! ## The bounds -/

/-- `callout_set`'s section, to its unmask. -/
def CALLOUT_SET_MAX : Nat := 25
/-- A round of `callout_cancel`'s. -/
def CALLOUT_CANCEL_MAX : Nat := 25
/-- One section of `callout_run_due`: the batch, thirteen steps a
callout, and the pop of one that is due. -/
def CALLOUT_RUN_MAX : Nat := 39 + 13 * CALLOUT_BATCH
/-- The largest: any masked section of the callout lock, from its
ticket's service to the unmask. -/
def CALLOUT_SECTION_MAX : Nat := CALLOUT_RUN_MAX

theorem set_le_section : CALLOUT_SET_MAX ≤ CALLOUT_SECTION_MAX := by
  unfold CALLOUT_SET_MAX CALLOUT_SECTION_MAX CALLOUT_RUN_MAX; omega
theorem cancel_le_section : CALLOUT_CANCEL_MAX ≤ CALLOUT_SECTION_MAX := by
  unfold CALLOUT_CANCEL_MAX CALLOUT_SECTION_MAX CALLOUT_RUN_MAX; omega

/-- A CPU inside a section is within `CALLOUT_SECTION_MAX` of its
unmask, wherever in the section it is. -/
theorem rk_le_section (c : Cpu) (h : inSeg c.pc) : rk c ≤ CALLOUT_SECTION_MAX := by
  unfold CALLOUT_SECTION_MAX CALLOUT_RUN_MAX CALLOUT_BATCH
  unfold rk lp CALLOUT_BATCH inSeg at *
  repeat' split
  all_goals omega

/-- **`callout_set`'s masked section is bounded.** From its first
instruction under the lock, along any execution, CPU `k` takes at
most `CALLOUT_SET_MAX` steps of its own before it is past its
`intr_restore`. -/
theorem set_bounded (k : Fin n) (hr : Reach prog (init n) s) (hp : (s.cpu k).pc = 100)
    {σ : Trace n} {c : Nat} (ha : Awaited prog (InSeg k) (fun _ j => j = k) s σ c) :
    c ≤ CALLOUT_SET_MAX := by
  have hb := (seg_ranked k).bound hr rfl ha
  simp [rk, hp] at hb
  unfold CALLOUT_SET_MAX
  omega

/-- **A round of `callout_cancel`'s masked section is bounded**,
likewise, by `CALLOUT_CANCEL_MAX`. -/
theorem cancel_bounded (k : Fin n) (hr : Reach prog (init n) s) (hp : (s.cpu k).pc = 143)
    {σ : Trace n} {c : Nat} (ha : Awaited prog (InSeg k) (fun _ j => j = k) s σ c) :
    c ≤ CALLOUT_CANCEL_MAX := by
  have hb := (seg_ranked k).bound hr rfl ha
  simp [rk, hp] at hb
  unfold CALLOUT_CANCEL_MAX
  omega

/-- **A section of `callout_run_due` is bounded**, by
`CALLOUT_RUN_MAX`: at most `CALLOUT_BATCH` callouts examined, the
list's length nowhere in it. -/
theorem run_bounded (k : Fin n) (hr : Reach prog (init n) s) (hp : (s.cpu k).pc = 27)
    {σ : Trace n} {c : Nat} (ha : Awaited prog (InSeg k) (fun _ j => j = k) s σ c) :
    c ≤ CALLOUT_RUN_MAX := by
  have hb := (seg_ranked k).bound hr rfl ha
  simp [rk, lp, hp] at hb
  unfold CALLOUT_RUN_MAX
  omega

/-! No `sorry` beneath the theorems. -/

/-- info: 'Time.Callout.set_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms set_bounded

/-- info: 'Time.Callout.cancel_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cancel_bounded

/-- info: 'Time.Callout.run_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms run_bounded

end Time.Callout
