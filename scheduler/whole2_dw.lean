-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole2_j
import scheduler.dlist

/-!
# scheduler/whole2_dw.lean

The two facts scheduler/whole2_d.lean needs of every instruction of
the loop's program (scheduler/whole2.lean), by evaluating it: apart
from this module so that an edit to the assembly does not re-run 239
evaluations (HACKING.md, "Build times").

    nw_step      an instruction that is not one of the fourteen
                 stores of `qprev`, `qof` and `qlv` (`WR`) leaves
                 those three words as they were
    role_step    an instruction that is none of those, nor one of
                 the seven that change the witness (`WIT`: the link
                 stores and the pop), nor the switch, keeps its
                 CPU's roles: an excuse it had it has, an enqueue
                 before its link is still one for the same thread,
                 and it is at no pc where a clause speaks of a
                 store just made
    role_switch  the switch resumes a context that is in no enqueue
                 and no pick (`JQ`'s `ctx`), so in no role

The roles are the excuses of scheduler/dlist.lean's `DL`, as pcs and
locals of this program: `prevX`, `linkX`, `unlX`; the tail's is
whole2_j.lean's `stale`.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 2000

namespace Scheduler.Whole2
open Model Scheduler.Fifo

variable {n : Nat} {s : Sys n}

/-! ## The excuses, as roles of this program's CPUs -/

/-- The pick popped the thread before `b` and has not yet cleared
`b`'s `qprev`. -/
def prevX (c : Cpu) (b : Nat) : Prop := c.l "nx" = b ∧ b ≠ 0 ∧ (c.pc = 140 ∨ c.pc = 141)

/-- An enqueue linked `τ` and has not yet written its `qof`. -/
def linkX (c : Cpu) (τ : Nat) : Prop :=
  c.l "et" = τ ∧ (c.pc = 52 ∨ c.pc = 56 ∨ c.pc = 57 ∨ c.pc = 58 ∨
                  c.pc = 96 ∨ c.pc = 100 ∨ c.pc = 101 ∨ c.pc = 102 ∨
                  c.pc = 217 ∨ c.pc = 221 ∨ c.pc = 222 ∨ c.pc = 223)

/-- The pick popped `τ` and has not yet cleared its `qof`; or `τ` is
being linked. -/
def unlX (c : Cpu) (τ : Nat) : Prop :=
  (c.l "next" = τ ∧ τ ≠ 0 ∧ 140 ≤ c.pc ∧ c.pc ≤ 143) ∨ linkX c τ

/-- The pcs whose instruction stores to `qprev`, `qof` or `qlv`. -/
def WR (p : Nat) : Prop :=
  p = 50 ∨ p = 54 ∨ p = 57 ∨ p = 58 ∨ p = 94 ∨ p = 98 ∨ p = 101 ∨ p = 102 ∨
  p = 215 ∨ p = 219 ∨ p = 222 ∨ p = 223 ∨ p = 141 ∨ p = 143

/-- The pcs whose instruction changes the witness: the two link
stores of each enqueue, and the pop. -/
def WIT (p : Nat) : Prop :=
  p = 51 ∨ p = 55 ∨ p = 95 ∨ p = 99 ∨ p = 216 ∨ p = 220 ∨ p = 139

/-- A compare-and-swap of another word. -/
theorem ite_set_ne {c : Prop} [Decidable c] (g : Store) (a w : String) (i v x : Nat)
    (h : w ≠ a) : (if c then g.set a i v else g) w x = g w x := by
  split <;> simp [Store.set_def, h]

set_option hygiene false in
macro "nw_k " hp:ident : tactic => `(tactic| (
  intro x
  step_simp $hp prog_eq with [progL]
  first
  | (simp [Store.set_def]; done)
  | exact ⟨ite_set_ne _ _ _ _ _ _ (by decide), ite_set_ne _ _ _ _ _ _ (by decide),
           ite_set_ne _ _ _ _ _ _ (by decide)⟩
  | (split <;> simp [Store.set_def]; done)))

set_option maxHeartbeats 8000000 in
/-- Every other instruction leaves the three new words as they
were. -/
theorem nw_step (s : Sys n) (k : Fin n) (v : Nat) (hw : ¬ WR (s.cpu k).pc) :
    ∀ x, (step prog s k v).g "qprev" x = s.g "qprev" x ∧
         (step prog s k v).g "qof" x = s.g "qof" x ∧
         (step prog s k v).g "qlv" x = s.g "qlv" x := by
  by_cases hh : 239 ≤ (s.cpu k).pc
  · have hnone : prog[(s.cpu k).pc]? = none := by
      apply List.getElem?_eq_none; rw [prog_length]; omega
    intro x; simp [step, hnone]
  pc_cases (s.cpu k).pc : 239 with hp
  all_goals first
    | omega
    | (exfalso; apply hw; simp [WR, hp]; done)
    | nw_k hp

/-- The pcs at which a clause speaks of an enqueue's own stores. -/
def PV (p : Nat) : Prop :=
  p = 51 ∨ p = 55 ∨ p = 58 ∨ p = 95 ∨ p = 99 ∨ p = 102 ∨ p = 216 ∨ p = 220 ∨ p = 223

/-- What a step that writes no new word and keeps the witness does
to its CPU's roles: none ends, and none begins. -/
def RoleKeep (c c' : Cpu) : Prop :=
  (∀ b, prevX c b → prevX c' b) ∧ (∀ τ, linkX c τ → linkX c' τ) ∧ (∀ τ, unlX c τ → unlX c' τ) ∧
  (siteWin c → siteWin c' ∧ c'.l "et" = c.l "et") ∧
  ¬ PV c'.pc ∧
  ((c'.pc = 140 ∨ c'.pc = 141) →
    c.pc = 140 ∧ c'.l "nx" = c.l "nx" ∧ c'.l "pi" = c.l "pi" ∧ c'.l "q" = c.l "q")

set_option hygiene false in
macro "rk_k " hp:ident : tactic => `(tactic| (
  unfold RoleKeep
  step_simp $hp prog_eq with [progL]
  first
  | (simp [prevX, linkX, unlX, siteWin, PV, upd_apply, $hp:ident]; done)
  | (simp [prevX, linkX, unlX, siteWin, PV, upd_apply, $hp:ident] <;> omega)
  | (split <;> simp_all [prevX, linkX, unlX, siteWin, PV, upd_apply, $hp:ident]; done)
  | (split <;> simp_all [prevX, linkX, unlX, siteWin, PV, upd_apply, $hp:ident] <;> omega)))

set_option maxHeartbeats 16000000 in
/-- Every instruction but the stores of the new words, the link
stores, the pop and the switch keeps its CPU's roles. -/
theorem role_step (s : Sys n) (k : Fin n) (v : Nat)
    (hw : ¬ WR (s.cpu k).pc) (hwit : ¬ WIT (s.cpu k).pc) (hsw : (s.cpu k).pc ≠ 182) :
    RoleKeep (s.cpu k) ((step prog s k v).cpu k) := by
  by_cases hh : 239 ≤ (s.cpu k).pc
  · have hnone : prog[(s.cpu k).pc]? = none := by
      apply List.getElem?_eq_none; rw [prog_length]; omega
    simp only [step, hnone]
    refine ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => ⟨h, rfl⟩, ?_, ?_⟩
    · unfold PV; omega
    · omega
  pc_cases (s.cpu k).pc : 239 with hp
  all_goals first
    | omega
    | (exfalso; apply hw; simp [WR, hp]; done)
    | (exfalso; apply hwit; simp [WIT, hp]; done)
    | rk_k hp

/-- The switch resumes a context that is in no enqueue and no pick,
so in no role. -/
theorem role_switch (s : Sys n) (k : Fin n) (v : Nat) (hctx : ∀ t, ¬ jreg (s.ctx t).pc)
    (hp : (s.cpu k).pc = 182) : RoleKeep (s.cpu k) ((step prog s k v).cpu k) := by
  have hc' : ¬ jreg ((step prog s k v).cpu k).pc := by
    step_simp hp prog_eq with [progL]
    simp only [upd_same]
    by_cases e : (s.cpu k).l "next" = (s.cpu k).l "cur"
    · rw [e]; simp [jreg]
    · simp only [upd_ne _ _ _ _ e]; exact hctx _
  refine ⟨fun b h => ?_, fun τ h => ?_, fun τ h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · simp [prevX, hp] at h
  · simp [linkX, hp] at h
  · simp [unlX, linkX, hp] at h
  · simp [siteWin, hp] at h
  · exact hc' (by unfold PV at h; unfold jreg; omega)
  · exact absurd (by unfold jreg; omega) hc'

end Scheduler.Whole2
