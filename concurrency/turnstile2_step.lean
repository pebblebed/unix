-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.turnstile2_fr

/-!
# concurrency/turnstile2_step.lean

The step theorem of concurrency/turnstile2_inv.lean's invariant, in
progress (PLAN.md, "In flight"): here the steps outside the chain
lock's section that write none of the structure's words.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
-- A simp that walks the listing to a pc needs more than the default depth.
set_option maxRecDepth 8000

namespace Concurrency.Turnstile2
open Model

variable {n : Nat} {s : Sys n}

set_option hygiene false in
/-- The roles are the same before and after: by pc. -/
macro "t_roles " hp:ident : tactic =>
  `(tactic| (constructor <;>
      simp [tailStale, prevStale, priStale, enrolling, unlinked, cntLow, cntHigh, emptyWin, transit,
        swapWin, sobjWin, appended, sleeping, popping, moving, poppedT, iP, iQ, $hp:ident,
        upd_apply]))

set_option hygiene false in
/-- A step that writes none of the structure's words and changes no
role: `Inv.local`, each side condition by simplification at the pc. -/
macro "t_local " hp:ident : tactic =>
  `(tactic| (refine Inv.local h hL hC k _ _ _ ?_ ?_ ?_ ?_ rfl ?_ ?_ ?_ ?_
             · first
               | exact GSame.rfl
               | (constructor <;> intro _ <;> simp [Store.set_def])
             · intro _; simp [Store.set_def]
             · intro _; simp [Store.set_def]
             · intro _; simp [Store.set_def]
             · t_roles $hp
             · (have hl0 := h.lkCpu k
                simp only [LockCpu, holding, freshSv, inCrit, $hp:ident, upd_apply] at hl0 ⊢
                simp_all <;> omega)
             · simp [holding, $hp:ident, upd_apply]
             · (have hq := hC k
                cases hq
                constructor <;> (try intro hh) <;>
                  simp only [$hp:ident, upd_apply, Store.set_def, sleeping, popping, poppedT, iP, iQ,
                    chain, NLOCKS, NCHAIN, NPRIO, BLOCKED, WAKING, RUNNING, emptyBelow] at * <;>
                  simp_all <;> omega)))

set_option maxHeartbeats 4000000 in
/-- The steps before the chain lock's ticket. -/
theorem step_pre (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 4 ∨ (s.cpu k).pc = 5 ∨ (s.cpu k).pc = 6 ∨ (s.cpu k).pc = 7) :
    Inv (step prog s k v) := by
  rcases hp with hp | hp | hp | hp
  · by_cases hv : v < 2
    · step_simp hp prog_eq
      simp only [hv, ↓reduceIte]
      t_local hp
    · step_simp hp prog_eq
      simp only [hv, ↓reduceIte]
      t_local hp
  · step_simp hp prog_eq; t_local hp
  · step_simp hp prog_eq; t_local hp
  · step_simp hp prog_eq; t_local hp

set_option hygiene false in
/-- A branch, one way: `hc` decides its condition. -/
macro "t_branch " hp:ident hc:ident : tactic =>
  `(tactic| (step_simp $hp prog_eq
             simp only [$hc:ident, beq_iff_eq, beq_self_eq_true, ↓reduceIte, ite_true, ite_false,
                        decide_eq_true_eq, bne_iff_ne, ne_eq, not_false_eq_true, not_true_eq_false,
                        decide_true, decide_false, bne_self_eq_false, Bool.false_eq_true]
             t_local $hp))

set_option maxHeartbeats 4000000 in
/-- The spin for the chain lock, after the ticket. -/
theorem step_spin (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat)
    (hr : 9 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 13) : Inv (step prog s k v) := by
  have hp : (s.cpu k).pc = 9 ∨ (s.cpu k).pc = 10 ∨ (s.cpu k).pc = 11 ∨ (s.cpu k).pc = 12 ∨
      (s.cpu k).pc = 13 := by omega
  rcases hp with hp | hp | hp | hp | hp
  · step_simp hp prog_eq; t_local hp
  · by_cases hc : (s.cpu k).l "sv" = (s.cpu k).l "tk"
    · t_branch hp hc
    · t_branch hp hc
  · step_simp hp prog_eq; t_local hp
  · step_simp hp prog_eq; t_local hp
  · step_simp hp prog_eq; t_local hp

set_option maxHeartbeats 4000000 in
/-- The sleep: the loads of the state word and the pause. -/
theorem step_sleep (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat)
    (hr : 41 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 45) : Inv (step prog s k v) := by
  have hp : (s.cpu k).pc = 41 ∨ (s.cpu k).pc = 42 ∨ (s.cpu k).pc = 43 ∨ (s.cpu k).pc = 44 ∨
      (s.cpu k).pc = 45 := by omega
  rcases hp with hp | hp | hp | hp | hp
  · step_simp hp prog_eq; t_local hp
  · by_cases hc : (s.cpu k).l "st2" = 0
    · t_branch hp hc
    · t_branch hp hc
  · step_simp hp prog_eq; t_local hp
  · step_simp hp prog_eq; t_local hp
  · step_simp hp prog_eq; t_local hp

set_option maxHeartbeats 4000000 in
/-- The way back to the loop's head. -/
theorem step_tail (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat)
    (hp : (s.cpu k).pc = 3 ∨ (s.cpu k).pc = 47 ∨ (s.cpu k).pc = 124 ∨ (s.cpu k).pc = 125) :
    Inv (step prog s k v) := by
  rcases hp with hp | hp | hp | hp
  · step_simp hp prog_eq; t_local hp
  · step_simp hp prog_eq; t_local hp
  · step_simp hp prog_eq; t_local hp
  · step_simp hp prog_eq; t_local hp

/-! ## Inside the chain section: the steps that write no word and cross no window's edge

One theorem an instruction, or one a side of a branch (`_t`: its
condition holds, `_f`: it does not), each by `t_local`. The
instructions that write a word, and the branches and assignments
that need a fact of the whole structure, are owed. -/

set_option maxHeartbeats 1000000 in
theorem step_14 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 14) :
    Inv (step prog s k v) := by
  by_cases hv : v < 3
  · step_simp hp prog_eq; simp only [hv, ↓reduceIte]; t_local hp
  · step_simp hp prog_eq; simp only [hv, ↓reduceIte]; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_16 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 16) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq; t_local hp

set_option maxHeartbeats 1000000 in
/-- The blocker's `lend_return` (T.2b): a primitive, so a local step;
the roles and clauses at 18 are those at 19, the state being the
same. -/
theorem step_18 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 18) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_19 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 19) :
    Inv (step prog s k v) := by
  by_cases hv : v < 4
  · step_simp hp prog_eq; simp only [hv, ↓reduceIte]; t_local hp
  · step_simp hp prog_eq; simp only [hv, ↓reduceIte]; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_20 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 20) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_22 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 22) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_25 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 25) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_27 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 27) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_31 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 31) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_35 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 35) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_37 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 37) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_49 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 49) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_51 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 51) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_52 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 52) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_54 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 54) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_55 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 55) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_58 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 58) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_59 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 59) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_60 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 60) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_64 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 64) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_68 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 68) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_71 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 71) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_76 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 76) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_78 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 78) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_80 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 80) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_81 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 81) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_84 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 84) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_85 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 85) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_89 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 89) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_90 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 90) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_91 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 91) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_93 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 93) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_94 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 94) :
    Inv (step prog s k v) := by
  by_cases hv : v < 4
  · step_simp hp prog_eq; simp only [hv, ↓reduceIte]; t_local hp
  · step_simp hp prog_eq; simp only [hv, ↓reduceIte]; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_95 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 95) :
    Inv (step prog s k v) := by
  by_cases hv : v < 5
  · step_simp hp prog_eq; simp only [hv, ↓reduceIte]; t_local hp
  · step_simp hp prog_eq; simp only [hv, ↓reduceIte]; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_96 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 96) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_99 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 99) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_101 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 101) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_103 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 103) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_104 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 104) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_107 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 107) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_111 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 111) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_114 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 114) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_118 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 118) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_122 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 122) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_15_t (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 15)
    (hc : (s.cpu k).l "op" = 0) :
    Inv (step prog s k v) := by
  t_branch hp hc

set_option maxHeartbeats 1000000 in
theorem step_15_f (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 15)
    (hc : ¬ (s.cpu k).l "op" = 0) :
    Inv (step prog s k v) := by
  t_branch hp hc

set_option maxHeartbeats 1000000 in
theorem step_21_t (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 21)
    (hc : (s.cpu k).l "ts" = 0) :
    Inv (step prog s k v) := by
  t_branch hp hc

set_option maxHeartbeats 1000000 in
theorem step_48_t (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 48)
    (hc : (s.cpu k).l "op" = 1) :
    Inv (step prog s k v) := by
  t_branch hp hc

set_option maxHeartbeats 1000000 in
theorem step_48_f (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 48)
    (hc : ¬ (s.cpu k).l "op" = 1) :
    Inv (step prog s k v) := by
  t_branch hp hc

set_option maxHeartbeats 1000000 in
theorem step_50_t (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 50)
    (hc : (s.cpu k).l "ts" = 0) :
    Inv (step prog s k v) := by
  t_branch hp hc

set_option maxHeartbeats 1000000 in
theorem step_50_f (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 50)
    (hc : ¬ (s.cpu k).l "ts" = 0) :
    Inv (step prog s k v) := by
  t_branch hp hc

set_option maxHeartbeats 1000000 in
theorem step_56_t (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 56)
    (hc : (s.cpu k).l "t" = 0) :
    Inv (step prog s k v) := by
  t_branch hp hc

set_option maxHeartbeats 1000000 in
theorem step_56_f (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 56)
    (hc : ¬ (s.cpu k).l "t" = 0) :
    Inv (step prog s k v) := by
  t_branch hp hc

set_option maxHeartbeats 1000000 in
theorem step_62_t (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 62)
    (hc : (s.cpu k).l "pv" = 0) :
    Inv (step prog s k v) := by
  t_branch hp hc

set_option maxHeartbeats 1000000 in
theorem step_62_f (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 62)
    (hc : ¬ (s.cpu k).l "pv" = 0) :
    Inv (step prog s k v) := by
  t_branch hp hc

set_option maxHeartbeats 1000000 in
theorem step_79_t (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 79)
    (hc : (s.cpu k).l "m" = (s.cpu k).l "ts") :
    Inv (step prog s k v) := by
  t_branch hp hc

set_option maxHeartbeats 1000000 in
theorem step_82_t (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 82)
    (hc : (s.cpu k).l "t" = 0) :
    Inv (step prog s k v) := by
  t_branch hp hc

set_option maxHeartbeats 1000000 in
theorem step_97_f (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 97)
    (hc : ¬ (s.cpu k).l "m" = (s.cpu k).l "l") :
    Inv (step prog s k v) := by
  t_branch hp hc

set_option maxHeartbeats 1000000 in
theorem step_100_t (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 100)
    (hc : (s.cpu k).l "q" = (s.cpu k).l "p") :
    Inv (step prog s k v) := by
  t_branch hp hc

set_option maxHeartbeats 1000000 in
theorem step_105_t (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 105)
    (hc : (s.cpu k).l "pv" = 0) :
    Inv (step prog s k v) := by
  t_branch hp hc

set_option maxHeartbeats 1000000 in
theorem step_105_f (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 105)
    (hc : ¬ (s.cpu k).l "pv" = 0) :
    Inv (step prog s k v) := by
  t_branch hp hc

end Concurrency.Turnstile2
