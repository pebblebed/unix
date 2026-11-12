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
    (hr : 40 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 44) : Inv (step prog s k v) := by
  have hp : (s.cpu k).pc = 40 ∨ (s.cpu k).pc = 41 ∨ (s.cpu k).pc = 42 ∨ (s.cpu k).pc = 43 ∨
      (s.cpu k).pc = 44 := by omega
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
    (hp : (s.cpu k).pc = 3 ∨ (s.cpu k).pc = 46 ∨ (s.cpu k).pc = 123 ∨ (s.cpu k).pc = 124) :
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
theorem step_18 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 18) :
    Inv (step prog s k v) := by
  by_cases hv : v < 4
  · step_simp hp prog_eq; simp only [hv, ↓reduceIte]; t_local hp
  · step_simp hp prog_eq; simp only [hv, ↓reduceIte]; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_19 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 19) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_21 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 21) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_24 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 24) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_26 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 26) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_30 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 30) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_34 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 34) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_36 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 36) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_48 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 48) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_50 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 50) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_51 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 51) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_53 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 53) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_54 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 54) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_57 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 57) :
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
theorem step_63 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 63) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_67 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 67) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_70 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 70) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_75 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 75) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_77 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 77) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_79 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 79) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_80 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 80) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_83 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 83) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_84 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 84) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_88 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 88) :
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
theorem step_92 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 92) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_93 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 93) :
    Inv (step prog s k v) := by
  by_cases hv : v < 4
  · step_simp hp prog_eq; simp only [hv, ↓reduceIte]; t_local hp
  · step_simp hp prog_eq; simp only [hv, ↓reduceIte]; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_94 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 94) :
    Inv (step prog s k v) := by
  by_cases hv : v < 5
  · step_simp hp prog_eq; simp only [hv, ↓reduceIte]; t_local hp
  · step_simp hp prog_eq; simp only [hv, ↓reduceIte]; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_95 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 95) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_98 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 98) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_100 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 100) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_102 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 102) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_103 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 103) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_106 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 106) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_110 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 110) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_113 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 113) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_117 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 117) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq; t_local hp

set_option maxHeartbeats 1000000 in
theorem step_121 (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 121) :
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
theorem step_20_t (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 20)
    (hc : (s.cpu k).l "ts" = 0) :
    Inv (step prog s k v) := by
  t_branch hp hc

set_option maxHeartbeats 1000000 in
theorem step_47_t (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 47)
    (hc : (s.cpu k).l "op" = 1) :
    Inv (step prog s k v) := by
  t_branch hp hc

set_option maxHeartbeats 1000000 in
theorem step_47_f (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 47)
    (hc : ¬ (s.cpu k).l "op" = 1) :
    Inv (step prog s k v) := by
  t_branch hp hc

set_option maxHeartbeats 1000000 in
theorem step_49_t (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 49)
    (hc : (s.cpu k).l "ts" = 0) :
    Inv (step prog s k v) := by
  t_branch hp hc

set_option maxHeartbeats 1000000 in
theorem step_49_f (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 49)
    (hc : ¬ (s.cpu k).l "ts" = 0) :
    Inv (step prog s k v) := by
  t_branch hp hc

set_option maxHeartbeats 1000000 in
theorem step_55_t (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 55)
    (hc : (s.cpu k).l "t" = 0) :
    Inv (step prog s k v) := by
  t_branch hp hc

set_option maxHeartbeats 1000000 in
theorem step_55_f (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 55)
    (hc : ¬ (s.cpu k).l "t" = 0) :
    Inv (step prog s k v) := by
  t_branch hp hc

set_option maxHeartbeats 1000000 in
theorem step_61_t (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 61)
    (hc : (s.cpu k).l "pv" = 0) :
    Inv (step prog s k v) := by
  t_branch hp hc

set_option maxHeartbeats 1000000 in
theorem step_61_f (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 61)
    (hc : ¬ (s.cpu k).l "pv" = 0) :
    Inv (step prog s k v) := by
  t_branch hp hc

set_option maxHeartbeats 1000000 in
theorem step_78_t (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 78)
    (hc : (s.cpu k).l "m" = (s.cpu k).l "ts") :
    Inv (step prog s k v) := by
  t_branch hp hc

set_option maxHeartbeats 1000000 in
theorem step_81_t (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 81)
    (hc : (s.cpu k).l "t" = 0) :
    Inv (step prog s k v) := by
  t_branch hp hc

set_option maxHeartbeats 1000000 in
theorem step_96_f (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 96)
    (hc : ¬ (s.cpu k).l "m" = (s.cpu k).l "l") :
    Inv (step prog s k v) := by
  t_branch hp hc

set_option maxHeartbeats 1000000 in
theorem step_99_t (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 99)
    (hc : (s.cpu k).l "q" = (s.cpu k).l "p") :
    Inv (step prog s k v) := by
  t_branch hp hc

set_option maxHeartbeats 1000000 in
theorem step_104_t (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 104)
    (hc : (s.cpu k).l "pv" = 0) :
    Inv (step prog s k v) := by
  t_branch hp hc

set_option maxHeartbeats 1000000 in
theorem step_104_f (h : Inv s) {W : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 104)
    (hc : ¬ (s.cpu k).l "pv" = 0) :
    Inv (step prog s k v) := by
  t_branch hp hc

end Concurrency.Turnstile2
