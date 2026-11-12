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
set_option maxRecDepth 2000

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
                    chain, NLOCKS, NCHAIN, NPRIO, BLOCKED, WAKING, RUNNING] at * <;>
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

end Concurrency.Turnstile2
