-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Sem
import model.Tactics
import concurrency.adaptive_spec

/-!
# devices/tty/tty_lockF.lean

The terminal's lock and nothing else, as a flat program with one idle
pc: every CPU, forever, takes the lock by the adaptive lock's
specification (concurrency/adaptive_spec.lean; `progF_bodies`) and
gives it back. Proof only. It is tty_lockA.lean's program without the
loop's own test, written as a list of instructions and not compiled
from a statement, because of what refines it: a function that takes
the lock in a loop of its own (tty_read) comes to the acquire both
from before its first turn and from after a release, and
model/Refine.lean wants every instruction that leads to one abstract
pc to lead there from the same one. Here "holding nothing and not yet
asking" is one pc, 2, and the jump back to it, 12; a function's
return, its loop's edge and the test's dispatch all map there
(devices/tty/tty_rw.lean).

`mutex`: at most one CPU is between the compare-and-swap that took
the lock and the exchange that gives it back (`owns`). Sequentially
consistent; one thread per CPU.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Devices.Tty.LockF
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec

/-- The flat program: one idle pc. -/
def progF : List Instr :=
    [ .xchg "_" (Ref.at "current" .cpu) (.add .cpu (.lit 1)),            -- 0
      .xchg "_" (Ref.at "state" (.add .cpu (.lit 1))) (.lit 1),          -- 1
      .assign "l" (.lit 1),                                              -- 2
      .assign "me" .cpu,                                                 -- 3
      .load "self" (Ref.at "current" (.var "me")),                       -- 4
      .br .tt 11,                                                        -- 5
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),  -- 6
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 10,                  -- 7
      .jmp 11,                                                           -- 8
      .jmp 10,                                                           -- 9
      .jmp 5,                                                            -- 10
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),      -- 11
      .jmp 2 ]                                                           -- 12

/-- From the idle pc on it is the adaptive lock's specification, its
acquire and its release, instruction for instruction. -/
theorem progF_bodies :
    progF.drop 3 = compileAt (.seq absAcquire absRelease) 3 3 ++ [.jmp 2] := by decide

/-- This CPU's thread has the lock. -/
def owns (c : Cpu) : Prop := (c.pc = 7 ∧ c.l "old" = 0) ∨ c.pc = 8 ∨ c.pc = 11

structure Inv {n : Nat} (s : Sys n) : Prop where
  idc : ∀ k : Fin n, (s.cpu k).id = k.val
  cur : ∀ k : Fin n, 1 ≤ (s.cpu k).pc → s.g "current" k.val = k.val + 1
  mec : ∀ k : Fin n, (s.cpu k).pc = 4 → (s.cpu k).l "me" = k.val
  selfc : ∀ k : Fin n, 5 ≤ (s.cpu k).pc → (s.cpu k).pc ≤ 11 → (s.cpu k).l "self" = k.val + 1
  lc : ∀ k : Fin n, 3 ≤ (s.cpu k).pc → (s.cpu k).pc ≤ 11 → (s.cpu k).l "l" = 1
  own : ∀ k : Fin n, owns (s.cpu k) → s.g "owner" 1 = k.val + 1

variable {n : Nat}

theorem owns_unique {s : Sys n} (h : Inv s) {j k : Fin n} (hj : owns (s.cpu j))
    (hk : owns (s.cpu k)) : j = k := by
  have := h.own j hj; have := h.own k hk; exact Fin.ext (by omega)

/-- A step that changes one CPU, and memory as the hypotheses say. -/
theorem Inv.upd {s : Sys n} (h : Inv s) (k : Fin n) (g' : Store) (c' : Cpu)
    (hid : c'.id = k.val)
    (hcur : ∀ j : Fin n, 1 ≤ (upd s.cpu k c' j).pc → g' "current" j.val = j.val + 1)
    (hme : c'.pc = 4 → c'.l "me" = k.val)
    (hself : 5 ≤ c'.pc → c'.pc ≤ 11 → c'.l "self" = k.val + 1)
    (hl : 3 ≤ c'.pc → c'.pc ≤ 11 → c'.l "l" = 1)
    (hown : owns c' → g' "owner" 1 = k.val + 1)
    (hoth : ∀ j : Fin n, j ≠ k → owns (s.cpu j) → g' "owner" 1 = s.g "owner" 1) :
    Inv { s with g := g', cpu := upd s.cpu k c' } := by
  constructor
  · intro j; by_cases hj : j = k
    · subst hj; simpa [upd_apply] using hid
    · simpa [upd_apply, hj] using h.idc j
  · exact hcur
  · intro j; by_cases hj : j = k
    · subst hj; simpa [upd_apply] using hme
    · simpa [upd_apply, hj] using h.mec j
  · intro j; by_cases hj : j = k
    · subst hj; simpa [upd_apply] using hself
    · simpa [upd_apply, hj] using h.selfc j
  · intro j; by_cases hj : j = k
    · subst hj; simpa [upd_apply] using hl
    · simpa [upd_apply, hj] using h.lc j
  · intro j; by_cases hj : j = k
    · subst hj; intro ho; simp only [upd_apply, ite_true] at ho; exact hown ho
    · intro ho; simp only [upd_apply, hj, ite_false] at ho
      show g' "owner" 1 = _; rw [hoth j hj ho]; exact h.own j ho

theorem cur_keep {s : Sys n} (h : Inv s) {k : Fin n} {g' : Store} {c' : Cpu}
    (hc : ∀ i, g' "current" i = s.g "current" i) (hk : 1 ≤ c'.pc → 1 ≤ (s.cpu k).pc) :
    ∀ j : Fin n, 1 ≤ (upd s.cpu k c' j).pc → g' "current" j.val = j.val + 1 := by
  intro j; by_cases hj : j = k
  · subst hj; intro h1; simp [upd_apply] at h1; rw [hc]; exact h.cur j (hk h1)
  · intro h1; simp only [upd_apply, hj, ite_false] at h1; rw [hc]; exact h.cur j h1

theorem inv_init (n : Nat) : Inv (init n) := by
  constructor <;> intro k <;> simp [init, owns]

macro "at_step " hp:ident : tactic =>
  `(tactic| simp only [step, $hp:ident, progF, List.getElem?_cons_succ, List.getElem?_cons_zero,
      execInstr, Expr.eval, Cond.eval, Ref.eval_at, Ref.at_name, Ref.at, Ref.eval])

theorem inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step progF s k v) := by
  have hid := h.idc k
  have hcases : (s.cpu k).pc = 0 ∨ (s.cpu k).pc = 1 ∨ (s.cpu k).pc = 2 ∨
      (s.cpu k).pc = 3 ∨ (s.cpu k).pc = 4 ∨ (s.cpu k).pc = 5 ∨ (s.cpu k).pc = 6 ∨
      (s.cpu k).pc = 7 ∨ (s.cpu k).pc = 8 ∨ (s.cpu k).pc = 9 ∨ (s.cpu k).pc = 10 ∨
      (s.cpu k).pc = 11 ∨ (s.cpu k).pc = 12 ∨ 13 ≤ (s.cpu k).pc := by omega
  rcases hcases with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
  · at_step hp
    refine Inv.upd h k _ _ hid ?_ ?_ ?_ ?_ ?_ ?_
    · intro j; by_cases hj : j = k
      · subst hj; intro _; simp [Store.set_def, hid]
      · intro h1; simp only [upd_apply, hj, ite_false] at h1
        have hne : j.val ≠ k.val := fun e => hj (Fin.ext e)
        simp [Store.set_def, hid, hne]; exact h.cur j h1
    all_goals simp [owns, Store.set_def]
  · at_step hp
    refine Inv.upd h k _ _ hid (cur_keep h (fun i => by simp [Store.set_def]) (by simp [hp]))
      ?_ ?_ ?_ ?_ ?_ <;> simp [owns, Store.set_def]
  · at_step hp
    refine Inv.upd h k _ _ hid (cur_keep h (fun _ => rfl) (by simp [hp])) ?_ ?_ ?_ ?_ ?_ <;>
      simp [owns, upd_apply]
  · at_step hp
    have hl := h.lc k (by omega) (by omega)
    refine Inv.upd h k _ _ hid (cur_keep h (fun _ => rfl) (by simp [hp])) ?_ ?_ ?_ ?_ ?_ <;>
      simp [owns, upd_apply, hl, hid]
  · at_step hp
    have hl := h.lc k (by omega) (by omega)
    have hme := h.mec k hp
    have hcur := h.cur k (by omega)
    refine Inv.upd h k _ _ hid (cur_keep h (fun _ => rfl) (by simp [hp])) ?_ ?_ ?_ ?_ ?_ <;>
      simp [owns, upd_apply, hl, hme, hcur]
  · at_step hp
    have hl := h.lc k (by omega) (by omega)
    have hsf := h.selfc k (by omega) (by omega)
    refine Inv.upd h k _ _ hid (cur_keep h (fun _ => rfl) (by simp [hp])) ?_ ?_ ?_ ?_ ?_ <;>
      simp [owns, upd_apply, hl, hsf]
  · -- 6: the compare-and-swap
    have hl := h.lc k (by omega) (by omega)
    have hsf := h.selfc k (by omega) (by omega)
    at_step hp
    simp only [hl, hsf]
    by_cases ho : s.g "owner" 1 = 0
    · have hnone : ∀ j : Fin n, ¬ owns (s.cpu j) := fun j hj => by
        have := h.own j hj; omega
      simp only [ho, ite_true]
      refine Inv.upd h k _ _ hid (cur_keep h (fun i => by simp [Store.set_def]) (by simp [hp]))
        ?_ ?_ ?_ ?_ ?_
      · simp
      · simp [upd_apply, hsf]
      · simp [upd_apply, hl]
      · intro _; simp [Store.set_def]
      · intro j _ hj; exact absurd hj (hnone j)
    · simp only [ho, ite_false]
      refine Inv.upd h k _ _ hid (cur_keep h (fun _ => rfl) (by simp [hp])) ?_ ?_ ?_ ?_ ?_ <;>
        simp [owns, upd_apply, hl, hsf, ho]
  · -- 7: did it take the lock?
    have hl := h.lc k (by omega) (by omega)
    have hsf := h.selfc k (by omega) (by omega)
    at_step hp
    by_cases hold : (s.cpu k).l "old" = 0
    · have hown := h.own k (Or.inl ⟨hp, hold⟩)
      simp only [hold, beq_self_eq_true, ite_true]
      refine Inv.upd h k _ _ hid (cur_keep h (fun _ => rfl) (by simp [hp])) ?_ ?_ ?_ ?_ ?_ <;>
        simp [owns, hl, hsf, hown]
    · have hne : ((s.cpu k).l "old" == 0) = false := by simpa using hold
      simp only [hne]
      refine Inv.upd h k _ _ hid (cur_keep h (fun _ => rfl) (by simp [hp])) ?_ ?_ ?_ ?_ ?_ <;>
        simp [owns, hl, hsf]
  · -- 8: the return
    have hl := h.lc k (by omega) (by omega)
    have hsf := h.selfc k (by omega) (by omega)
    have hown := h.own k (Or.inr (Or.inl hp))
    at_step hp
    refine Inv.upd h k _ _ hid (cur_keep h (fun _ => rfl) (by simp [hp])) ?_ ?_ ?_ ?_ ?_ <;>
      simp [owns, hl, hsf, hown]
  · have hl := h.lc k (by omega) (by omega)
    have hsf := h.selfc k (by omega) (by omega)
    at_step hp
    refine Inv.upd h k _ _ hid (cur_keep h (fun _ => rfl) (by simp [hp])) ?_ ?_ ?_ ?_ ?_ <;>
      simp [owns, hl, hsf]
  · have hl := h.lc k (by omega) (by omega)
    have hsf := h.selfc k (by omega) (by omega)
    at_step hp
    refine Inv.upd h k _ _ hid (cur_keep h (fun _ => rfl) (by simp [hp])) ?_ ?_ ?_ ?_ ?_ <;>
      simp [owns, hl, hsf]
  · -- 11: the release
    have hl := h.lc k (by omega) (by omega)
    have hko : owns (s.cpu k) := Or.inr (Or.inr hp)
    at_step hp
    simp only [hl]
    refine Inv.upd h k _ _ hid (cur_keep h (fun i => by simp [Store.set_def]) (by simp [hp]))
      ?_ ?_ ?_ ?_ ?_
    · simp
    · simp
    · simp
    · simp [owns]
    · intro j hj ho; exact absurd (owns_unique h ho hko) hj
  · at_step hp
    refine Inv.upd h k _ _ hid (cur_keep h (fun _ => rfl) (by simp [hp])) ?_ ?_ ?_ ?_ ?_ <;>
      simp [owns]
  · have hnone : progF[(s.cpu k).pc]? = none :=
      List.getElem?_eq_none (by simpa [progF] using hp)
    simp only [step, hnone]; exact h

theorem reach_inv {s : Sys n} (h : Reach progF (init n) s) : Inv s :=
  Reach.inv (inv_init n) (fun s k v hs => inv_step s k v hs) h

/-- At most one CPU has the lock. -/
theorem mutex {s : Sys n} (h : Reach progF (init n) s) {j k : Fin n} (hj : owns (s.cpu j))
    (hk : owns (s.cpu k)) : j = k :=
  owns_unique (reach_inv h) hj hk

/-- info: 'Devices.Tty.LockF.mutex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mutex

end Devices.Tty.LockF
