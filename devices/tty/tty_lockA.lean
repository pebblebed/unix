-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Sem
import model.Tactics
import concurrency.adaptive_spec

/-!
# devices/tty/tty_lockA.lean

The terminal's lock and nothing else: every CPU, forever, takes the
lock by the adaptive lock's specification
(concurrency/adaptive_spec.lean) and gives it back. Proof only. It is
the abstract program the terminal's emitted functions refine
(devices/tty/tty_io.lean; model/Refine.lean): whatever a function does
between the two calls is, to the lock, a stutter, so mutual exclusion
is proved here once, over fourteen instructions, for all of them.

`mutex`: at most one CPU is between the compare-and-swap that took
the lock and the exchange that gives it back (`owns`). Sequentially
consistent; one thread per CPU.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Devices.Tty.LockA
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec

def client (acq rel : Stmt) : Stmt :=
  .seq initCpu
    (.«while» .tt
      (.seq (.assign "l" (.lit 1))
      (.seq (.call "adaptive_acquire(&t->lock)" acq)
            (.call "adaptive_release(&t->lock)" rel))))

def progL : List Instr := compile (client absAcquire absRelease) 0

theorem progL_eq : progL =
    [ .xchg "_" (Ref.at "current" .cpu) (.add .cpu (.lit 1)),            -- 0
      .xchg "_" (Ref.at "state" (.add .cpu (.lit 1))) (.lit 1),          -- 1
      .br .tt 14,                                                        -- 2
      .assign "l" (.lit 1),                                              -- 3
      .assign "me" .cpu,                                                 -- 4
      .load "self" (Ref.at "current" (.var "me")),                       -- 5
      .br .tt 12,                                                        -- 6
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),  -- 7
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 11,                  -- 8
      .jmp 12,                                                           -- 9
      .jmp 11,                                                           -- 10
      .jmp 6,                                                            -- 11
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),      -- 12
      .jmp 2 ] := by decide                                              -- 13

/-- This CPU's thread has the lock. -/
def owns (c : Cpu) : Prop := (c.pc = 8 ∧ c.l "old" = 0) ∨ c.pc = 9 ∨ c.pc = 12

structure Inv {n : Nat} (s : Sys n) : Prop where
  idc : ∀ k : Fin n, (s.cpu k).id = k.val
  cur : ∀ k : Fin n, 1 ≤ (s.cpu k).pc → s.g "current" k.val = k.val + 1
  mec : ∀ k : Fin n, (s.cpu k).pc = 5 → (s.cpu k).l "me" = k.val
  selfc : ∀ k : Fin n, 6 ≤ (s.cpu k).pc → (s.cpu k).pc ≤ 12 → (s.cpu k).l "self" = k.val + 1
  lc : ∀ k : Fin n, 4 ≤ (s.cpu k).pc → (s.cpu k).pc ≤ 12 → (s.cpu k).l "l" = 1
  own : ∀ k : Fin n, owns (s.cpu k) → s.g "owner" 1 = k.val + 1

variable {n : Nat}

theorem owns_unique {s : Sys n} (h : Inv s) {j k : Fin n} (hj : owns (s.cpu j))
    (hk : owns (s.cpu k)) : j = k := by
  have := h.own j hj; have := h.own k hk; exact Fin.ext (by omega)

/-- A step that changes one CPU, and memory as the hypotheses say. -/
theorem Inv.upd {s : Sys n} (h : Inv s) (k : Fin n) (g' : Store) (c' : Cpu)
    (hid : c'.id = k.val)
    (hcur : ∀ j : Fin n, 1 ≤ (upd s.cpu k c' j).pc → g' "current" j.val = j.val + 1)
    (hme : c'.pc = 5 → c'.l "me" = k.val)
    (hself : 6 ≤ c'.pc → c'.pc ≤ 12 → c'.l "self" = k.val + 1)
    (hl : 4 ≤ c'.pc → c'.pc ≤ 12 → c'.l "l" = 1)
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
  `(tactic| simp only [step, $hp:ident, progL_eq, List.getElem?_cons_succ, List.getElem?_cons_zero,
      execInstr, Expr.eval, Cond.eval, Ref.eval_at, Ref.at_name, Ref.at, Ref.eval])

theorem inv_step (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step progL s k v) := by
  have hid := h.idc k
  have hcases : (s.cpu k).pc = 0 ∨ (s.cpu k).pc = 1 ∨ (s.cpu k).pc = 2 ∨ (s.cpu k).pc = 3 ∨
      (s.cpu k).pc = 4 ∨ (s.cpu k).pc = 5 ∨ (s.cpu k).pc = 6 ∨ (s.cpu k).pc = 7 ∨
      (s.cpu k).pc = 8 ∨ (s.cpu k).pc = 9 ∨ (s.cpu k).pc = 10 ∨ (s.cpu k).pc = 11 ∨
      (s.cpu k).pc = 12 ∨ (s.cpu k).pc = 13 ∨ 14 ≤ (s.cpu k).pc := by omega
  rcases hcases with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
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
      simp [owns]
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
  · -- 7: the compare-and-swap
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
  · -- 8: did it take the lock?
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
  · -- 9: the return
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
  · -- 12: the release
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
  · have hnone : progL[(s.cpu k).pc]? = none :=
      List.getElem?_eq_none (by rw [progL_eq]; simpa using hp)
    simp only [step, hnone]; exact h

theorem reach_inv {s : Sys n} (h : Reach progL (init n) s) : Inv s :=
  Reach.inv (inv_init n) (fun s k v hs => inv_step s k v hs) h

/-- At most one CPU has the lock. -/
theorem mutex {s : Sys n} (h : Reach progL (init n) s) {j k : Fin n} (hj : owns (s.cpu j))
    (hk : owns (s.cpu k)) : j = k :=
  owns_unique (reach_inv h) hj hk

/-- info: 'Devices.Tty.LockA.mutex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mutex

end Devices.Tty.LockA
