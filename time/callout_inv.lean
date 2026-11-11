-- Copyright 2026 Pebblebed Management Company, LLC.
import time.callout

/-!
# time/callout_inv.lean

The callouts' invariant (time/callout.lean has the program): the
lock's tickets, each CPU's facts by pc, and the shared clauses. The
step theorem is owed (PLAN.md, "In flight").
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Time.Callout
open Model

variable {n : Nat} {s : Sys n}

/-! ## The lock -/

/-- The lock a CPU is at: the arming CPU's in a cancel, its own
elsewhere. -/
def lq (c : Cpu) : Nat := if 102 ≤ c.pc ∧ c.pc ≤ 132 then c.l "cc" else c.l "me"

/-- Holds a ticket: from the fetch-add to the release. -/
def holding (c : Cpu) : Prop :=
  (24 ≤ c.pc ∧ c.pc ≤ 45) ∨ (60 ≤ c.pc ∧ c.pc ≤ 92) ∨ (105 ≤ c.pc ∧ c.pc ≤ 130)
/-- The owner word was just read. -/
def freshSv (c : Cpu) : Prop :=
  c.pc = 25 ∨ c.pc = 28 ∨ c.pc = 61 ∨ c.pc = 64 ∨ c.pc = 106 ∨ c.pc = 109
/-- Inside the lock section. -/
def inCrit (c : Cpu) : Prop :=
  (29 ≤ c.pc ∧ c.pc ≤ 45) ∨ (65 ≤ c.pc ∧ c.pc ≤ 92) ∨ (110 ≤ c.pc ∧ c.pc ≤ 130)

theorem holding_of_inCrit {c : Cpu} (h : inCrit c) : holding c := by
  unfold inCrit holding at *; omega
theorem holding_of_freshSv {c : Cpu} (h : freshSv c) : holding c := by
  unfold freshSv holding at *; omega

/-- One CPU's ticket, against its lock's two words. -/
def LockCpu (owner next : Nat) (c : Cpu) : Prop :=
  (holding c → owner ≤ c.l "tk" ∧ c.l "tk" < next) ∧
  (freshSv c → c.l "sv" ≤ owner) ∧
  (inCrit c → c.l "tk" = owner)

def LockInv (s : Sys n) : Prop :=
  (∀ q, s.g "cl_owner" q ≤ s.g "cl_next" q) ∧
  (∀ c, LockCpu (s.g "cl_owner" (lq (s.cpu c))) (s.g "cl_next" (lq (s.cpu c))) (s.cpu c)) ∧
  (∀ c c', c ≠ c' → holding (s.cpu c) → holding (s.cpu c') →
     lq (s.cpu c) = lq (s.cpu c') → (s.cpu c).l "tk" ≠ (s.cpu c').l "tk")

/-- Mutual exclusion per lock. -/
theorem LockInv.mutex (h : LockInv s) (c c' : Fin n)
    (hc : inCrit (s.cpu c)) (hc' : inCrit (s.cpu c'))
    (hq : lq (s.cpu c) = lq (s.cpu c')) : c = c' := by
  by_cases hne : c = c'
  · exact hne
  · have h1 := (h.2.1 c).2.2 hc
    have h2 := (h.2.1 c').2.2 hc'
    have := h.2.2 c c' hne (holding_of_inCrit hc) (holding_of_inCrit hc') hq
    rw [hq] at h1
    exact absurd (h1.trans h2.symm) this

theorem LockCpu.next_succ {owner next : Nat} {c : Cpu} (h : LockCpu owner next c) :
    LockCpu owner (next + 1) c := by
  obtain ⟨hH, hF, hC⟩ := h
  refine ⟨fun hh => ?_, hF, hC⟩
  have := hH hh; omega

theorem LockCpu.owner_succ {owner next : Nat} {c : Cpu} (h : LockCpu owner next c)
    (hne : holding c → c.l "tk" ≠ owner) : LockCpu (owner + 1) next c := by
  obtain ⟨hH, hF, hC⟩ := h
  refine ⟨fun hh => ?_, fun hf => ?_, fun hc => ?_⟩
  · have := hH hh; have := hne hh; omega
  · have := hF hf; omega
  · have := hC hc; have := hne (holding_of_inCrit hc); omega

/-- The lock invariant survives a step that leaves the lock words alone
and keeps `k`'s ticket, if any. -/
theorem LockInv.local (h : LockInv s) (k : Fin n) (c' : Cpu) (g' : Store)
    (ho : ∀ q, g' "cl_owner" q = s.g "cl_owner" q) (hn : ∀ q, g' "cl_next" q = s.g "cl_next" q)
    (hlk : LockCpu (s.g "cl_owner" (lq c')) (s.g "cl_next" (lq c')) c')
    (hhold : holding c' → holding (s.cpu k) ∧ c'.l "tk" = (s.cpu k).l "tk" ∧ lq c' = lq (s.cpu k)) :
    LockInv ({ s with g := g', cpu := upd s.cpu k c' } : Sys n) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun q => ?_, fun c => ?_, fun c c'' hne hc hc'' hq => ?_⟩
  · show g' "cl_owner" q ≤ g' "cl_next" q
    rw [ho, hn]; exact h1 q
  · show LockCpu (g' "cl_owner" _) (g' "cl_next" _) _
    rw [ho, hn]
    by_cases hck : c = k
    · subst hck; simp only [upd_same]; exact hlk
    · simp only [upd_ne _ _ _ _ hck]; exact h2 c
  · by_cases hck : c = k <;> by_cases hck' : c'' = k
    · exact absurd (hck.trans hck'.symm) hne
    · subst hck; simp only [upd_same, upd_ne _ _ _ _ hck'] at hc hc'' hq ⊢
      obtain ⟨hk, htk, hqq⟩ := hhold hc
      rw [htk]; exact h3 _ c'' hne hk hc'' (hqq ▸ hq)
    · subst hck'; simp only [upd_same, upd_ne _ _ _ _ hck] at hc hc'' hq ⊢
      obtain ⟨hk, htk, hqq⟩ := hhold hc''
      rw [htk]; exact h3 c _ hne hc hk (hqq ▸ hq)
    · simp only [upd_ne _ _ _ _ hck, upd_ne _ _ _ _ hck'] at hc hc'' hq ⊢
      exact h3 c c'' hne hc hc'' hq

/-- Taking a ticket: `k` gets `cl_next[q]`, which no holder of `q` has. -/
theorem LockInv.take (h : LockInv s) (k : Fin n) (c' : Cpu) (q : Nat)
    (hq' : lq c' = q) (hnf : ¬ freshSv c') (hnc : ¬ inCrit c') (htk : c'.l "tk" = s.g "cl_next" q) :
    LockInv ({ s with g := s.g.set "cl_next" q (s.g "cl_next" q + 1),
                      cpu := upd s.cpu k c' } : Sys n) := by
  subst hq'
  obtain ⟨l1, l2, l3⟩ := h
  refine ⟨fun q => ?_, fun c => ?_, fun c c'' hne hc hc'' hq => ?_⟩
  · simp only [Store.set_def]
    by_cases hq : q = lq c'
    · subst hq; simp; have := l1 (lq c'); omega
    · simp [hq]; exact l1 q
  · by_cases hck : c = k
    · subst hck; simp only [upd_same]
      have := l1 (lq c')
      refine ⟨fun _ => ?_, fun hf => absurd hf hnf, fun hc => absurd hc hnc⟩
      simp [Store.set_def, htk]; omega
    · simp only [upd_ne _ _ _ _ hck]
      have := l2 c
      by_cases hq : lq (s.cpu c) = lq c'
      · simp [Store.set_def, hq]; rw [hq] at this; exact this.next_succ
      · simp [Store.set_def, hq]; exact this
  · by_cases hck : c = k <;> by_cases hck' : c'' = k
    · exact absurd (hck.trans hck'.symm) hne
    · subst hck; simp only [upd_same, upd_ne _ _ _ _ hck'] at hc hc'' hq ⊢
      have := ((l2 c'').1 hc'').2; rw [← hq] at this; rw [htk]; omega
    · subst hck'; simp only [upd_same, upd_ne _ _ _ _ hck] at hc hc'' hq ⊢
      have := ((l2 c).1 hc).2; rw [hq] at this; rw [htk]; omega
    · simp only [upd_ne _ _ _ _ hck, upd_ne _ _ _ _ hck'] at hc hc'' hq ⊢
      exact l3 c c'' hne hc hc'' hq

/-- Serving the next ticket: `k` held `cl_owner[q]`; every other
holder's ticket is above it. -/
theorem LockInv.serve (h : LockInv s) (k : Fin n) (c' : Cpu) (q : Nat)
    (hq' : lq (s.cpu k) = q) (hc : inCrit (s.cpu k)) (hnh : ¬ holding c') :
    LockInv ({ s with g := s.g.set "cl_owner" q (s.g "cl_owner" q + 1),
                      cpu := upd s.cpu k c' } : Sys n) := by
  subst hq'
  obtain ⟨l1, l2, l3⟩ := h
  have hkh := holding_of_inCrit hc
  have hkc : (s.cpu k).l "tk" = s.g "cl_owner" (lq (s.cpu k)) := (l2 k).2.2 hc
  have hkn : (s.cpu k).l "tk" < s.g "cl_next" (lq (s.cpu k)) := ((l2 k).1 hkh).2
  refine ⟨fun q => ?_, fun c => ?_, fun c c'' hne hc1 hc2 hq => ?_⟩
  · simp only [Store.set_def]
    by_cases hq : q = lq (s.cpu k)
    · subst hq; simp; omega
    · simp [hq]; exact l1 q
  · by_cases hck : c = k
    · subst hck; simp only [upd_same]
      exact ⟨fun hh => absurd hh hnh, fun hf => absurd (holding_of_freshSv hf) hnh,
        fun hc => absurd (holding_of_inCrit hc) hnh⟩
    · simp only [upd_ne _ _ _ _ hck]
      have := l2 c
      by_cases hq : lq (s.cpu c) = lq (s.cpu k)
      · simp [Store.set_def, hq]; rw [hq] at this
        apply this.owner_succ
        intro hh heq
        exact l3 c k hck hh hkh hq (heq.trans hkc.symm)
      · simp [Store.set_def, hq]; exact this
  · by_cases hck : c = k <;> by_cases hck' : c'' = k
    · exact absurd (hck.trans hck'.symm) hne
    · subst hck; simp only [upd_same] at hc1; exact absurd hc1 hnh
    · subst hck'; simp only [upd_same] at hc2; exact absurd hc2 hnh
    · simp only [upd_ne _ _ _ _ hck, upd_ne _ _ _ _ hck'] at hc1 hc2 hq ⊢
      exact l3 c c'' hne hc1 hc2 hq

end Time.Callout
