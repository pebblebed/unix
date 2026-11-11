-- Copyright 2026 Pebblebed Management Company, LLC.
import time.callout_inv

/-!
# time/callout_step.lean

The callouts' step theorem, begun: the frame lemma for an
instruction that writes no memory (`Inv.local`). The per-instruction
cases are owed (PLAN.md, "In flight").
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Time.Callout
open Model

variable {n : Nat} {s : Sys n}

/-- A step that writes no memory and changes CPU `k` alone: the
invariant stands if the new CPU has its own facts and no new role but
those it already had. -/
theorem Inv.local {Q : Nat → List Nat} (h : Inv s Q) (k : Fin n) (c' : Cpu)
    (hid : c'.id = (s.cpu k).id)
    (hcpu : CpuOK s.g Q c')
    (hlk : LockCpu (s.g "cl_owner" (lq c')) (s.g "cl_next" (lq c')) c')
    (hhold : holding c' → holding (s.cpu k) ∧ c'.l "tk" = (s.cpu k).l "tk" ∧ lq c' = lq (s.cpu k))
    (hpop : ∀ x, popped c' x → popped (s.cpu k) x)
    (hoff : ∀ x, offWin (s.cpu k) x → offWin c' x)
    (hact : ∀ x, acting c' x ↔ acting (s.cpu k) x)
    (hset : ∀ x, setting c' x → c'.pc ≤ 75 → setting (s.cpu k) x ∧ (s.cpu k).pc ≤ 75)
    (hcan : ∀ x, cancelling c' x → cancelDone c' →
      (cancelling (s.cpu k) x ∧ cancelDone (s.cpu k)) ∨
      (s.g "armed" x = 0 ∧ ∀ j, ¬ popped (s.cpu j) x)) :
    Inv ({ s with cpu := upd s.cpu k c' } : Sys n) Q := by
  have hpop' : ∀ j x, popped (upd s.cpu k c' j) x → popped (s.cpu j) x := by
    intro j x hj
    by_cases hjk : j = k
    · subst hjk; simp only [upd_same] at hj; exact hpop x hj
    · simpa [upd_ne _ _ _ _ hjk] using hj
  have hact' : ∀ j x, acting (upd s.cpu k c' j) x ↔ acting (s.cpu j) x := by
    intro j x
    by_cases hjk : j = k
    · subst hjk; simp only [upd_same]; exact hact x
    · simp [upd_ne _ _ _ _ hjk]
  refine
    { ids := fun c => ?_, lock := ?_, cpu := fun c => ?_, chain := h.chain, nodup := h.nodup,
      sorted := h.sorted, mem := h.mem, armedOn := fun x hx => ?_, armed01 := h.armed01,
      claim := fun x => ?_, claimU := fun a b x ha hb => ?_, cown := h.cown,
      free := fun x hx => ?_, setFresh := fun j x hj hp => ?_, cancDone := fun j x hj hd => ?_ }
  · show (upd s.cpu k c' c).id = c.val
    by_cases hck : c = k
    · subst hck; simp only [upd_same]; rw [hid]; exact h.ids c
    · simp only [upd_ne _ _ _ _ hck]; exact h.ids c
  · exact h.lock.local k c' s.g (fun _ => rfl) (fun _ => rfl) hlk hhold
  · show CpuOK s.g Q (upd s.cpu k c' c)
    by_cases hck : c = k
    · subst hck; simp only [upd_same]; exact hcpu
    · simp only [upd_ne _ _ _ _ hck]; exact h.cpu c
  · rcases h.armedOn x hx with hq | ⟨j, hj⟩
    · exact Or.inl hq
    · refine Or.inr ⟨j, ?_⟩
      show offWin (upd s.cpu k c' j) x
      by_cases hjk : j = k
      · subst hjk; simp only [upd_same]; exact hoff x hj
      · simpa [upd_ne _ _ _ _ hjk] using hj
  · show s.g "cown" x = 2 ↔ ∃ j, acting (upd s.cpu k c' j) x
    rw [h.claim x]
    exact ⟨fun ⟨j, hj⟩ => ⟨j, (hact' j x).2 hj⟩, fun ⟨j, hj⟩ => ⟨j, (hact' j x).1 hj⟩⟩
  · exact h.claimU a b x ((hact' a x).1 ha) ((hact' b x).1 hb)
  · exact ⟨(h.free x hx).1, fun j hj => (h.free x hx).2 j (hpop' j x hj)⟩
  · have hj' : setting (upd s.cpu k c' j) x := hj
    have hp' : (upd s.cpu k c' j).pc ≤ 75 := hp
    by_cases hjk : j = k
    · subst hjk; simp only [upd_same] at hj' hp'
      obtain ⟨h1, h2⟩ := hset x hj' hp'
      exact ⟨(h.setFresh j x h1 h2).1, fun i hi => (h.setFresh j x h1 h2).2 i (hpop' i x hi)⟩
    · simp only [upd_ne _ _ _ _ hjk] at hj' hp'
      exact ⟨(h.setFresh j x hj' hp').1, fun i hi => (h.setFresh j x hj' hp').2 i (hpop' i x hi)⟩
  · have hj' : cancelling (upd s.cpu k c' j) x := hj
    have hd' : cancelDone (upd s.cpu k c' j) := hd
    by_cases hjk : j = k
    · subst hjk; simp only [upd_same] at hj' hd'
      rcases hcan x hj' hd' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨(h.cancDone j x h1 h2).1, fun i hi => (h.cancDone j x h1 h2).2 i (hpop' i x hi)⟩
      · exact ⟨h1, fun i hi => h2 i (hpop' i x hi)⟩
    · simp only [upd_ne _ _ _ _ hjk] at hj' hd'
      exact ⟨(h.cancDone j x hj' hd').1, fun i hi => (h.cancDone j x hj' hd').2 i (hpop' i x hi)⟩

end Time.Callout
