-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lend_walk_inv

/-!
# concurrency/lend_walk_step.lean

The walk's invariant, proved as far as it goes. A CHECKPOINT
(HACKING.md): `inv_init`, the invariant of lend_walk_inv.lean at the
initial state, and `Chains.keep`, the chain locks across a step
that gains its CPU no role. Owed: the three steps that do (a ticket
drawn, a chain entered, a chain served), `inv_step` (187
instructions) and, from it, LockOrder, TwoChains and HopBound of
every reachable state.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Concurrency.LendWalk
open Model

variable {n : Nat} {s : Sys n}

theorem not_holds_init (c : Fin n) (b : Nat) : ¬ Holds ((init n).cpu c) b := by
  simp [Holds, outer, rel, hopNew, hopOld, init]

theorem inv_init (hn : n ≤ NTHREADS) : Inv (init n) where
  ids := fun _ => rfl
  small := hn
  cpu := fun c => by
    constructor <;> simp [init, pushing, blocking]
  chains := {
    le := fun _ => Nat.le_refl _
    one := fun c _ b h => absurd h (not_holds_init c b)
    held := fun c b h => absurd h (not_holds_init c b)
    tk := fun c h => by simp [waiting, init] at h
    tkU := fun c _ _ h => by simp [waiting, init] at h
    tkNot := fun c _ b h => absurd h (not_holds_init c b)
    sv := fun c h => by simp [freshSv, init] at h }
  pinned := fun c h => by simp [pinning, init] at h
  onDead := fun _ _ => rfl
  ownerRange := fun _ => Nat.zero_le _

/-! ## The chain locks across a step -/

/-- A step of CPU `k` that writes neither word of any chain lock and
gains `k` no role: what it holds, waits for or has freshly read after
the step it did before, with the same ticket. -/
theorem Chains.keep (h : Chains s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hw : ∀ b, g' "lk_owner" b = s.g "lk_owner" b ∧ g' "lk_next" b = s.g "lk_next" b)
    (hH : ∀ b, Holds c' b → Holds (s.cpu k) b)
    (hW : waiting c' → waiting (s.cpu k) ∧ c'.l "ch" = (s.cpu k).l "ch" ∧
      c'.l "tk" = (s.cpu k).l "tk")
    (hF : freshSv c' → freshSv (s.cpu k) ∧ c'.l "ch" = (s.cpu k).l "ch" ∧
      c'.l "sv" = (s.cpu k).l "sv") :
    Chains { g := g', cpu := upd s.cpu k c', ctx := s.ctx } := by
  have HH : ∀ c b, Holds (upd s.cpu k c' c) b → Holds (s.cpu c) b := fun c b hb => by
    by_cases e : c = k
    · subst e; rw [upd_same] at hb; exact hH b hb
    · rw [upd_ne _ _ _ _ e] at hb; exact hb
  have WW : ∀ c, waiting (upd s.cpu k c' c) → waiting (s.cpu c) ∧
      (upd s.cpu k c' c).l "ch" = (s.cpu c).l "ch" ∧
      (upd s.cpu k c' c).l "tk" = (s.cpu c).l "tk" := fun c hc => by
    by_cases e : c = k
    · subst e; rw [upd_same] at hc ⊢; exact hW hc
    · rw [upd_ne _ _ _ _ e] at hc ⊢; exact ⟨hc, rfl, rfl⟩
  refine { le := ?_, one := ?_, held := ?_, tk := ?_, tkU := ?_, tkNot := ?_, sv := ?_ }
  · intro b
    show g' "lk_owner" b ≤ g' "lk_next" b
    rw [(hw b).1, (hw b).2]; exact h.le b
  · intro c c2 b h1 h2
    exact h.one c c2 b (HH c b h1) (HH c2 b h2)
  · intro c b h1
    show g' "lk_owner" b < g' "lk_next" b
    rw [(hw b).1, (hw b).2]; exact h.held c b (HH c b h1)
  · intro c hc
    obtain ⟨a1, a2, a3⟩ := WW c hc
    show g' "lk_owner" ((upd s.cpu k c' c).l "ch") ≤ (upd s.cpu k c' c).l "tk" ∧
      (upd s.cpu k c' c).l "tk" < g' "lk_next" ((upd s.cpu k c' c).l "ch")
    rw [a2, a3, (hw _).1, (hw _).2]; exact h.tk c a1
  · intro c c2 hne h1 h2 e
    obtain ⟨a1, a2, a3⟩ := WW c h1
    obtain ⟨b1, b2, b3⟩ := WW c2 h2
    show (upd s.cpu k c' c).l "tk" ≠ (upd s.cpu k c' c2).l "tk"
    rw [a3, b3]
    exact h.tkU c c2 hne a1 b1 (by
      have e' : (upd s.cpu k c' c).l "ch" = (upd s.cpu k c' c2).l "ch" := e
      rw [a2, b2] at e'; exact e')
  · intro c c2 b h1 h2 e
    obtain ⟨b1, b2, b3⟩ := WW c2 h2
    show (upd s.cpu k c' c2).l "tk" ≠ g' "lk_owner" b
    rw [b3, (hw b).1]
    exact h.tkNot c c2 b (HH c b h1) b1 (by
      have e' : (upd s.cpu k c' c2).l "ch" = b := e
      rw [b2] at e'; exact e')
  · intro c hc
    replace hc : freshSv (upd s.cpu k c' c) := hc
    show (upd s.cpu k c' c).l "sv" ≤ g' "lk_owner" ((upd s.cpu k c' c).l "ch")
    by_cases e : c = k
    · subst e
      rw [upd_same] at hc ⊢
      obtain ⟨a1, a2, a3⟩ := hF hc
      rw [a2, a3, (hw _).1]; exact h.sv c a1
    · rw [upd_ne _ _ _ _ e] at hc ⊢
      rw [(hw _).1]; exact h.sv c hc

end Concurrency.LendWalk
