-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lend_walk_inv

/-!
# concurrency/lend_walk_step.lean

The walk's invariant, proved as far as it goes. A CHECKPOINT
(HACKING.md): `inv_init`, the invariant of lend_walk_inv.lean at the
initial state, and the chain locks' clauses across the four kinds of
step: one that gains its CPU no role (`Chains.keep`), a ticket drawn
(`Chains.draw`), a chain entered (`Chains.enter`: nobody holds it,
since a holder's presence keeps every waiter's ticket off the owner
word) and a chain served (`Chains.serve`); the assembly of a step
from its parts (`Inv.mk'`), the pinned owners across a step that
writes no owner word (`ownerPinned.keep`) and another CPU's clauses
across a write that is not its business (`CpuOK.frame`); a step
that writes no memory (`Inv.local`) and the branch that enters a
chain (`Inv.enter`), with the closers the per-instruction proof
uses; a write the invariant does not read (`Inv.other`), a ticket
drawn and a chain served, whole (`Inv.draw`, `Inv.serve`). The
per-instruction proof stands at 180 of 188 and is not in this file
until it is whole; the eight left write an owner word, a `below`
word or an `on` word. Owed: `inv_step` (188
instructions, each one of these four for the chain locks, plus the
per-CPU clauses and the pinned owner) and, from it, LockOrder,
TwoChains and HopBound of every reachable state.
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
gains `k` no role: what it holds or waits for after the step it did
before, with the same ticket, and a fresh read is of the owner word. -/
theorem Chains.keep (h : Chains s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hw : ∀ b, g' "lk_owner" b = s.g "lk_owner" b ∧ g' "lk_next" b = s.g "lk_next" b)
    (hH : ∀ b, Holds c' b → Holds (s.cpu k) b)
    (hW : waiting c' → waiting (s.cpu k) ∧ c'.l "ch" = (s.cpu k).l "ch" ∧
      c'.l "tk" = (s.cpu k).l "tk")
    (hF : freshSv c' → c'.l "sv" ≤ s.g "lk_owner" (c'.l "ch")) :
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
      rw [(hw _).1]; exact hF hc
    · rw [upd_ne _ _ _ _ e] at hc ⊢
      rw [(hw _).1]; exact h.sv c hc

/-- A ticket drawn: CPU `k`, waiting for nothing, takes the next
ticket of chain `b`. -/
theorem Chains.draw (h : Chains s) (k : Fin n) (c' : Cpu) (g' : Store) (b : Nat)
    (ho : ∀ x, g' "lk_owner" x = s.g "lk_owner" x)
    (hn : ∀ x, g' "lk_next" x = if x = b then s.g "lk_next" x + 1 else s.g "lk_next" x)
    (hnw : ¬ waiting (s.cpu k)) (hnf : ¬ freshSv c')
    (hH : ∀ x, Holds c' x → Holds (s.cpu k) x)
    (hch : c'.l "ch" = b) (htk : c'.l "tk" = s.g "lk_next" b) :
    Chains { g := g', cpu := upd s.cpu k c', ctx := s.ctx } := by
  have HH : ∀ c x, Holds (upd s.cpu k c' c) x → Holds (s.cpu c) x := fun c x hx => by
    by_cases e : c = k
    · subst e; rw [upd_same] at hx; exact hH x hx
    · rw [upd_ne _ _ _ _ e] at hx; exact hx
  refine { le := ?_, one := ?_, held := ?_, tk := ?_, tkU := ?_, tkNot := ?_, sv := ?_ }
  · intro x
    show g' "lk_owner" x ≤ g' "lk_next" x
    rw [ho, hn]; have := h.le x; split <;> omega
  · intro c c2 x h1 h2
    exact h.one c c2 x (HH c x h1) (HH c2 x h2)
  · intro c x h1
    show g' "lk_owner" x < g' "lk_next" x
    rw [ho, hn]; have := h.held c x (HH c x h1); split <;> omega
  · intro c hc
    replace hc : waiting (upd s.cpu k c' c) := hc
    show g' "lk_owner" ((upd s.cpu k c' c).l "ch") ≤ (upd s.cpu k c' c).l "tk" ∧
      (upd s.cpu k c' c).l "tk" < g' "lk_next" ((upd s.cpu k c' c).l "ch")
    by_cases e : c = k
    · subst e
      rw [upd_same, hch, htk, ho, hn]
      simp only [↓reduceIte]
      have := h.le b; omega
    · rw [upd_ne _ _ _ _ e] at hc ⊢
      rw [ho, hn]; have := h.tk c hc; split <;> omega
  · intro c c2 hne h1 h2 e
    replace h1 : waiting (upd s.cpu k c' c) := h1
    replace h2 : waiting (upd s.cpu k c' c2) := h2
    replace e : (upd s.cpu k c' c).l "ch" = (upd s.cpu k c' c2).l "ch" := e
    show (upd s.cpu k c' c).l "tk" ≠ (upd s.cpu k c' c2).l "tk"
    by_cases e1 : c = k <;> by_cases e2 : c2 = k
    · exact absurd (e1.trans e2.symm) hne
    · subst e1
      rw [upd_same] at e ⊢; rw [upd_ne _ _ _ _ e2] at h2 e ⊢
      have := (h.tk c2 h2).2
      rw [← e, hch] at this; rw [htk]; omega
    · subst e2
      rw [upd_same] at e ⊢; rw [upd_ne _ _ _ _ e1] at h1 e ⊢
      have := (h.tk c h1).2
      rw [e, hch] at this; rw [htk]; omega
    · rw [upd_ne _ _ _ _ e1] at h1 e ⊢; rw [upd_ne _ _ _ _ e2] at h2 e ⊢
      exact h.tkU c c2 hne h1 h2 e
  · intro c c2 x h1 h2 e
    replace h2 : waiting (upd s.cpu k c' c2) := h2
    replace e : (upd s.cpu k c' c2).l "ch" = x := e
    show (upd s.cpu k c' c2).l "tk" ≠ g' "lk_owner" x
    rw [ho]
    by_cases e2 : c2 = k
    · subst e2
      rw [upd_same] at e ⊢
      have := h.held c x (HH c x h1)
      rw [← e, hch] at this; rw [htk, ← e, hch]; omega
    · rw [upd_ne _ _ _ _ e2] at h2 e ⊢
      exact h.tkNot c c2 x (HH c x h1) h2 e
  · intro c hc
    replace hc : freshSv (upd s.cpu k c' c) := hc
    show (upd s.cpu k c' c).l "sv" ≤ g' "lk_owner" ((upd s.cpu k c' c).l "ch")
    by_cases e : c = k
    · subst e; rw [upd_same] at hc; exact absurd hc hnf
    · rw [upd_ne _ _ _ _ e] at hc ⊢; rw [ho]; exact h.sv c hc

/-- A chain entered: CPU `k`, waiting for chain `ch`, has read its
ticket in the owner word. Nobody holds the chain; `k` does now. -/
theorem Chains.enter (h : Chains s) (k : Fin n) (c' : Cpu)
    (hw : waiting (s.cpu k)) (hf : freshSv (s.cpu k))
    (hsv : (s.cpu k).l "sv" = (s.cpu k).l "tk")
    (hnw : ¬ waiting c') (hnf : ¬ freshSv c')
    (hH : ∀ x, Holds c' x → Holds (s.cpu k) x ∨ x = (s.cpu k).l "ch") :
    Chains { g := s.g, cpu := upd s.cpu k c', ctx := s.ctx } := by
  have hsvk := h.sv k hf
  have htkk := h.tk k hw
  have hown : (s.cpu k).l "tk" = s.g "lk_owner" ((s.cpu k).l "ch") := by omega
  have hfree : ∀ c, ¬ Holds (s.cpu c) ((s.cpu k).l "ch") := fun c hc =>
    h.tkNot c k _ hc hw rfl hown
  have WW : ∀ c, waiting (upd s.cpu k c' c) → c ≠ k ∧ waiting (s.cpu c) := fun c hc => by
    by_cases e : c = k
    · subst e; rw [upd_same] at hc; exact absurd hc hnw
    · rw [upd_ne _ _ _ _ e] at hc; exact ⟨e, hc⟩
  refine { le := h.le, one := ?_, held := ?_, tk := ?_, tkU := ?_, tkNot := ?_, sv := ?_ }
  · intro c c2 x h1 h2
    replace h1 : Holds (upd s.cpu k c' c) x := h1
    replace h2 : Holds (upd s.cpu k c' c2) x := h2
    by_cases e1 : c = k <;> by_cases e2 : c2 = k
    · exact e1.trans e2.symm
    · subst e1
      rw [upd_same] at h1; rw [upd_ne _ _ _ _ e2] at h2
      rcases hH x h1 with a | a
      · exact h.one c c2 x a h2
      · exact absurd (a ▸ h2) (hfree c2)
    · subst e2
      rw [upd_same] at h2; rw [upd_ne _ _ _ _ e1] at h1
      rcases hH x h2 with a | a
      · exact h.one c c2 x h1 a
      · exact absurd (a ▸ h1) (hfree c)
    · rw [upd_ne _ _ _ _ e1] at h1; rw [upd_ne _ _ _ _ e2] at h2
      exact h.one c c2 x h1 h2
  · intro c x h1
    replace h1 : Holds (upd s.cpu k c' c) x := h1
    by_cases e1 : c = k
    · subst e1
      rw [upd_same] at h1
      rcases hH x h1 with a | a
      · exact h.held c x a
      · rw [a]; show s.g "lk_owner" _ < s.g "lk_next" _; omega
    · rw [upd_ne _ _ _ _ e1] at h1; exact h.held c x h1
  · intro c hc
    obtain ⟨e, hc'⟩ := WW c hc
    show s.g "lk_owner" ((upd s.cpu k c' c).l "ch") ≤ (upd s.cpu k c' c).l "tk" ∧
      (upd s.cpu k c' c).l "tk" < s.g "lk_next" ((upd s.cpu k c' c).l "ch")
    rw [upd_ne _ _ _ _ e]; exact h.tk c hc'
  · intro c c2 hne h1 h2 e
    obtain ⟨e1, h1'⟩ := WW c h1
    obtain ⟨e2, h2'⟩ := WW c2 h2
    replace e : (upd s.cpu k c' c).l "ch" = (upd s.cpu k c' c2).l "ch" := e
    show (upd s.cpu k c' c).l "tk" ≠ (upd s.cpu k c' c2).l "tk"
    rw [upd_ne _ _ _ _ e1] at e ⊢; rw [upd_ne _ _ _ _ e2] at e ⊢
    exact h.tkU c c2 hne h1' h2' e
  · intro c c2 x h1 h2 e
    obtain ⟨e2, h2'⟩ := WW c2 h2
    replace h1 : Holds (upd s.cpu k c' c) x := h1
    replace e : (upd s.cpu k c' c2).l "ch" = x := e
    show (upd s.cpu k c' c2).l "tk" ≠ s.g "lk_owner" x
    rw [upd_ne _ _ _ _ e2] at e ⊢
    by_cases e1 : c = k
    · subst e1
      rw [upd_same] at h1
      rcases hH x h1 with a | a
      · exact h.tkNot c c2 x a h2' e
      · have := h.tkU c2 c e2 h2' hw (e.trans a)
        rw [a, ← hown]; exact this
    · rw [upd_ne _ _ _ _ e1] at h1; exact h.tkNot c c2 x h1 h2' e
  · intro c hc
    replace hc : freshSv (upd s.cpu k c' c) := hc
    show (upd s.cpu k c' c).l "sv" ≤ s.g "lk_owner" ((upd s.cpu k c' c).l "ch")
    by_cases e : c = k
    · subst e; rw [upd_same] at hc; exact absurd hc hnf
    · rw [upd_ne _ _ _ _ e] at hc ⊢; exact h.sv c hc

/-- A chain served: CPU `k`, holding chain `b`, serves the next
ticket and holds `b` no longer. -/
theorem Chains.serve (h : Chains s) (k : Fin n) (c' : Cpu) (g' : Store) (b : Nat)
    (ho : ∀ x, g' "lk_owner" x = if x = b then s.g "lk_owner" x + 1 else s.g "lk_owner" x)
    (hn : ∀ x, g' "lk_next" x = s.g "lk_next" x)
    (hb : Holds (s.cpu k) b) (hnw : ¬ waiting c') (hnf : ¬ freshSv c')
    (hH : ∀ x, Holds c' x → Holds (s.cpu k) x ∧ x ≠ b) :
    Chains { g := g', cpu := upd s.cpu k c', ctx := s.ctx } := by
  have HH : ∀ c x, Holds (upd s.cpu k c' c) x → Holds (s.cpu c) x ∧ x ≠ b := fun c x hx => by
    by_cases e : c = k
    · subst e; rw [upd_same] at hx; exact hH x hx
    · rw [upd_ne _ _ _ _ e] at hx
      exact ⟨hx, fun e' => e (h.one c k b (e' ▸ hx) hb)⟩
  have WW : ∀ c, waiting (upd s.cpu k c' c) → c ≠ k ∧ waiting (s.cpu c) := fun c hc => by
    by_cases e : c = k
    · subst e; rw [upd_same] at hc; exact absurd hc hnw
    · rw [upd_ne _ _ _ _ e] at hc; exact ⟨e, hc⟩
  have hheld := h.held k b hb
  refine { le := ?_, one := ?_, held := ?_, tk := ?_, tkU := ?_, tkNot := ?_, sv := ?_ }
  · intro x
    show g' "lk_owner" x ≤ g' "lk_next" x
    rw [ho, hn]; have := h.le x
    split
    · rename_i e; subst e; omega
    · omega
  · intro c c2 x h1 h2
    exact h.one c c2 x (HH c x h1).1 (HH c2 x h2).1
  · intro c x h1
    obtain ⟨a1, a2⟩ := HH c x h1
    show g' "lk_owner" x < g' "lk_next" x
    rw [ho, hn]; simp only [a2, ↓reduceIte]; exact h.held c x a1
  · intro c hc
    obtain ⟨e, hc'⟩ := WW c hc
    show g' "lk_owner" ((upd s.cpu k c' c).l "ch") ≤ (upd s.cpu k c' c).l "tk" ∧
      (upd s.cpu k c' c).l "tk" < g' "lk_next" ((upd s.cpu k c' c).l "ch")
    rw [upd_ne _ _ _ _ e, ho, hn]
    have a1 := h.tk c hc'
    split
    · rename_i e'
      have a2 := h.tkNot k c b hb hc' e'
      rw [e'] at a1 ⊢; omega
    · exact a1
  · intro c c2 hne h1 h2 e
    obtain ⟨e1, h1'⟩ := WW c h1
    obtain ⟨e2, h2'⟩ := WW c2 h2
    replace e : (upd s.cpu k c' c).l "ch" = (upd s.cpu k c' c2).l "ch" := e
    show (upd s.cpu k c' c).l "tk" ≠ (upd s.cpu k c' c2).l "tk"
    rw [upd_ne _ _ _ _ e1] at e ⊢; rw [upd_ne _ _ _ _ e2] at e ⊢
    exact h.tkU c c2 hne h1' h2' e
  · intro c c2 x h1 h2 e
    obtain ⟨a1, a2⟩ := HH c x h1
    obtain ⟨e2, h2'⟩ := WW c2 h2
    replace e : (upd s.cpu k c' c2).l "ch" = x := e
    show (upd s.cpu k c' c2).l "tk" ≠ g' "lk_owner" x
    rw [upd_ne _ _ _ _ e2] at e ⊢
    rw [ho]; simp only [a2, ↓reduceIte]
    exact h.tkNot c c2 x a1 h2' e
  · intro c hc
    replace hc : freshSv (upd s.cpu k c' c) := hc
    show (upd s.cpu k c' c).l "sv" ≤ g' "lk_owner" ((upd s.cpu k c' c).l "ch")
    by_cases e : c = k
    · subst e; rw [upd_same] at hc; exact absurd hc hnf
    · rw [upd_ne _ _ _ _ e] at hc ⊢
      rw [ho]; have := h.sv c hc
      split <;> omega

/-! ## Assembling a step -/

/-- The invariant after a step of CPU `k`, from its parts. -/
theorem Inv.mk' (h : Inv s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hid : c'.id = (s.cpu k).id) (hcpu : CpuOK g' c')
    (hoth : ∀ c, c ≠ k → CpuOK g' (s.cpu c))
    (hch : Chains { g := g', cpu := upd s.cpu k c', ctx := s.ctx })
    (hpin : ownerPinned { g := g', cpu := upd s.cpu k c', ctx := s.ctx })
    (hon : ∀ t, (t = 0 ∨ n < t) → g' "on" t = 0) (hor : ∀ y, g' "owner" y ≤ n) :
    Inv { g := g', cpu := upd s.cpu k c', ctx := s.ctx } where
  ids := forall_upd (P := fun c x => x.id = c.val) h.ids (hid.trans (h.ids k))
  small := h.small
  cpu := fun c => by
    show CpuOK g' (upd s.cpu k c' c)
    by_cases e : c = k
    · subst e; rw [upd_same]; exact hcpu
    · rw [upd_ne _ _ _ _ e]; exact hoth c e
  chains := hch
  pinned := hpin
  onDead := hon
  ownerRange := hor

/-- The pinned owners across a step that writes no owner word: the
stepping CPU's own pin is as it was, and if it was a clearing witness
it still is; or the pin is new, and the owner word says so. -/
theorem ownerPinned.keep (h : ownerPinned s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hw : ∀ y, g' "owner" y = s.g "owner" y)
    (hP : pinning c' → c'.l "o" ≠ 0 →
      (pinning (s.cpu k) ∧ c'.l "x" = (s.cpu k).l "x" ∧ c'.l "o" = (s.cpu k).l "o") ∨
      g' "owner" (c'.l "x") = c'.l "o")
    (hC : clearing (s.cpu k) → clearing c' ∧ c'.l "l" = (s.cpu k).l "l") :
    ownerPinned { g := g', cpu := upd s.cpu k c', ctx := s.ctx } := by
  intro c hp ho
  replace hp : pinning (upd s.cpu k c' c) := hp
  replace ho : (upd s.cpu k c' c).l "o" ≠ 0 := ho
  show g' "owner" ((upd s.cpu k c' c).l "x") = (upd s.cpu k c' c).l "o" ∨
    ∃ c2 : Fin n, c2.val + 1 = (upd s.cpu k c' c).l "o" ∧ clearing (upd s.cpu k c' c2) ∧
      (upd s.cpu k c' c2).l "l" = (upd s.cpu k c' c).l "x"
  have key : ∀ x o, (s.g "owner" x = o ∨ ∃ c2 : Fin n, c2.val + 1 = o ∧ clearing (s.cpu c2) ∧
      (s.cpu c2).l "l" = x) →
      g' "owner" x = o ∨ ∃ c2 : Fin n, c2.val + 1 = o ∧ clearing (upd s.cpu k c' c2) ∧
        (upd s.cpu k c' c2).l "l" = x := by
    intro x o hx
    rcases hx with e | ⟨c2, e1, e2, e3⟩
    · exact Or.inl (by rw [hw]; exact e)
    · refine Or.inr ⟨c2, e1, ?_⟩
      by_cases e : c2 = k
      · subst e; rw [upd_same]
        obtain ⟨a1, a2⟩ := hC e2
        exact ⟨a1, a2.trans e3⟩
      · rw [upd_ne _ _ _ _ e]; exact ⟨e2, e3⟩
  by_cases e : c = k
  · subst e
    rw [upd_same] at hp ho ⊢
    rcases hP hp ho with ⟨a1, a2, a3⟩ | a
    · rw [a2, a3]
      exact key _ _ (h c a1 (by rw [← a3]; exact ho))
    · exact Or.inl a
  · rw [upd_ne _ _ _ _ e] at hp ho ⊢
    exact key _ _ (h c hp ho)

/-- Another CPU's clauses across a write that leaves its thread's
words, the owner words it reads and the `below` words of its locks
alone. -/
theorem CpuOK.frame {g g' : Store} {c : Cpu} (h : CpuOK g c)
    (hown : ∀ y, g' "owner" y = c.id + 1 ↔ g "owner" y = c.id + 1)
    (hbel : ∀ y, g "owner" y = c.id + 1 → g' "below" y = g "below" y)
    (hon : g' "on" (c.id + 1) ≠ 0 → g' "on" (c.id + 1) = g "on" (c.id + 1)) : CpuOK g' c where
  pcMax := h.pcMax
  dead := h.dead
  self := h.self
  lChosen := h.lChosen
  lRange := h.lRange
  lAbove := h.lAbove
  topOwned := fun a b => (hown _).2 (h.topOwned a b)
  topPos := h.topPos
  won := fun a => (hown _).2 (h.won a)
  pushed := fun a => by
    have hw : g "owner" (c.l "l") = c.id + 1 := h.won (by
      unfold pushing; rcases a with a | a <;> omega)
    rw [hbel _ hw]; exact h.pushed a
  gave := fun a hne => h.gave a ((hown _).1 hne)
  woke := fun a => Classical.byContradiction fun hne => by
    have := hon hne; rw [h.woke a] at this; exact hne this
  relL := h.relL
  ownsBelow := fun y hy => h.ownsBelow y ((hown y).1 hy)
  stackOK := fun y hy hle => by
    have hy' := (hown y).1 hy
    obtain ⟨a1, a2, a3⟩ := h.stackOK y hy' hle
    rw [hbel y hy']
    exact ⟨a1, fun hne => (hown _).2 (a2 hne), fun z hz hlt => a3 z ((hown z).1 hz) hlt⟩
  nbOK := fun hp => by
    obtain ⟨a1, a2, a3⟩ := h.nbOK hp
    exact ⟨a1, fun hne => (hown _).2 (a2 hne), fun z hz hlt => a3 z ((hown z).1 hz) hlt⟩
  asleepAbove := fun hne => by
    have e := hon hne
    rw [e] at hne ⊢
    exact h.asleepAbove hne
  chOuter := h.chOuter
  chHop := h.chHop
  xNe := h.xNe
  chDrop := h.chDrop
  chOwn := h.chOwn
  xAbove := h.xAbove
  l2Above := h.l2Above
  l2Pos := h.l2Pos

/-- A step that writes no memory. -/
theorem Inv.local (h : Inv s) (k : Fin n) (c' : Cpu) (hid : c'.id = (s.cpu k).id)
    (hcpu : CpuOK s.g c')
    (hH : ∀ b, Holds c' b → Holds (s.cpu k) b)
    (hW : waiting c' → waiting (s.cpu k) ∧ c'.l "ch" = (s.cpu k).l "ch" ∧
      c'.l "tk" = (s.cpu k).l "tk")
    (hF : freshSv c' → c'.l "sv" ≤ s.g "lk_owner" (c'.l "ch"))
    (hP : pinning c' → c'.l "o" ≠ 0 →
      (pinning (s.cpu k) ∧ c'.l "x" = (s.cpu k).l "x" ∧ c'.l "o" = (s.cpu k).l "o") ∨
      s.g "owner" (c'.l "x") = c'.l "o")
    (hC : clearing (s.cpu k) → clearing c' ∧ c'.l "l" = (s.cpu k).l "l") :
    Inv { g := s.g, cpu := upd s.cpu k c', ctx := s.ctx } :=
  h.mk' k c' s.g hid hcpu (fun c _ => h.cpu c)
    (h.chains.keep k c' s.g (fun _ => ⟨rfl, rfl⟩) hH hW hF)
    (h.pinned.keep k c' s.g (fun _ => rfl) hP hC) h.onDead h.ownerRange

set_option hygiene false in
macro "cpu_close " hp:ident : tactic => `(tactic| (
  constructor
  all_goals (first
      | (simp [upd_apply, pushing, blocking, $hp:ident]; done)
      | (simp [upd_apply, pushing, blocking, $hp:ident] <;> omega)
      | (have hf := hk.self; simp [pushing, blocking, $hp:ident] at hf; simpa [upd_apply, pushing, blocking, $hp:ident] using hf)
      | (have hf := hk.lChosen; simp [pushing, blocking, $hp:ident] at hf; simpa [upd_apply, pushing, blocking, $hp:ident] using hf)
      | (have hf := hk.lRange; simp [pushing, blocking, $hp:ident] at hf; simpa [upd_apply, pushing, blocking, $hp:ident] using hf)
      | (have hf := hk.lAbove; simp [pushing, blocking, $hp:ident] at hf; simpa [upd_apply, pushing, blocking, $hp:ident] using hf)
      | (have hf := hk.topOwned; simp [pushing, blocking, $hp:ident] at hf; simpa [upd_apply, pushing, blocking, $hp:ident] using hf)
      | (have hf := hk.topPos; simp [pushing, blocking, $hp:ident] at hf; simpa [upd_apply, pushing, blocking, $hp:ident] using hf)
      | (have hf := hk.won; simp [pushing, blocking, $hp:ident] at hf; simpa [upd_apply, pushing, blocking, $hp:ident] using hf)
      | (have hf := hk.pushed; simp [pushing, blocking, $hp:ident] at hf; simpa [upd_apply, pushing, blocking, $hp:ident] using hf)
      | (have hf := hk.gave; simp [pushing, blocking, $hp:ident] at hf; simpa [upd_apply, pushing, blocking, $hp:ident] using hf)
      | (have hf := hk.relL; simp [pushing, blocking, $hp:ident] at hf; simpa [upd_apply, pushing, blocking, $hp:ident] using hf)
      | (have hf := hk.ownsBelow; simp [pushing, blocking, $hp:ident] at hf; simpa [upd_apply, pushing, blocking, $hp:ident] using hf)
      | (have hf := hk.stackOK; simp [pushing, blocking, $hp:ident] at hf; simpa [upd_apply, pushing, blocking, $hp:ident] using hf)
      | (have hf := hk.nbOK; simp [pushing, blocking, $hp:ident] at hf; simpa [upd_apply, pushing, blocking, $hp:ident] using hf)
      | (have hf := hk.asleepAbove; simp [pushing, blocking, $hp:ident] at hf; simpa [upd_apply, pushing, blocking, $hp:ident] using hf)
      | (have hf := hk.chOuter; simp [pushing, blocking, $hp:ident] at hf; simpa [upd_apply, pushing, blocking, $hp:ident] using hf)
      | (have hf := hk.chHop; simp [pushing, blocking, $hp:ident] at hf; simpa [upd_apply, pushing, blocking, $hp:ident] using hf)
      | (have hf := hk.xNe; simp [pushing, blocking, $hp:ident] at hf; simpa [upd_apply, pushing, blocking, $hp:ident] using hf)
      | (have hf := hk.chDrop; simp [pushing, blocking, $hp:ident] at hf; simpa [upd_apply, pushing, blocking, $hp:ident] using hf)
      | (have hf := hk.chOwn; simp [pushing, blocking, $hp:ident] at hf; simpa [upd_apply, pushing, blocking, $hp:ident] using hf)
      | (have hf := hk.woke; simp [pushing, blocking, $hp:ident] at hf; simpa [upd_apply, pushing, blocking, $hp:ident] using hf)
      | (have hf := hk.xAbove; simp [pushing, blocking, $hp:ident] at hf; simpa [upd_apply, pushing, blocking, $hp:ident] using hf)
      | (have hf := hk.l2Above; simp [pushing, blocking, $hp:ident] at hf; simpa [upd_apply, pushing, blocking, $hp:ident] using hf)
      | (have hf := hk.l2Pos; simp [pushing, blocking, $hp:ident] at hf; simpa [upd_apply, pushing, blocking, $hp:ident] using hf)
      | skip)))

set_option hygiene false in
macro "lc_fin " hp:ident : tactic => `(tactic| (
  refine h.local k _ rfl ?_ ?_ ?_ ?_ ?_ ?_
  rotate_left 1
  · simp [Holds, outer, rel, hopNew, hopOld, $hp:ident, upd_apply]
  · simp [waiting, $hp:ident, upd_apply]
  · first
    | (simp [freshSv, $hp:ident, upd_apply]; done)
    | (intro _; have hs := h.chains.sv k (by simp [freshSv, $hp:ident]); simpa [upd_apply] using hs)
    | (intro _; simp [upd_apply])
  · simp [pinning, $hp:ident, upd_apply]
  · simp [clearing, $hp:ident, upd_apply]
  cpu_close $hp))

set_option hygiene false in
macro "lc_k " hp:ident : tactic => `(tactic| (
  have hk := h.cpu k
  step_simp $hp prog_eq
  lc_fin $hp))

set_option hygiene false in
macro "lb_k " hp:ident : tactic => `(tactic| (
  have hk := h.cpu k
  step_simp $hp prog_eq
  split <;> rename_i hc))


theorem pinning_holds {c : Cpu} (h : pinning c) : Holds c (c.l "x") := by
  by_cases e : c.l "x" = c.l "l"
  · exact Or.inl ⟨Or.inl (by unfold pinning at h; unfold outer; omega), e⟩
  · exact Or.inr (Or.inr ⟨⟨by unfold pinning at h; omega, e⟩, rfl⟩)

/-- A chain entered, whole: the invariant after the branch that finds
the ticket served. -/
theorem Inv.enter (h : Inv s) (k : Fin n) (c' : Cpu) (hid : c'.id = (s.cpu k).id)
    (hcpu : CpuOK s.g c')
    (hw : waiting (s.cpu k)) (hf : freshSv (s.cpu k))
    (hsv : (s.cpu k).l "sv" = (s.cpu k).l "tk")
    (hnw : ¬ waiting c') (hnf : ¬ freshSv c')
    (hH : ∀ x, Holds c' x → Holds (s.cpu k) x ∨ x = (s.cpu k).l "ch")
    (hnp : ¬ pinning c') (hnk : ¬ pinning (s.cpu k))
    (hCl : clearing (s.cpu k) → (s.cpu k).l "l" = (s.cpu k).l "ch") :
    Inv { g := s.g, cpu := upd s.cpu k c', ctx := s.ctx } := by
  have hsvk := h.chains.sv k hf
  have htkk := h.chains.tk k hw
  have hown : (s.cpu k).l "tk" = s.g "lk_owner" ((s.cpu k).l "ch") := by omega
  have hfree : ∀ c, ¬ Holds (s.cpu c) ((s.cpu k).l "ch") := fun c hc =>
    h.chains.tkNot c k _ hc hw rfl hown
  refine h.mk' k c' s.g hid hcpu (fun c _ => h.cpu c)
    (h.chains.enter k c' hw hf hsv hnw hnf hH) ?_ h.onDead h.ownerRange
  intro c hp ho
  replace hp : pinning (upd s.cpu k c' c) := hp
  replace ho : (upd s.cpu k c' c).l "o" ≠ 0 := ho
  show s.g "owner" ((upd s.cpu k c' c).l "x") = (upd s.cpu k c' c).l "o" ∨
    ∃ c2 : Fin n, c2.val + 1 = (upd s.cpu k c' c).l "o" ∧ clearing (upd s.cpu k c' c2) ∧
      (upd s.cpu k c' c2).l "l" = (upd s.cpu k c' c).l "x"
  by_cases e : c = k
  · subst e; rw [upd_same] at hp; exact absurd hp hnp
  · rw [upd_ne _ _ _ _ e] at hp ho ⊢
    rcases h.pinned c hp ho with a | ⟨c2, e1, e2, e3⟩
    · exact Or.inl a
    · have hck : c2 ≠ k := fun ek => by
        subst ek
        have := pinning_holds hp
        rw [← e3, hCl e2] at this
        exact hfree c this
      exact Or.inr ⟨c2, e1, by rw [upd_ne _ _ _ _ hck]; exact ⟨e2, e3⟩⟩

set_option hygiene false in
/-- The branch that finds the ticket served. -/
macro "enter_k " hp:ident : tactic => `(tactic| (
  have hsv : (s.cpu k).l "sv" = (s.cpu k).l "tk" := by simpa using hc
  refine h.enter k _ rfl ?_ (by simp [waiting, $hp:ident]) (by simp [freshSv, $hp:ident]) hsv
    (by simp [waiting]) (by simp [freshSv]) ?_ (by simp [pinning]) (by simp [pinning, $hp:ident])
    (by first | (simp [clearing, $hp:ident]; done) | (intro _; exact (hk.chOuter (by omega)).symm))
  rotate_left 1
  · have h1 := hk.chOuter; have h2 := hk.chHop
    simp [Holds, outer, rel, hopNew, hopOld, $hp:ident, upd_apply] at h1 h2 ⊢
    try omega
  cpu_close $hp))

/-- A step that writes a word the invariant does not read: not an
owner word, a `below` word, an `on` word or a chain lock's. -/
theorem Inv.other (h : Inv s) (k : Fin n) (c' : Cpu) (g' : Store) (hid : c'.id = (s.cpu k).id)
    (hg : ∀ nm b, nm = "owner" ∨ nm = "below" ∨ nm = "on" ∨ nm = "lk_owner" ∨ nm = "lk_next" →
      g' nm b = s.g nm b)
    (hcpu : CpuOK s.g c')
    (hH : ∀ b, Holds c' b → Holds (s.cpu k) b)
    (hW : waiting c' → waiting (s.cpu k) ∧ c'.l "ch" = (s.cpu k).l "ch" ∧
      c'.l "tk" = (s.cpu k).l "tk")
    (hF : freshSv c' → c'.l "sv" ≤ s.g "lk_owner" (c'.l "ch"))
    (hP : pinning c' → c'.l "o" ≠ 0 →
      (pinning (s.cpu k) ∧ c'.l "x" = (s.cpu k).l "x" ∧ c'.l "o" = (s.cpu k).l "o") ∨
      s.g "owner" (c'.l "x") = c'.l "o")
    (hC : clearing (s.cpu k) → clearing c' ∧ c'.l "l" = (s.cpu k).l "l") :
    Inv { g := g', cpu := upd s.cpu k c', ctx := s.ctx } := by
  have hO : ∀ b, g' "owner" b = s.g "owner" b := fun b => hg _ b (Or.inl rfl)
  have hB : ∀ b, g' "below" b = s.g "below" b := fun b => hg _ b (Or.inr (Or.inl rfl))
  have hN : ∀ b, g' "on" b = s.g "on" b := fun b => hg _ b (Or.inr (Or.inr (Or.inl rfl)))
  have fr : ∀ x, CpuOK s.g x → CpuOK g' x := fun x hx =>
    hx.frame (fun y => by rw [hO]) (fun y _ => hB y) (fun _ => hN _)
  refine h.mk' k c' g' hid (fr _ hcpu) (fun c _ => fr _ (h.cpu c))
    (h.chains.keep k c' g'
      (fun b => ⟨hg _ b (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
                 hg _ b (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩) hH hW hF)
    (h.pinned.keep k c' g' hO (fun a b => by
      rcases hP a b with x | x
      · exact Or.inl x
      · exact Or.inr (by rw [hO]; exact x)) hC)
    (fun t ht => by rw [hN]; exact h.onDead t ht)
    (fun y => by rw [hO]; exact h.ownerRange y)

set_option hygiene false in
macro "wo_fin " hp:ident : tactic => `(tactic| (
  refine h.other k _ _ rfl
    (fun nm b hn => by rcases hn with e | e | e | e | e <;> subst e <;> simp [Store.set_def])
    ?_ ?_ ?_ ?_ ?_ ?_
  rotate_left 1
  · simp [Holds, outer, rel, hopNew, hopOld, $hp:ident, upd_apply]
  · simp [waiting, $hp:ident, upd_apply]
  · simp [freshSv, $hp:ident, upd_apply]
  · simp [pinning, $hp:ident, upd_apply]
  · simp [clearing, $hp:ident, upd_apply]
  cpu_close $hp))

set_option hygiene false in
macro "wo_k " hp:ident : tactic => `(tactic| (
  have hk := h.cpu k
  step_simp $hp prog_eq
  wo_fin $hp))

/-- A ticket drawn, whole. -/
theorem Inv.draw (h : Inv s) (k : Fin n) (c' : Cpu) (g' : Store) (b : Nat)
    (hid : c'.id = (s.cpu k).id)
    (hg : ∀ nm x, nm ≠ "lk_next" → g' nm x = s.g nm x)
    (hn : ∀ x, g' "lk_next" x = if x = b then s.g "lk_next" x + 1 else s.g "lk_next" x)
    (hcpu : CpuOK s.g c')
    (hnw : ¬ waiting (s.cpu k)) (hnf : ¬ freshSv c')
    (hH : ∀ x, Holds c' x → Holds (s.cpu k) x)
    (hch : c'.l "ch" = b) (htk : c'.l "tk" = s.g "lk_next" b)
    (hP : pinning c' → c'.l "o" ≠ 0 →
      (pinning (s.cpu k) ∧ c'.l "x" = (s.cpu k).l "x" ∧ c'.l "o" = (s.cpu k).l "o") ∨
      s.g "owner" (c'.l "x") = c'.l "o")
    (hC : clearing (s.cpu k) → clearing c' ∧ c'.l "l" = (s.cpu k).l "l") :
    Inv { g := g', cpu := upd s.cpu k c', ctx := s.ctx } := by
  have hO : ∀ x, g' "owner" x = s.g "owner" x := fun x => hg _ x (by decide)
  have hB : ∀ x, g' "below" x = s.g "below" x := fun x => hg _ x (by decide)
  have hN : ∀ x, g' "on" x = s.g "on" x := fun x => hg _ x (by decide)
  have fr : ∀ x, CpuOK s.g x → CpuOK g' x := fun x hx =>
    hx.frame (fun y => by rw [hO]) (fun y _ => hB y) (fun _ => hN _)
  exact h.mk' k c' g' hid (fr _ hcpu) (fun c _ => fr _ (h.cpu c))
    (h.chains.draw k c' g' b (fun x => hg _ x (by decide)) hn hnw hnf hH hch htk)
    (h.pinned.keep k c' g' hO (fun a b => by
      rcases hP a b with x | x
      · exact Or.inl x
      · exact Or.inr (by rw [hO]; exact x)) hC)
    (fun t ht => by rw [hN]; exact h.onDead t ht)
    (fun y => by rw [hO]; exact h.ownerRange y)

/-- A chain served, whole. -/
theorem Inv.serve (h : Inv s) (k : Fin n) (c' : Cpu) (g' : Store) (b : Nat)
    (hid : c'.id = (s.cpu k).id)
    (hg : ∀ nm x, nm ≠ "lk_owner" → g' nm x = s.g nm x)
    (ho : ∀ x, g' "lk_owner" x = if x = b then s.g "lk_owner" x + 1 else s.g "lk_owner" x)
    (hcpu : CpuOK s.g c')
    (hb : Holds (s.cpu k) b) (hnw : ¬ waiting c') (hnf : ¬ freshSv c')
    (hH : ∀ x, Holds c' x → Holds (s.cpu k) x ∧ x ≠ b)
    (hP : pinning c' → c'.l "o" ≠ 0 →
      (pinning (s.cpu k) ∧ c'.l "x" = (s.cpu k).l "x" ∧ c'.l "o" = (s.cpu k).l "o") ∨
      s.g "owner" (c'.l "x") = c'.l "o")
    (hC : clearing (s.cpu k) → clearing c' ∧ c'.l "l" = (s.cpu k).l "l") :
    Inv { g := g', cpu := upd s.cpu k c', ctx := s.ctx } := by
  have hO : ∀ x, g' "owner" x = s.g "owner" x := fun x => hg _ x (by decide)
  have hB : ∀ x, g' "below" x = s.g "below" x := fun x => hg _ x (by decide)
  have hN : ∀ x, g' "on" x = s.g "on" x := fun x => hg _ x (by decide)
  have fr : ∀ x, CpuOK s.g x → CpuOK g' x := fun x hx =>
    hx.frame (fun y => by rw [hO]) (fun y _ => hB y) (fun _ => hN _)
  exact h.mk' k c' g' hid (fr _ hcpu) (fun c _ => fr _ (h.cpu c))
    (h.chains.serve k c' g' b ho (fun x => hg _ x (by decide)) hb hnw hnf hH)
    (h.pinned.keep k c' g' hO (fun a b => by
      rcases hP a b with x | x
      · exact Or.inl x
      · exact Or.inr (by rw [hO]; exact x)) hC)
    (fun t ht => by rw [hN]; exact h.onDead t ht)
    (fun y => by rw [hO]; exact h.ownerRange y)

set_option hygiene false in
macro "draw_k " hp:ident : tactic => `(tactic| (
  have hk := h.cpu k
  step_simp $hp prog_eq
  refine h.draw k _ _ ((s.cpu k).l "ch") rfl (fun nm x hn => by simp [Store.set_def, hn])
    (fun x => by by_cases e : x = (s.cpu k).l "ch" <;> simp [Store.set_def, e])
    ?_ (by simp [waiting, $hp:ident]) (by simp [freshSv]) ?_ (by simp [upd_apply])
    (by simp [upd_apply]) (by simp [pinning, $hp:ident]) (by simp [clearing, $hp:ident, upd_apply])
  rotate_left 1
  · simp [Holds, outer, rel, hopNew, hopOld, $hp:ident, upd_apply]
  cpu_close $hp))

set_option hygiene false in
/-- A serve: the chain held is `ch`; what is left to show is that it
is held, and that what is held after is held before and is another
chain. -/
macro "serve_k " hp:ident : tactic => `(tactic| (
  have hk := h.cpu k
  step_simp $hp prog_eq
  refine h.serve k _ _ ((s.cpu k).l "ch") rfl (fun nm x hn => by simp [Store.set_def, hn])
    (fun x => by by_cases e : x = (s.cpu k).l "ch" <;> simp [Store.set_def, e])
    ?_ ?_ (by simp [waiting]) (by simp [freshSv]) ?_ (by simp [pinning, $hp:ident])
    (by simp [clearing, $hp:ident, upd_apply])
  rotate_left 1
  · have h1 := hk.chOuter; have h2 := hk.chHop; have h3 := hk.chDrop; have h4 := hk.chOwn
    simp [Holds, outer, rel, hopNew, hopOld, $hp:ident] at h1 h2 h3 h4 ⊢
    try omega
  · have h1 := hk.chOuter; have h2 := hk.chHop; have h3 := hk.chDrop; have h4 := hk.chOwn
    have h5 := hk.xAbove; have h6 := hk.l2Above; have h7 := hk.l2Pos; have h8 := hk.xNe
    simp [Holds, outer, rel, hopNew, hopOld, $hp:ident, upd_apply] at h1 h2 h3 h4 h5 h6 h7 h8 ⊢
    try omega
  cpu_close $hp))

end Concurrency.LendWalk
