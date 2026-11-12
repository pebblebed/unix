-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lend_walk2_inv

/-!
# concurrency/lend_walk2_step.lean

The invariant of lend_walk2_inv.lean across a step. A CHECKPOINT
(HACKING.md): `inv_init` and `inv_step` are whole lemmas, and
`inv_step` has one hypothesis that is not the invariant's: that every
turnstile lends only to a candidate of its lock (`Cand`). That is
the cover's clause (lend_walk2_cover.lean, owed, to be proved
together with this one, each step using the other's state before the
step); the walk needs it at one instruction, 62, where at a free
lock it reads the turnstile's inheritor. Owed: the cover, then
`inv_reach` and the goals (`LockOrder`, `TwoChains`, `HopBound`,
`WakeFindsBlocked`) of every reachable state.

The layout is lend_walk_step.lean's. The chain locks' clauses cross
four kinds of step (`Chains.keep`, `.draw`, `.enter`, `.serve`,
unchanged). What is new:

  `Cand.keep`          a candidate stays one: the owner words as
                       they were, a clear `on` word still clear, and
                       the stepping CPU, if it is the witness, still
                       in its window or owner of its lock
  `ownerPinned.keep`   so a walker's pin holds across a step; a
                       witness leaves its window otherwise only
                       under its lock's chain, which no walker
                       resting on it can hold
  `ownerPinned.own`    across a write to an owner word: a releaser
                       becomes the witness of what it owned
  `Popped.keep`, `.wake`
                       a popped thread stays asleep, BLOCKED, its
                       `on` word clear, until its popper wakes it;
                       two poppers of one lock hold one chain lock
  `CpuOK.frame`        another CPU's clauses across a write; an `on`
                       word that names a releaser's lock is written
                       only by a pop under that lock's chain

`Inv.step'` assembles a step that writes none of the words the
per-CPU clauses read, `Inv.wr` one that writes no owner word; the
steps that write an owner word are assembled by `Inv.mk'`.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Concurrency.LendWalk2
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
  popped := fun c h => by simp [init] at h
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
    (hpop : Popped { g := g', cpu := upd s.cpu k c', ctx := s.ctx })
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
  popped := hpop
  onDead := hon
  ownerRange := hor

theorem pinning_holds {c : Cpu} (h : pinning c) : Holds c (c.l "x") := by
  by_cases e : c.l "x" = c.l "l"
  · exact Or.inl ⟨Or.inl (by unfold pinning at h; unfold outer; omega), e⟩
  · exact Or.inr (Or.inr ⟨⟨by unfold pinning at h; omega, e⟩, rfl⟩)

/-- A candidate across a step: the owner words as they were, another
thread's clear `on` word still clear, and the stepping CPU, if it is
the witness, still in its window, or owner of its lock. -/
theorem Cand.keep {t b : Nat} (h : Cand s t b) (hids : ∀ c, (s.cpu c).id = c.val)
    (k : Fin n) (c' : Cpu) (g' : Store)
    (hw : ∀ y, g' "owner" y = s.g "owner" y)
    (hon0 : ∀ u, s.g "on" u = 0 → u ≠ k.val + 1 → g' "on" u = 0)
    (hC : relWin (s.cpu k) ∨ tranWin s.g (s.cpu k) → k.val + 1 = t → (s.cpu k).l "l" = b →
      ((relWin c' ∨ tranWin g' c') ∧ c'.l "l" = (s.cpu k).l "l") ∨
      g' "owner" ((s.cpu k).l "l") = k.val + 1) :
    Cand { g := g', cpu := upd s.cpu k c', ctx := s.ctx } t b := by
  rcases h with e | ⟨k2, e1, e2, e3⟩
  · exact Or.inl (by show g' "owner" b = t; rw [hw]; exact e)
  · by_cases ek : k2 = k
    · subst ek
      rcases hC e3 e1 e2 with ⟨a1, a2⟩ | a
      · exact Or.inr ⟨k2, e1, by
          show (upd s.cpu k2 c' k2).l "l" = b ∧
            (relWin (upd s.cpu k2 c' k2) ∨ tranWin g' (upd s.cpu k2 c' k2))
          rw [upd_same]; exact ⟨a2.trans e2, a1⟩⟩
      · exact Or.inl (by show g' "owner" b = t; rw [← e2, a, e1])
    · refine Or.inr ⟨k2, e1, ?_⟩
      show (upd s.cpu k c' k2).l "l" = b ∧
        (relWin (upd s.cpu k c' k2) ∨ tranWin g' (upd s.cpu k c' k2))
      rw [upd_ne _ _ _ _ ek]
      refine ⟨e2, ?_⟩
      rcases e3 with a | a
      · exact Or.inl a
      · right
        have hne : (s.cpu k2).id + 1 ≠ k.val + 1 := by
          rw [hids k2]; intro e; exact ek (Fin.ext (by omega))
        unfold tranWin at a ⊢
        rcases a with ⟨a1, a2, a3⟩ | a | a | a | a
        · exact Or.inl ⟨a1, a2, hon0 _ a3 hne⟩
        · exact Or.inr (Or.inl a)
        · exact Or.inr (Or.inr (Or.inl a))
        · exact Or.inr (Or.inr (Or.inr (Or.inl a)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr a)))

/-- The pins across a step that writes no owner word. The stepping
CPU's own pin is as it was, or is shown afresh; if it was a witness
it still is, or owns its lock, or holds its lock's chain (and then
no walker holding that chain rests on it). -/
theorem ownerPinned.keep (h : ownerPinned s) (hI : Inv s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hw : ∀ y, g' "owner" y = s.g "owner" y)
    (hon0 : ∀ u, s.g "on" u = 0 → u ≠ k.val + 1 → g' "on" u = 0)
    (hC : relWin (s.cpu k) ∨ tranWin s.g (s.cpu k) →
      ((relWin c' ∨ tranWin g' c') ∧ c'.l "l" = (s.cpu k).l "l") ∨
      g' "owner" ((s.cpu k).l "l") = k.val + 1 ∨ Holds (s.cpu k) ((s.cpu k).l "l"))
    (hP : pinning c' → c'.l "o" ≠ 0 →
      (pinning (s.cpu k) ∧ c'.l "x" = (s.cpu k).l "x" ∧ c'.l "o" = (s.cpu k).l "o") ∨
      Cand { g := g', cpu := upd s.cpu k c', ctx := s.ctx } (c'.l "o") (c'.l "x")) :
    ownerPinned { g := g', cpu := upd s.cpu k c', ctx := s.ctx } := by
  intro c hp ho
  replace hp : pinning (upd s.cpu k c' c) := hp
  replace ho : (upd s.cpu k c' c).l "o" ≠ 0 := ho
  show Cand _ ((upd s.cpu k c' c).l "o") ((upd s.cpu k c' c).l "x")
  by_cases e : c = k
  · subst e
    rw [upd_same] at hp ho ⊢
    rcases hP hp ho with ⟨a1, a2, a3⟩ | a
    · rw [a2, a3]
      refine Cand.keep (h c a1 (by rw [← a3]; exact ho)) hI.ids c c' g' hw hon0 (fun e3 _ _ => ?_)
      rcases hC e3 with b | b | b
      · exact Or.inl b
      · exact Or.inr b
      · exfalso
        unfold pinning at a1; unfold relWin tranWin at e3
        omega
    · exact a
  · rw [upd_ne _ _ _ _ e] at hp ho ⊢
    refine Cand.keep (h c hp ho) hI.ids k c' g' hw hon0 (fun e3 _ eb => ?_)
    rcases hC e3 with b | b | b
    · exact Or.inl b
    · exact Or.inr b
    · exact absurd (hI.chains.one c k _ (pinning_holds hp) (eb ▸ b)) e

/-- The popped threads across a step: a clear `on` word and a BLOCKED
state of another thread stay; the stepping CPU, if it is a popped
thread, stays asleep; if it is a popper, it was. -/
theorem Popped.keep (h : Popped s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hon0 : ∀ u, s.g "on" u = 0 → u ≠ k.val + 1 → g' "on" u = 0)
    (hst0 : ∀ u, s.g "state" u = 0 → u ≠ k.val + 1 → g' "state" u = 0)
    (hS : (168 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 173) → s.g "on" (k.val + 1) = 0 →
      s.g "state" (k.val + 1) = 0 →
      (168 ≤ c'.pc ∧ c'.pc ≤ 173) ∧ c'.l "l" = (s.cpu k).l "l" ∧
        g' "on" (k.val + 1) = 0 ∧ g' "state" (k.val + 1) = 0)
    (hW : (218 ≤ c'.pc ∧ c'.pc ≤ 253) → c'.l "wk" ≠ 0 →
      ((218 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 253) ∧ c'.l "wk" = (s.cpu k).l "wk" ∧
        c'.l "l" = (s.cpu k).l "l") ∨
      ∃ k2 : Fin n, k2.val + 1 = c'.l "wk" ∧ k2 ≠ k ∧ 168 ≤ (s.cpu k2).pc ∧
        (s.cpu k2).pc ≤ 173 ∧ (s.cpu k2).l "l" = c'.l "l" ∧
        g' "on" (c'.l "wk") = 0 ∧ g' "state" (c'.l "wk") = 0) :
    Popped { g := g', cpu := upd s.cpu k c', ctx := s.ctx } := by
  have key : ∀ wk L, (∃ k2 : Fin n, k2.val + 1 = wk ∧ 168 ≤ (s.cpu k2).pc ∧ (s.cpu k2).pc ≤ 173 ∧
      (s.cpu k2).l "l" = L ∧ s.g "on" wk = 0 ∧ s.g "state" wk = 0) →
      ∃ k2 : Fin n, k2.val + 1 = wk ∧ 168 ≤ (upd s.cpu k c' k2).pc ∧
        (upd s.cpu k c' k2).pc ≤ 173 ∧ (upd s.cpu k c' k2).l "l" = L ∧
        g' "on" wk = 0 ∧ g' "state" wk = 0 := by
    intro wk L ⟨k2, e1, p1, p2, el, eon, est⟩
    refine ⟨k2, e1, ?_⟩
    by_cases ek : k2 = k
    · subst ek
      rw [upd_same]
      rw [← e1] at eon est ⊢
      obtain ⟨a1, a2, a3, a4⟩ := hS ⟨p1, p2⟩ eon est
      exact ⟨a1.1, a1.2, a2.trans el, a3, a4⟩
    · rw [upd_ne _ _ _ _ ek]
      have hne : wk ≠ k.val + 1 := fun e => ek (Fin.ext (by omega))
      exact ⟨p1, p2, el, hon0 _ eon hne, hst0 _ est hne⟩
  intro c hp hwk
  replace hp : 218 ≤ (upd s.cpu k c' c).pc ∧ (upd s.cpu k c' c).pc ≤ 253 := hp
  replace hwk : (upd s.cpu k c' c).l "wk" ≠ 0 := hwk
  show ∃ k2 : Fin n, k2.val + 1 = (upd s.cpu k c' c).l "wk" ∧ 168 ≤ (upd s.cpu k c' k2).pc ∧
    (upd s.cpu k c' k2).pc ≤ 173 ∧ (upd s.cpu k c' k2).l "l" = (upd s.cpu k c' c).l "l" ∧
    g' "on" ((upd s.cpu k c' c).l "wk") = 0 ∧ g' "state" ((upd s.cpu k c' c).l "wk") = 0
  by_cases e : c = k
  · subst e
    rw [upd_same] at hp hwk ⊢
    rcases hW hp hwk with ⟨a1, a2, a3⟩ | ⟨k2, b1, b2, b3, b4, b5, b6, b7⟩
    · rw [a2, a3]
      exact key _ _ (h c a1 (by rw [← a2]; exact hwk))
    · exact ⟨k2, b1, by rw [upd_ne _ _ _ _ b2]; exact ⟨b3, b4, b5, b6, b7⟩⟩
  · rw [upd_ne _ _ _ _ e] at hp hwk ⊢
    exact key _ _ (h c hp hwk)

/-- Another CPU's clauses across a write that leaves alone its
thread's words, the owner words it reads, the `below` words of its
locks, and, while it holds a release's chain lock, the `on` words
that name its lock. -/
theorem CpuOK.frame {g g' : Store} {c : Cpu} (h : CpuOK g c)
    (hown : ∀ y, g' "owner" y = c.id + 1 ↔ g "owner" y = c.id + 1)
    (hbel : ∀ y, g "owner" y = c.id + 1 → g' "below" y = g "below" y)
    (hon : g' "on" (c.id + 1) ≠ 0 → g' "on" (c.id + 1) = g "on" (c.id + 1))
    (hst : g "on" (c.id + 1) ≠ 0 → g' "state" (c.id + 1) = g "state" (c.id + 1))
    (hst2 : g "state" (c.id + 1) ≠ 0 → g' "state" (c.id + 1) ≠ 0)
    (honl : rel c → ∀ u, g "on" u = c.l "l" → g' "on" u = g "on" u) : CpuOK g' c where
  pcMax := h.pcMax
  dead := h.dead
  self := h.self
  lChosen := h.lChosen
  lRange := h.lRange
  lAbove := h.lAbove
  topB := h.topB
  topOwned := fun a b => (hown _).2 (h.topOwned a b)
  topPos := h.topPos
  won := fun a => (hown _).2 (h.won a)
  pushed := fun a => by
    have hw : g "owner" (c.l "l") = c.id + 1 := h.won (by
      unfold pushing; rcases a with a | a <;> omega)
    rw [hbel _ hw]; exact h.pushed a
  gave := fun a hne => h.gave a ((hown _).1 hne)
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
  sleepSt := fun a hne => by
    have e := hon hne
    rw [e] at hne
    rw [hst hne]; exact h.sleepSt a hne
  stOn := fun a b => ⟨Classical.byContradiction fun hne => by
    have := hon hne; rw [(h.stOn a b).1] at this; exact hne this, hst2 (h.stOn a b).2⟩
  woke := fun a => Classical.byContradiction fun hne => by
    have := hon hne; rw [h.woke a] at this; exact hne this
  chOuter := h.chOuter
  chHop := h.chHop
  xNe := h.xNe
  chDrop := h.chDrop
  chOwn := h.chOwn
  xAbove := h.xAbove
  l2Above := h.l2Above
  l2Pos := h.l2Pos
  mRd := fun a b => by
    have := h.mRd a b
    rw [honl (by unfold rel; omega) _ this]; exact this
  mOn := fun a => by
    have := h.mOn a
    rw [honl (by unfold rel; omega) _ this]; exact this
  wkOn := fun a b => by
    have := h.wkOn a b
    rw [honl (by unfold rel; omega) _ this]; exact this

/-- A step that writes none of the words the per-CPU clauses read:
no owner word, no `below` word, no `on` word, no state. The chain
locks' clauses are given; the rest is the stepping CPU's. -/
theorem Inv.step' (h : Inv s) (k : Fin n) (c' : Cpu) (g' : Store) (hid : c'.id = (s.cpu k).id)
    (hg : ∀ nm b, nm = "owner" ∨ nm = "below" ∨ nm = "on" ∨ nm = "state" → g' nm b = s.g nm b)
    (hch : Chains { g := g', cpu := upd s.cpu k c', ctx := s.ctx })
    (hcpu : CpuOK s.g c')
    (hC : relWin (s.cpu k) ∨ tranWin s.g (s.cpu k) →
      ((relWin c' ∨ tranWin s.g c') ∧ c'.l "l" = (s.cpu k).l "l") ∨
      s.g "owner" ((s.cpu k).l "l") = k.val + 1 ∨ Holds (s.cpu k) ((s.cpu k).l "l"))
    (hP : pinning c' → c'.l "o" ≠ 0 →
      (pinning (s.cpu k) ∧ c'.l "x" = (s.cpu k).l "x" ∧ c'.l "o" = (s.cpu k).l "o") ∨
      Cand { g := g', cpu := upd s.cpu k c', ctx := s.ctx } (c'.l "o") (c'.l "x"))
    (hS : (168 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 173) → s.g "on" (k.val + 1) = 0 →
      s.g "state" (k.val + 1) = 0 →
      (168 ≤ c'.pc ∧ c'.pc ≤ 173) ∧ c'.l "l" = (s.cpu k).l "l")
    (hW : (218 ≤ c'.pc ∧ c'.pc ≤ 253) → c'.l "wk" ≠ 0 →
      (218 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 253) ∧ c'.l "wk" = (s.cpu k).l "wk" ∧
        c'.l "l" = (s.cpu k).l "l") :
    Inv { g := g', cpu := upd s.cpu k c', ctx := s.ctx } := by
  have hO : ∀ b, g' "owner" b = s.g "owner" b := fun b => hg _ b (Or.inl rfl)
  have hB : ∀ b, g' "below" b = s.g "below" b := fun b => hg _ b (Or.inr (Or.inl rfl))
  have hN : ∀ b, g' "on" b = s.g "on" b := fun b => hg _ b (Or.inr (Or.inr (Or.inl rfl)))
  have hT : ∀ b, g' "state" b = s.g "state" b := fun b => hg _ b (Or.inr (Or.inr (Or.inr rfl)))
  have fr : ∀ x, CpuOK s.g x → CpuOK g' x := fun x hx =>
    hx.frame (fun y => by rw [hO]) (fun y _ => hB y) (fun _ => hN _) (fun _ => hT _)
      (fun a => by rw [hT]; exact a) (fun _ u _ => hN u)
  have hTW : ∀ c, tranWin g' c ↔ tranWin s.g c := fun c => by unfold tranWin; rw [hN]
  refine h.mk' k c' g' hid (fr _ hcpu) (fun c _ => fr _ (h.cpu c)) hch
    (h.pinned.keep h k c' g' hO (fun u a _ => by rw [hN]; exact a) (fun a => by
      rcases hC a with ⟨b1, b2⟩ | b | b
      · exact Or.inl ⟨by rw [hTW]; exact b1, b2⟩
      · exact Or.inr (Or.inl (by rw [hO]; exact b))
      · exact Or.inr (Or.inr b)) hP)
    (h.popped.keep k c' g' (fun u a _ => by rw [hN]; exact a) (fun u a _ => by rw [hT]; exact a)
      (fun a b c => by
        obtain ⟨d1, d2⟩ := hS a b c
        exact ⟨d1, d2, by rw [hN]; exact b, by rw [hT]; exact c⟩) (fun a b => Or.inl (hW a b)))
    (fun t ht => by rw [hN]; exact h.onDead t ht)
    (fun y => by rw [hO]; exact h.ownerRange y)

/-- A write to a word that is no owner word, from its parts. -/
theorem Inv.wr (h : Inv s) (k : Fin n) (c' : Cpu) (g' : Store) (hid : c'.id = (s.cpu k).id)
    (hO : ∀ y, g' "owner" y = s.g "owner" y)
    (hcpu : CpuOK g' c') (hoth : ∀ c, c ≠ k → CpuOK g' (s.cpu c))
    (hch : Chains { g := g', cpu := upd s.cpu k c', ctx := s.ctx })
    (hon0 : ∀ u, s.g "on" u = 0 → u ≠ k.val + 1 → g' "on" u = 0)
    (hst0 : ∀ u, s.g "state" u = 0 → u ≠ k.val + 1 → g' "state" u = 0)
    (hC : relWin (s.cpu k) ∨ tranWin s.g (s.cpu k) →
      ((relWin c' ∨ tranWin g' c') ∧ c'.l "l" = (s.cpu k).l "l") ∨
      g' "owner" ((s.cpu k).l "l") = k.val + 1 ∨ Holds (s.cpu k) ((s.cpu k).l "l"))
    (hP : pinning c' → c'.l "o" ≠ 0 →
      (pinning (s.cpu k) ∧ c'.l "x" = (s.cpu k).l "x" ∧ c'.l "o" = (s.cpu k).l "o") ∨
      Cand { g := g', cpu := upd s.cpu k c', ctx := s.ctx } (c'.l "o") (c'.l "x"))
    (hS : (168 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 173) → s.g "on" (k.val + 1) = 0 →
      s.g "state" (k.val + 1) = 0 →
      (168 ≤ c'.pc ∧ c'.pc ≤ 173) ∧ c'.l "l" = (s.cpu k).l "l" ∧
        g' "on" (k.val + 1) = 0 ∧ g' "state" (k.val + 1) = 0)
    (hW : (218 ≤ c'.pc ∧ c'.pc ≤ 253) → c'.l "wk" ≠ 0 →
      ((218 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 253) ∧ c'.l "wk" = (s.cpu k).l "wk" ∧
        c'.l "l" = (s.cpu k).l "l") ∨
      ∃ k2 : Fin n, k2.val + 1 = c'.l "wk" ∧ k2 ≠ k ∧ 168 ≤ (s.cpu k2).pc ∧
        (s.cpu k2).pc ≤ 173 ∧ (s.cpu k2).l "l" = c'.l "l" ∧
        g' "on" (c'.l "wk") = 0 ∧ g' "state" (c'.l "wk") = 0)
    (hon : ∀ t, (t = 0 ∨ n < t) → g' "on" t = 0) :
    Inv { g := g', cpu := upd s.cpu k c', ctx := s.ctx } :=
  h.mk' k c' g' hid hcpu hoth hch (h.pinned.keep h k c' g' hO hon0 hC hP)
    (h.popped.keep k c' g' hon0 hst0 hS hW) hon (fun y => by rw [hO]; exact h.ownerRange y)

/-- The pins across a write to an owner word: a thread that owned a
lock still does, or is the writer, which has just given the lock up. -/
theorem ownerPinned.own (h : ownerPinned s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hN : ∀ u, g' "on" u = s.g "on" u)
    (hown : ∀ t b, t ≠ 0 → s.g "owner" b = t →
      g' "owner" b = t ∨ (k.val + 1 = t ∧ c'.l "l" = b ∧ relWin c'))
    (hC : relWin (s.cpu k) ∨ tranWin s.g (s.cpu k) →
      (relWin c' ∨ tranWin s.g c') ∧ c'.l "l" = (s.cpu k).l "l")
    (hnp : ¬ pinning c') :
    ownerPinned { g := g', cpu := upd s.cpu k c', ctx := s.ctx } := by
  have hTW : ∀ c, tranWin g' c ↔ tranWin s.g c := fun c => by unfold tranWin; rw [hN]
  intro c hp ho
  replace hp : pinning (upd s.cpu k c' c) := hp
  replace ho : (upd s.cpu k c' c).l "o" ≠ 0 := ho
  show Cand _ ((upd s.cpu k c' c).l "o") ((upd s.cpu k c' c).l "x")
  by_cases e : c = k
  · subst e; rw [upd_same] at hp; exact absurd hp hnp
  · rw [upd_ne _ _ _ _ e] at hp ho ⊢
    rcases h c hp ho with a | ⟨k2, e1, e2, e3⟩
    · rcases hown _ _ ho a with b | ⟨b1, b2, b3⟩
      · exact Or.inl b
      · exact Or.inr ⟨k, b1, by
          show (upd s.cpu k c' k).l "l" = _ ∧ (relWin (upd s.cpu k c' k) ∨ tranWin g' (upd s.cpu k c' k))
          rw [upd_same]; exact ⟨b2, Or.inl b3⟩⟩
    · refine Or.inr ⟨k2, e1, ?_⟩
      show (upd s.cpu k c' k2).l "l" = _ ∧ (relWin (upd s.cpu k c' k2) ∨ tranWin g' (upd s.cpu k c' k2))
      by_cases ek : k2 = k
      · subst ek
        rw [upd_same]
        obtain ⟨a1, a2⟩ := hC e3
        exact ⟨a2.trans e2, by rw [hTW]; exact a1⟩
      · rw [upd_ne _ _ _ _ ek]; exact ⟨e2, by rw [hTW]; exact e3⟩

/-- The popped threads across a wake: the popper leaves, and no other
popper has the thread it wakes, for two poppers of one lock hold one
chain lock. -/
theorem Popped.wake (h : Popped s) (hI : Inv s) (k : Fin n) (c' : Cpu) (v : Nat)
    (hk : 218 ≤ (s.cpu k).pc ∧ (s.cpu k).pc ≤ 253)
    (hpc : ¬ (218 ≤ c'.pc ∧ c'.pc ≤ 253)) :
    Popped { g := s.g.set "state" ((s.cpu k).l "wk") v, cpu := upd s.cpu k c', ctx := s.ctx } := by
  intro c hp hwk
  replace hp : 218 ≤ (upd s.cpu k c' c).pc ∧ (upd s.cpu k c' c).pc ≤ 253 := hp
  replace hwk : (upd s.cpu k c' c).l "wk" ≠ 0 := hwk
  show ∃ k2 : Fin n, k2.val + 1 = (upd s.cpu k c' c).l "wk" ∧ 168 ≤ (upd s.cpu k c' k2).pc ∧
    (upd s.cpu k c' k2).pc ≤ 173 ∧ (upd s.cpu k c' k2).l "l" = (upd s.cpu k c' c).l "l" ∧
    (s.g.set "state" ((s.cpu k).l "wk") v) "on" ((upd s.cpu k c' c).l "wk") = 0 ∧
    (s.g.set "state" ((s.cpu k).l "wk") v) "state" ((upd s.cpu k c' c).l "wk") = 0
  by_cases e : c = k
  · subst e; rw [upd_same] at hp; exact absurd hp hpc
  · rw [upd_ne _ _ _ _ e] at hp hwk ⊢
    obtain ⟨k2, e1, p1, p2, el, eon, est⟩ := h c hp hwk
    have hk2 : k2 ≠ k := fun ek => by rw [ek] at p1 p2; omega
    refine ⟨k2, e1, ?_⟩
    rw [upd_ne _ _ _ _ hk2]
    refine ⟨p1, p2, el, by simpa [Store.set_def] using eon, ?_⟩
    have hne : (s.cpu c).l "wk" ≠ (s.cpu k).l "wk" := fun ew => by
      obtain ⟨k3, f1, _, _, fl, _, _⟩ := h k hk (by rw [← ew]; exact hwk)
      have e23 : k2 = k3 := Fin.ext (by omega)
      rw [← e23] at fl
      exact e (hI.chains.one c k ((s.cpu c).l "l") (Or.inl ⟨Or.inr (by unfold rel; omega), rfl⟩)
        (Or.inl ⟨Or.inr (by unfold rel; omega), el.symm.trans fl⟩))
    simpa [Store.set_def, hne] using est

set_option hygiene false in
macro "cpu_close " hp:ident : tactic => `(tactic| (
  constructor
  all_goals (first
      | (simp [upd_apply, Store.set_def, pushing, blocking, $hp:ident]; done)
      | (simp [upd_apply, Store.set_def, pushing, blocking, $hp:ident] <;> omega)
      | (have hf := hk.topB; simpa [upd_apply] using hf)
      | (have hf := hk.self; simp [pushing, blocking, $hp:ident] at hf; simpa [upd_apply, Store.set_def, pushing, blocking, $hp:ident] using hf)
      | (have hf := hk.lChosen; simp [pushing, blocking, $hp:ident] at hf; simpa [upd_apply, Store.set_def, pushing, blocking, $hp:ident] using hf)
      | (have hf := hk.lRange; simp [pushing, blocking, $hp:ident] at hf; simpa [upd_apply, Store.set_def, pushing, blocking, $hp:ident] using hf)
      | (have hf := hk.lAbove; simp [pushing, blocking, $hp:ident] at hf; simpa [upd_apply, Store.set_def, pushing, blocking, $hp:ident] using hf)
      | (have hf := hk.topOwned; simp [pushing, blocking, $hp:ident] at hf; simpa [upd_apply, Store.set_def, pushing, blocking, $hp:ident] using hf)
      | (have hf := hk.topPos; simp [pushing, blocking, $hp:ident] at hf; simpa [upd_apply, Store.set_def, pushing, blocking, $hp:ident] using hf)
      | (have hf := hk.won; simp [pushing, blocking, $hp:ident] at hf; simpa [upd_apply, Store.set_def, pushing, blocking, $hp:ident] using hf)
      | (have hf := hk.pushed; simp [pushing, blocking, $hp:ident] at hf; simpa [upd_apply, Store.set_def, pushing, blocking, $hp:ident] using hf)
      | (have hf := hk.gave; simp [pushing, blocking, $hp:ident] at hf; simpa [upd_apply, Store.set_def, pushing, blocking, $hp:ident] using hf)
      | (have hf := hk.relL; simp [pushing, blocking, $hp:ident] at hf; simpa [upd_apply, Store.set_def, pushing, blocking, $hp:ident] using hf)
      | (have hf := hk.ownsBelow; simp [pushing, blocking, $hp:ident] at hf; simpa [upd_apply, Store.set_def, pushing, blocking, $hp:ident] using hf)
      | (have hf := hk.stackOK; simp [pushing, blocking, $hp:ident] at hf; simpa [upd_apply, Store.set_def, pushing, blocking, $hp:ident] using hf)
      | (have hf := hk.nbOK; simp [pushing, blocking, $hp:ident] at hf; simpa [upd_apply, Store.set_def, pushing, blocking, $hp:ident] using hf)
      | (have hf := hk.asleepAbove; simp [pushing, blocking, $hp:ident] at hf; simpa [upd_apply, Store.set_def, pushing, blocking, $hp:ident] using hf)
      | (have hf := hk.sleepSt; simp [pushing, blocking, $hp:ident] at hf; simpa [upd_apply, Store.set_def, pushing, blocking, $hp:ident] using hf)
      | (have hf := hk.stOn; simp [pushing, blocking, $hp:ident] at hf; simpa [upd_apply, Store.set_def, pushing, blocking, $hp:ident] using hf)
      | (have hf := hk.woke; simp [pushing, blocking, $hp:ident] at hf; simpa [upd_apply, Store.set_def, pushing, blocking, $hp:ident] using hf)
      | (have hf := hk.chOuter; simp [pushing, blocking, $hp:ident] at hf; simpa [upd_apply, Store.set_def, pushing, blocking, $hp:ident] using hf)
      | (have hf := hk.chHop; simp [pushing, blocking, $hp:ident] at hf; simpa [upd_apply, Store.set_def, pushing, blocking, $hp:ident] using hf)
      | (have hf := hk.xNe; simp [pushing, blocking, $hp:ident] at hf; simpa [upd_apply, Store.set_def, pushing, blocking, $hp:ident] using hf)
      | (have hf := hk.chDrop; simp [pushing, blocking, $hp:ident] at hf; simpa [upd_apply, Store.set_def, pushing, blocking, $hp:ident] using hf)
      | (have hf := hk.chOwn; simp [pushing, blocking, $hp:ident] at hf; simpa [upd_apply, Store.set_def, pushing, blocking, $hp:ident] using hf)
      | (have hf := hk.xAbove; simp [pushing, blocking, $hp:ident] at hf; simpa [upd_apply, Store.set_def, pushing, blocking, $hp:ident] using hf)
      | (have hf := hk.l2Above; simp [pushing, blocking, $hp:ident] at hf; simpa [upd_apply, Store.set_def, pushing, blocking, $hp:ident] using hf)
      | (have hf := hk.l2Pos; simp [pushing, blocking, $hp:ident] at hf; simpa [upd_apply, Store.set_def, pushing, blocking, $hp:ident] using hf)
      | (have hf := hk.mRd; simp [pushing, blocking, $hp:ident] at hf; simpa [upd_apply, Store.set_def, pushing, blocking, $hp:ident] using hf)
      | (have hf := hk.mOn; simp [pushing, blocking, $hp:ident] at hf; simpa [upd_apply, Store.set_def, pushing, blocking, $hp:ident] using hf)
      | (have hf := hk.wkOn; simp [pushing, blocking, $hp:ident] at hf; simpa [upd_apply, Store.set_def, pushing, blocking, $hp:ident] using hf)
      | skip)))

set_option hygiene false in
macro "ch_keep " hp:ident : tactic => `(tactic| (
  refine h.chains.keep k _ _ (fun b => by simp [Store.set_def]) ?_ ?_ ?_
  · simp [Holds, outer, rel, hopNew, hopOld, $hp:ident, upd_apply]
  · simp [waiting, $hp:ident, upd_apply]
  · first
    | (simp [freshSv, $hp:ident, upd_apply]; done)
    | (intro _; have hs := h.chains.sv k (by simp [freshSv, $hp:ident]); simpa [upd_apply] using hs)
    | (intro _; simp [upd_apply])))

set_option hygiene false in
macro "pin_c " hp:ident : tactic => `(tactic| (
  first
  | (simp [relWin, tranWin, $hp:ident, upd_apply, Store.set_def]; done)
  | (intro _; refine Or.inr (Or.inl ?_); have hwn := hk.won hpu; rw [h.ids k] at hwn; exact hwn)
  | (intro _; refine Or.inr (Or.inr (Or.inl ⟨?_, rfl⟩)); simp [outer, rel, $hp:ident]; done)
  | (intro hw; refine Or.inl ?_; simp [relWin, tranWin, $hp:ident, upd_apply, Store.set_def] at hw ⊢
     first | done | exact hw | omega)))

set_option hygiene false in
macro "st_rest " hp:ident : tactic => `(tactic| (
  rotate_left 1
  · pin_c $hp
  · simp [pinning, $hp:ident, upd_apply]
  · first
    | (simp [$hp:ident, upd_apply]; done)
    | (intro _ _ hz; exact absurd hz hstn)
  · first
    | (simp [$hp:ident, upd_apply]; done)
    | (intro _ hne; exact absurd hwk0 (by simpa [upd_apply] using hne))
  cpu_close $hp))

set_option hygiene false in
/-- As `lc_fin`, leaving the stepping CPU's pin to be shown, then its
clauses. -/
macro "lc_p " hp:ident : tactic => `(tactic| (
  refine h.step' k _ _ rfl
    (fun nm b hn => by rcases hn with e | e | e | e <;> subst e <;> simp [Store.set_def])
    (by ch_keep $hp) ?_ ?_ ?_ ?_ ?_
  rotate_left 1
  · pin_c $hp
  rotate_left 1
  · simp [$hp:ident, upd_apply]
  · simp [$hp:ident, upd_apply]
  rotate_left 1))

set_option hygiene false in
macro "lc_fin " hp:ident : tactic => `(tactic| (
  refine h.step' k _ _ rfl
    (fun nm b hn => by rcases hn with e | e | e | e <;> subst e <;> simp [Store.set_def])
    (by ch_keep $hp) ?_ ?_ ?_ ?_ ?_
  st_rest $hp))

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

set_option hygiene false in
/-- The branch that finds the ticket served. -/
macro "enter_k " hp:ident : tactic => `(tactic| (
  have hsv : (s.cpu k).l "sv" = (s.cpu k).l "tk" := by simpa using hc
  refine h.step' k _ _ rfl (fun _ _ _ => rfl)
    (h.chains.enter k _ (by simp [waiting, $hp:ident]) (by simp [freshSv, $hp:ident]) hsv
      (by simp [waiting]) (by simp [freshSv]) (by
        have h1 := hk.chOuter; have h2 := hk.chHop
        simp [Holds, outer, rel, hopNew, hopOld, $hp:ident, upd_apply] at h1 h2 ⊢
        try omega)) ?_ ?_ ?_ ?_ ?_
  st_rest $hp))

set_option hygiene false in
macro "draw_k " hp:ident : tactic => `(tactic| (
  have hk := h.cpu k
  step_simp $hp prog_eq
  refine h.step' k _ _ rfl
    (fun nm b hn => by rcases hn with e | e | e | e <;> subst e <;> simp [Store.set_def])
    (h.chains.draw k _ _ ((s.cpu k).l "ch") (fun x => by simp [Store.set_def])
      (fun x => by by_cases e : x = (s.cpu k).l "ch" <;> simp [Store.set_def, e])
      (by simp [waiting, $hp:ident]) (by simp [freshSv])
      (by simp [Holds, outer, rel, hopNew, hopOld, $hp:ident, upd_apply])
      (by simp [upd_apply]) (by simp [upd_apply])) ?_ ?_ ?_ ?_ ?_
  st_rest $hp))

set_option hygiene false in
macro "serve_k " hp:ident : tactic => `(tactic| (
  have hk := h.cpu k
  step_simp $hp prog_eq
  refine h.step' k _ _ rfl
    (fun nm b hn => by rcases hn with e | e | e | e <;> subst e <;> simp [Store.set_def])
    (h.chains.serve k _ _ ((s.cpu k).l "ch")
      (fun x => by by_cases e : x = (s.cpu k).l "ch" <;> simp [Store.set_def, e])
      (fun x => by simp [Store.set_def])
      (by
        have h1 := hk.chOuter; have h2 := hk.chHop; have h3 := hk.chDrop; have h4 := hk.chOwn
        simp [Holds, outer, rel, hopNew, hopOld, $hp:ident] at h1 h2 h3 h4 ⊢
        try omega)
      (by simp [waiting]) (by simp [freshSv])
      (by
        have h1 := hk.chOuter; have h2 := hk.chHop; have h3 := hk.chDrop; have h4 := hk.chOwn
        have h5 := hk.xAbove; have h6 := hk.l2Above; have h7 := hk.l2Pos; have h8 := hk.xNe
        simp [Holds, outer, rel, hopNew, hopOld, $hp:ident, upd_apply] at h1 h2 h3 h4 h5 h6 h7 h8 ⊢
        try omega)) ?_ ?_ ?_ ?_ ?_
  st_rest $hp))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem inv_step_0_33 (h : Inv s) (k : Fin n) (v : Nat)
    (hlo : 0 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 33) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 0 .. 33 with hp
  · omega
  · lc_k hp   -- 0
  · lc_k hp   -- 1
  · lc_k hp   -- 2
  · have hk := h.cpu k   -- 3
    have hself := hk.self (by omega)
    have hidk := h.ids k
    have hkn := k.isLt
    step_simp hp prog_eq
    have hne : ∀ c : Fin n, c ≠ k → (s.cpu c).id + 1 ≠ (s.cpu k).l "self" := fun c hck => by
      rw [hself, h.ids c, hidk]; intro e; exact hck (Fin.ext (by omega))
    refine h.wr k _ _ rfl (fun y => by simp [Store.set_def]) ?_
      (fun c hck => (h.cpu c).frame (fun y => by simp [Store.set_def])
        (fun y _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
        (fun _ => by simp [Store.set_def, hne c hck])
        (fun a => by simpa [Store.set_def, hne c hck] using a)
        (fun _ u _ => by simp [Store.set_def]))
      (by ch_keep hp)
      (fun u a _ => by simpa [Store.set_def] using a)
      (fun u a hu => by
        have : u ≠ (s.cpu k).l "self" := by rw [hself, hidk]; exact hu
        simpa [Store.set_def, this] using a)
      (by pin_c hp) (by simp [pinning, hp, upd_apply]) (by simp [hp, upd_apply])
      (by simp [hp, upd_apply])
      (fun t ht => by simpa [Store.set_def] using h.onDead t ht)
    cpu_close hp
  · lb_k hp   -- 4
    · lc_fin hp
    · simp at hc
  · lc_k hp   -- 5
  · lb_k hp   -- 6
    · lc_fin hp
    · lc_fin hp
  · lc_k hp   -- 7
    intro _
    simp only [upd_same, NLOCKS]
    by_cases hv : v < 3 <;> simp [hv]
  · lc_k hp   -- 8
    intro _ _
    have := hk.lChosen hp
    simp [upd_apply, NLOCKS] at this ⊢; omega
  · lb_k hp   -- 9
    · have hlt : (s.cpu k).l "top" < (s.cpu k).l "l" := of_decide_eq_true hc
      lc_fin hp
    · lc_fin hp
  · lb_k hp   -- 10
    · lc_fin hp
    · simp at hc
  · have hk := h.cpu k   -- 11
    have hself := hk.self (by omega)
    have hidk := h.ids k
    have hkn := k.isLt
    have hla := hk.lAbove (by omega)
    by_cases h0 : s.g "owner" ((s.cpu k).l "l") = 0
    · step_simp hp prog_eq
      simp only [h0, ↓reduceIte]
      refine h.mk' k _ _ rfl ?_ (fun c hck => (h.cpu c).frame (fun y => ?_)
          (fun y _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
          (fun _ => by simp [Store.set_def]) (fun a => by simpa [Store.set_def] using a)
          (fun _ u _ => by simp [Store.set_def]))
        (by ch_keep hp)
        (h.pinned.own k _ _ (fun u => by simp [Store.set_def])
          (fun t b ht hb => Or.inl (by
            have : b ≠ (s.cpu k).l "l" := fun e => ht (by rw [← hb, e, h0])
            simp [Store.set_def, this, hb]))
          (fun _ => ⟨Or.inr (by simp [tranWin]), by simp [upd_apply]⟩) (by simp [pinning, hp]))
        (h.popped.keep k _ _ (fun u a _ => by simpa [Store.set_def] using a)
          (fun u a _ => by simpa [Store.set_def] using a) (by simp [hp, upd_apply])
          (by simp [hp, upd_apply]))
        (fun t ht => by simpa [Store.set_def] using h.onDead t ht) (fun y => ?_)
      · cpu_close hp
        · intro hne _
          have hne' : (s.cpu k).l "top" ≠ 0 := by simpa [upd_apply] using hne
          have ht := hk.topOwned hne' (by omega)
          have hx : (s.cpu k).l "top" ≠ (s.cpu k).l "l" := by omega
          simp [Store.set_def, upd_apply, hx, ht]
        · intro y hy
          by_cases e : y = (s.cpu k).l "l"
          · exact Or.inr ⟨by simp [pushing, upd_apply], by simp [upd_apply, e]⟩
          · left
            have hy' : s.g "owner" y = (s.cpu k).id + 1 := by simpa [Store.set_def, e] using hy
            rcases hk.ownsBelow y hy' with a | a
            · simpa [upd_apply] using a
            · exfalso; have := a.1; simp [pushing, hp] at this
        · intro y hy hle
          have hle' : y ≤ (s.cpu k).l "top" := by simpa [upd_apply] using hle
          have e : y ≠ (s.cpu k).l "l" := by omega
          have hy' : s.g "owner" y = (s.cpu k).id + 1 := by simpa [Store.set_def, e] using hy
          obtain ⟨a1, a2, a3⟩ := hk.stackOK y hy' hle'
          have eb : s.g "below" y ≠ (s.cpu k).l "l" := by omega
          refine ⟨by simpa [Store.set_def] using a1, fun hb => ?_, fun z hz hlt => ?_⟩
          · have := a2 (by simpa [Store.set_def] using hb)
            simp [Store.set_def, eb, this]
          · have ez : z ≠ (s.cpu k).l "l" := by omega
            have := a3 z (by simpa [Store.set_def, ez] using hz) hlt
            simpa [Store.set_def] using this
      · have hne : (s.cpu k).id ≠ (s.cpu c).id := by
          rw [h.ids c, hidk]; intro e; exact hck (Fin.ext (by omega))
        by_cases e : y = (s.cpu k).l "l"
        · simp [Store.set_def, e, hself, hne, h0]
        · simp [Store.set_def, e]
      · by_cases e : y = (s.cpu k).l "l"
        · simp [Store.set_def, e, hself]; omega
        · simpa [Store.set_def, e] using h.ownerRange y
    · step_simp hp prog_eq
      simp only [h0, ↓reduceIte]
      lc_fin hp
      intro y hy
      rcases hk.ownsBelow y hy with a | a
      · exact Or.inl (by simpa [upd_apply] using a)
      · exfalso; have := a.1; simp [pushing, hp] at this
  · lb_k hp   -- 12
    · have hold : (s.cpu k).l "old" = 0 := by simpa using hc
      have hpu : pushing (s.cpu k) := Or.inl ⟨by omega, hold⟩
      lc_fin hp
      · intro _; simpa [upd_apply] using hk.won hpu
      · intro y hy
        rcases hk.ownsBelow y hy with a | a
        · exact Or.inl a
        · exact Or.inr ⟨by simp [pushing], a.2⟩
    · have hold : (s.cpu k).l "old" ≠ 0 := by simpa using hc
      lc_fin hp
      intro y hy
      rcases hk.ownsBelow y hy with a | a
      · exact Or.inl a
      · exfalso
        have := a.1
        simp [pushing, hp] at this
        exact hold this
  · have hk := h.cpu k   -- 13
    have hw := hk.won (by unfold pushing; omega)
    have hla := hk.lAbove (by omega)
    have hidk := h.ids k
    step_simp hp prog_eq
    refine h.wr k _ _ rfl (fun y => by simp [Store.set_def]) ?_
      (fun c hck => (h.cpu c).frame (fun y => by simp [Store.set_def]) (fun y hy => ?_)
        (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
        (fun a => by simpa [Store.set_def] using a) (fun _ u _ => by simp [Store.set_def]))
      (by ch_keep hp) (fun u a _ => by simpa [Store.set_def] using a)
      (fun u a _ => by simpa [Store.set_def] using a)
      (by pin_c hp) (by simp [pinning, hp, upd_apply]) (by simp [hp, upd_apply])
      (by simp [hp, upd_apply])
      (fun t ht => by simpa [Store.set_def] using h.onDead t ht)
    · cpu_close hp
      intro y hy hle
      have hy' : s.g "owner" y = (s.cpu k).id + 1 := by simpa [Store.set_def] using hy
      have hle' : y ≤ (s.cpu k).l "top" := by simpa [upd_apply] using hle
      have hne : y ≠ (s.cpu k).l "l" := by omega
      simpa [Store.set_def, hne, upd_apply] using hk.stackOK y hy' hle'
    · have hne : y ≠ (s.cpu k).l "l" := fun e => by
        rw [e, hw, h.ids c, hidk] at hy
        exact hck (Fin.ext (by omega))
      simp [Store.set_def, hne]
  · have hk0 := h.cpu k   -- 14
    have hw := hk0.won (by unfold pushing; omega)
    have hpu := hk0.pushed (Or.inl hp)
    have hla := hk0.lAbove (by omega)
    lc_k hp
    · have hlr := hk0.lRange (by omega) (by omega)
      simpa [upd_apply] using hlr.2
    · intro y hy
      left
      rcases hk.ownsBelow y hy with a | a
      · simp [upd_apply]; omega
      · simp [upd_apply]; omega
    · intro y hy hle
      by_cases e : y = (s.cpu k).l "l"
      · subst e
        rw [hpu]
        refine ⟨hla, fun hne => hk.topOwned hne (by omega), fun z hz hlt => ?_⟩
        rcases hk.ownsBelow z hz with a | a
        · exact a
        · omega
      · have hyt : y ≤ (s.cpu k).l "top" := by
          rcases hk.ownsBelow y hy with a | a
          · exact a
          · exact absurd a.2 e
        exact hk.stackOK y hy hyt
  · lc_k hp   -- 15
  · exact absurd hp (by have := (h.cpu k).dead; omega)   -- 16
  · lc_k hp   -- 17
  · lc_k hp   -- 18
  · draw_k hp   -- 19
  · lc_k hp   -- 20
  · lb_k hp   -- 21
    · lc_fin hp
    · enter_k hp
  · lc_k hp   -- 22
  · lc_k hp   -- 23
  · lc_k hp   -- 24
  · have hk := h.cpu k   -- 25
    have hself := hk.self (by omega)
    have hidk := h.ids k
    have hkn := k.isLt
    have hla := hk.lAbove (by omega)
    by_cases h0 : s.g "owner" ((s.cpu k).l "l") = 0
    · step_simp hp prog_eq
      simp only [h0, ↓reduceIte]
      refine h.mk' k _ _ rfl ?_ (fun c hck => (h.cpu c).frame (fun y => ?_)
          (fun y _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
          (fun _ => by simp [Store.set_def]) (fun a => by simpa [Store.set_def] using a)
          (fun _ u _ => by simp [Store.set_def]))
        (by ch_keep hp)
        (h.pinned.own k _ _ (fun u => by simp [Store.set_def])
          (fun t b ht hb => Or.inl (by
            have : b ≠ (s.cpu k).l "l" := fun e => ht (by rw [← hb, e, h0])
            simp [Store.set_def, this, hb]))
          (fun _ => ⟨Or.inr (by simp [tranWin]), by simp [upd_apply]⟩) (by simp [pinning, hp]))
        (h.popped.keep k _ _ (fun u a _ => by simpa [Store.set_def] using a)
          (fun u a _ => by simpa [Store.set_def] using a) (by simp [hp, upd_apply])
          (by simp [hp, upd_apply]))
        (fun t ht => by simpa [Store.set_def] using h.onDead t ht) (fun y => ?_)
      · cpu_close hp
        · intro hne _
          have hne' : (s.cpu k).l "top" ≠ 0 := by simpa [upd_apply] using hne
          have ht := hk.topOwned hne' (by omega)
          have hx : (s.cpu k).l "top" ≠ (s.cpu k).l "l" := by omega
          simp [Store.set_def, upd_apply, hx, ht]
        · intro y hy
          by_cases e : y = (s.cpu k).l "l"
          · exact Or.inr ⟨by simp [pushing, upd_apply], by simp [upd_apply, e]⟩
          · left
            have hy' : s.g "owner" y = (s.cpu k).id + 1 := by simpa [Store.set_def, e] using hy
            rcases hk.ownsBelow y hy' with a | a
            · simpa [upd_apply] using a
            · exfalso; have := a.1; simp [pushing, hp] at this
        · intro y hy hle
          have hle' : y ≤ (s.cpu k).l "top" := by simpa [upd_apply] using hle
          have e : y ≠ (s.cpu k).l "l" := by omega
          have hy' : s.g "owner" y = (s.cpu k).id + 1 := by simpa [Store.set_def, e] using hy
          obtain ⟨a1, a2, a3⟩ := hk.stackOK y hy' hle'
          have eb : s.g "below" y ≠ (s.cpu k).l "l" := by omega
          refine ⟨by simpa [Store.set_def] using a1, fun hb => ?_, fun z hz hlt => ?_⟩
          · have := a2 (by simpa [Store.set_def] using hb)
            simp [Store.set_def, eb, this]
          · have ez : z ≠ (s.cpu k).l "l" := by omega
            have := a3 z (by simpa [Store.set_def, ez] using hz) hlt
            simpa [Store.set_def] using this
      · have hne : (s.cpu k).id ≠ (s.cpu c).id := by
          rw [h.ids c, hidk]; intro e; exact hck (Fin.ext (by omega))
        by_cases e : y = (s.cpu k).l "l"
        · simp [Store.set_def, e, hself, hne, h0]
        · simp [Store.set_def, e]
      · by_cases e : y = (s.cpu k).l "l"
        · simp [Store.set_def, e, hself]; omega
        · simpa [Store.set_def, e] using h.ownerRange y
    · step_simp hp prog_eq
      simp only [h0, ↓reduceIte]
      lc_fin hp
      intro y hy
      rcases hk.ownsBelow y hy with a | a
      · exact Or.inl (by simpa [upd_apply] using a)
      · exfalso; have := a.1; simp [pushing, hp] at this
  · lb_k hp   -- 26
    · have hold : (s.cpu k).l "old" = 0 := by simpa using hc
      have hpu : pushing (s.cpu k) := Or.inl ⟨by omega, hold⟩
      lc_fin hp
      · intro _; simpa [upd_apply] using hk.won hpu
      · intro y hy
        rcases hk.ownsBelow y hy with a | a
        · exact Or.inl a
        · exact Or.inr ⟨by simp [pushing], a.2⟩
    · have hold : (s.cpu k).l "old" ≠ 0 := by simpa using hc
      lc_fin hp
      intro y hy
      rcases hk.ownsBelow y hy with a | a
      · exact Or.inl a
      · exfalso
        have := a.1
        simp [pushing, hp] at this
        exact hold this
  · serve_k hp   -- 27
  · lc_k hp   -- 28
  · have hk := h.cpu k   -- 29
    have hw := hk.won (by unfold pushing; omega)
    have hla := hk.lAbove (by omega)
    have hidk := h.ids k
    step_simp hp prog_eq
    refine h.wr k _ _ rfl (fun y => by simp [Store.set_def]) ?_
      (fun c hck => (h.cpu c).frame (fun y => by simp [Store.set_def]) (fun y hy => ?_)
        (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
        (fun a => by simpa [Store.set_def] using a) (fun _ u _ => by simp [Store.set_def]))
      (by ch_keep hp) (fun u a _ => by simpa [Store.set_def] using a)
      (fun u a _ => by simpa [Store.set_def] using a)
      (by pin_c hp) (by simp [pinning, hp, upd_apply]) (by simp [hp, upd_apply])
      (by simp [hp, upd_apply])
      (fun t ht => by simpa [Store.set_def] using h.onDead t ht)
    · cpu_close hp
      intro y hy hle
      have hy' : s.g "owner" y = (s.cpu k).id + 1 := by simpa [Store.set_def] using hy
      have hle' : y ≤ (s.cpu k).l "top" := by simpa [upd_apply] using hle
      have hne : y ≠ (s.cpu k).l "l" := by omega
      simpa [Store.set_def, hne, upd_apply] using hk.stackOK y hy' hle'
    · have hne : y ≠ (s.cpu k).l "l" := fun e => by
        rw [e, hw, h.ids c, hidk] at hy
        exact hck (Fin.ext (by omega))
      simp [Store.set_def, hne]
  · have hk0 := h.cpu k   -- 30
    have hw := hk0.won (by unfold pushing; omega)
    have hpu := hk0.pushed (Or.inr hp)
    have hla := hk0.lAbove (by omega)
    lc_k hp
    · have hlr := hk0.lRange (by omega) (by omega)
      simpa [upd_apply] using hlr.2
    · intro y hy
      left
      rcases hk.ownsBelow y hy with a | a
      · simp [upd_apply]; omega
      · simp [upd_apply]; omega
    · intro y hy hle
      by_cases e : y = (s.cpu k).l "l"
      · subst e
        rw [hpu]
        refine ⟨hla, fun hne => hk.topOwned hne (by omega), fun z hz hlt => ?_⟩
        rcases hk.ownsBelow z hz with a | a
        · exact a
        · omega
      · have hyt : y ≤ (s.cpu k).l "top" := by
          rcases hk.ownsBelow y hy with a | a
          · exact a
          · exact absurd a.2 e
        exact hk.stackOK y hy hyt
  · lc_k hp   -- 31
  · exact absurd hp (by have := (h.cpu k).dead; omega)   -- 32
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem inv_step_33_66 (h : Inv s) (hLO : ∀ b, s.g "inh" b ≠ 0 → Cand s (s.g "inh" b) b)
    (k : Fin n) (v : Nat)
    (hlo : 33 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 66) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 33 .. 66 with hp
  · omega
  · have hk := h.cpu k   -- 33
    have hself := hk.self (by omega)
    have hidk := h.ids k
    have hkn := k.isLt
    have hon0k : s.g "on" ((s.cpu k).l "self") = 0 := by
      rw [hself]
      exact Classical.byContradiction fun hne => by
        have := (hk.asleepAbove hne).1; unfold blocking at this; omega
    step_simp hp prog_eq
    have hne : ∀ c : Fin n, c ≠ k → (s.cpu c).id + 1 ≠ (s.cpu k).l "self" := fun c hck => by
      rw [hself, h.ids c, hidk]; intro e; exact hck (Fin.ext (by omega))
    refine h.wr k _ _ rfl (fun y => by simp [Store.set_def]) ?_
      (fun c hck => (h.cpu c).frame (fun y => by simp [Store.set_def])
        (fun y _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def, hne c hck])
        (fun _ => by simp [Store.set_def])
        (fun a => by simpa [Store.set_def] using a)
        (fun hr u hu => by
          have hl := ((h.cpu c).relL (by unfold rel at hr; omega)).2
          have : u ≠ (s.cpu k).l "self" := fun e => hl (by rw [← hu, e, hon0k])
          simp [Store.set_def, this]))
      (by ch_keep hp)
      (fun u a hu => by
        have : u ≠ (s.cpu k).l "self" := by rw [hself, hidk]; exact hu
        simpa [Store.set_def, this] using a)
      (fun u a _ => by simpa [Store.set_def] using a)
      (by pin_c hp) (by simp [pinning, hp, upd_apply]) (by simp [hp, upd_apply])
      (by simp [hp, upd_apply])
      (fun t ht => by
        have : t ≠ (s.cpu k).l "self" := by rw [hself, hidk]; omega
        simpa [Store.set_def, this] using h.onDead t ht)
    cpu_close hp
  · lc_k hp   -- 34
  · lc_k hp   -- 35
  · lc_k hp   -- 36
  · lb_k hp   -- 37
    · lc_fin hp
    · lc_fin hp
  · lc_k hp   -- 38
  · exact absurd hp (by have := (h.cpu k).dead; omega)   -- 39
  · lc_k hp   -- 40
  · lc_k hp   -- 41
  · lc_k hp   -- 42
  · lc_k hp   -- 43
  · lc_k hp   -- 44
  · lc_k hp   -- 45
  · lb_k hp   -- 46
    · lc_fin hp
    · lc_fin hp
  · lc_k hp   -- 47
  · lc_k hp   -- 48
  · lb_k hp   -- 49
    · lc_fin hp
    · lc_fin hp
  · lc_k hp   -- 50
  · lc_k hp   -- 51
  · exact absurd hp (by have := (h.cpu k).dead; omega)   -- 52
  · lc_k hp   -- 53
  · lc_k hp   -- 54
  · lc_k hp   -- 55
  · lc_k hp   -- 56
  · lc_k hp   -- 57
  · have hlr := (h.cpu k).lRange (by omega) (by omega)   -- 58
    lc_k hp
  · lb_k hp   -- 59
    · lc_fin hp
    · lc_fin hp
  · have hk := h.cpu k   -- 60
    step_simp hp prog_eq
    lc_p hp
    · intro _ _; exact Or.inr (Or.inl rfl)
    cpu_close hp
  · lb_k hp   -- 61
    · lc_fin hp
    · lc_fin hp
  · have hk := h.cpu k   -- 62
    step_simp hp prog_eq
    lc_p hp
    · intro _ hne
      have hne' : s.g "inh" ((s.cpu k).l "x") ≠ 0 := by simpa [upd_apply] using hne
      refine Or.inr ?_
      simp only [upd_apply, String.reduceEq, ↓reduceIte]
      exact Cand.keep (hLO _ hne') h.ids k _ s.g (fun _ => rfl) (fun _ a _ => a) (fun e3 _ _ => by
        exfalso; unfold relWin tranWin at e3; omega)
    cpu_close hp
  · lc_k hp   -- 63
  · lb_k hp   -- 64
    · lc_fin hp
    · lc_fin hp
  · lb_k hp   -- 65
    · have hne : (s.cpu k).l "x" ≠ (s.cpu k).l "l" := by simpa using hc
      lc_fin hp
    · lc_fin hp
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem inv_step_66_99 (h : Inv s) (k : Fin n) (v : Nat)
    (hlo : 66 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 99) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 66 .. 99 with hp
  · omega
  · lc_k hp   -- 66
  · serve_k hp   -- 67
  · lc_k hp   -- 68
  · lc_k hp   -- 69
  · lc_k hp   -- 70
  · exact absurd hp (by have := (h.cpu k).dead; omega)   -- 71
  · lc_k hp   -- 72
  · lb_k hp   -- 73
    · lc_fin hp
    · lc_fin hp
  · lc_k hp   -- 74
  · lb_k hp   -- 75
    · lc_fin hp
    · lc_fin hp
  · lc_k hp   -- 76
  · lb_k hp   -- 77
    · lc_fin hp
    · lc_fin hp
  · lc_k hp   -- 78
  · lc_k hp   -- 79
  · lc_k hp   -- 80
  · lc_k hp   -- 81
  · lc_k hp   -- 82
  · lc_k hp   -- 83
  · lc_k hp   -- 84
  · lc_k hp   -- 85
  · lb_k hp   -- 86
    · lc_fin hp
    · lc_fin hp
  · lc_k hp   -- 87
  · lc_k hp   -- 88
  · exact absurd hp (by have := (h.cpu k).dead; omega)   -- 89
  · lb_k hp   -- 90
    · lc_fin hp
    · lc_fin hp
  · lc_k hp   -- 91
  · lc_k hp   -- 92
  · lc_k hp   -- 93
  · lc_k hp   -- 94
  · lc_k hp   -- 95
  · lb_k hp   -- 96
    · lc_fin hp
    · lc_fin hp
  · lc_k hp   -- 97
  · lc_k hp   -- 98
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem inv_step_99_132 (h : Inv s) (k : Fin n) (v : Nat)
    (hlo : 99 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 132) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 99 .. 132 with hp
  · omega
  · lc_k hp   -- 99
  · lc_k hp   -- 100
  · lc_k hp   -- 101
  · lc_k hp   -- 102
  · lb_k hp   -- 103
    · lc_fin hp
    · lc_fin hp
  · lc_k hp   -- 104
  · lb_k hp   -- 105
    · lc_fin hp
    · lc_fin hp
  · lc_k hp   -- 106
  · exact absurd hp (by have := (h.cpu k).dead; omega)   -- 107
  · lc_k hp   -- 108
  · lc_k hp   -- 109
  · lc_k hp   -- 110
  · lc_k hp   -- 111
  · lc_k hp   -- 112
  · lc_k hp   -- 113
  · lc_k hp   -- 114
  · lb_k hp   -- 115
    · lc_fin hp
    · lc_fin hp
  · lc_k hp   -- 116
  · lc_k hp   -- 117
  · exact absurd hp (by have := (h.cpu k).dead; omega)   -- 118
  · lb_k hp   -- 119
    · lc_fin hp
    · lc_fin hp
  · lc_k hp   -- 120
  · lc_k hp   -- 121
  · lc_k hp   -- 122
  · lc_k hp   -- 123
  · lc_k hp   -- 124
  · lb_k hp   -- 125
    · lc_fin hp
    · lc_fin hp
  · lc_k hp   -- 126
  · lc_k hp   -- 127
  · lc_k hp   -- 128
  · lc_k hp   -- 129
  · lc_k hp   -- 130
  · lc_k hp   -- 131
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem inv_step_132_165 (h : Inv s) (k : Fin n) (v : Nat)
    (hlo : 132 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 165) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 132 .. 165 with hp
  · omega
  · lc_k hp   -- 132
  · have hpin := h.pinned k (by unfold pinning; omega)   -- 133
    have hx := (h.cpu k).xAbove (by omega)
    lc_k hp
    intro _
    simp only [upd_apply, String.reduceEq, ↓reduceIte]
    by_cases h0 : s.g "on" ((s.cpu k).l "o") = 0
    · exact Or.inl h0
    · right
      have ho : (s.cpu k).l "o" ≠ 0 := fun e => h0 (by rw [e]; exact h.onDead 0 (Or.inl rfl))
      have key : ∀ c2 : Fin n, c2.val + 1 = (s.cpu k).l "o" →
          blocking (s.cpu c2) ∧ s.g "on" ((s.cpu k).l "o") = (s.cpu c2).l "l" := fun c2 e => by
        have := (h.cpu c2).asleepAbove (by rw [h.ids c2, e]; exact h0)
        rw [h.ids c2, e] at this; exact this
      rcases hpin ho with a | ⟨c2, e1, e2, e3⟩
      · have hor := h.ownerRange ((s.cpu k).l "x")
        rw [a] at hor
        obtain ⟨hb, hl⟩ := key ⟨(s.cpu k).l "o" - 1, by omega⟩ (by show _ - 1 + 1 = _; omega)
        have hc2 := h.cpu ⟨(s.cpu k).l "o" - 1, by omega⟩
        have hla := hc2.lAbove (by unfold blocking at hb; omega)
        have hlr := hc2.lRange (by unfold blocking at hb; omega) (by unfold blocking at hb; omega)
        have hob := hc2.ownsBelow ((s.cpu k).l "x") (by
          rw [h.ids]; show _ = _ - 1 + 1; omega)
        rw [hl]
        rcases hob with b | b
        · omega
        · exfalso; have := b.1; unfold pushing at this; unfold blocking at hb; omega
      · exfalso
        obtain ⟨hb, hl⟩ := key c2 e1
        unfold blocking at hb
        rcases e3 with e3 | e3
        · unfold relWin at e3; omega
        · unfold tranWin at e3
          have hz : (s.cpu c2).pc ≤ 41 := by
            rcases e3 with ⟨_, _, a3⟩ | a | a | a | a
            · exact absurd (by rw [h.ids c2, e1] at a3; exact a3) h0
            · omega
            · omega
            · omega
            · omega
          have e := h.chains.one c2 k _ (Or.inl ⟨Or.inl (Or.inr ⟨by omega, by omega⟩), e2.symm⟩)
            (pinning_holds (by unfold pinning; omega))
          rw [e] at hz; omega
  · lb_k hp   -- 134
    · have hne : (s.cpu k).l "x" ≠ (s.cpu k).l "l" := by simpa using hc
      lc_fin hp
    · lc_fin hp
  · lc_k hp   -- 135
  · serve_k hp   -- 136
  · lc_k hp   -- 137
  · lc_k hp   -- 138
  · lb_k hp   -- 139
    · lc_fin hp
    · have hne : (s.cpu k).l "l2" ≠ 0 := by simpa using hc
      lc_fin hp
  · lc_k hp   -- 140
  · exact absurd hp (by have := (h.cpu k).dead; omega)   -- 141
  · lc_k hp   -- 142
  · lc_k hp   -- 143
  · draw_k hp   -- 144
  · lc_k hp   -- 145
  · lb_k hp   -- 146
    · lc_fin hp
    · enter_k hp
  · lc_k hp   -- 147
  · lc_k hp   -- 148
  · lc_k hp   -- 149
  · lc_k hp   -- 150
  · lb_k hp   -- 151
    · lc_fin hp
    · lc_fin hp
  · serve_k hp   -- 152
  · lc_k hp   -- 153
  · lc_k hp   -- 154
  · exact absurd hp (by have := (h.cpu k).dead; omega)   -- 155
  · lc_k hp   -- 156
  · lb_k hp   -- 157
    · lc_fin hp
    · lc_fin hp
  · lc_k hp   -- 158
  · serve_k hp   -- 159
  · lc_k hp   -- 160
  · lc_k hp   -- 161
  · lc_k hp   -- 162
  · have hx := (h.cpu k).xAbove (by omega)   -- 163
    have hl2 := (h.cpu k).l2Above (by omega)
    have hl2p := (h.cpu k).l2Pos (by omega)
    lc_k hp
  · lc_k hp   -- 164
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem inv_step_165_198 (h : Inv s) (k : Fin n) (v : Nat)
    (hlo : 165 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 198) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 165 .. 198 with hp
  · omega
  · have hk := h.cpu k   -- 165
    have hself := hk.self (by omega)
    have hidk := h.ids k
    have hkn := k.isLt
    step_simp hp prog_eq
    have hne : ∀ c : Fin n, c ≠ k → (s.cpu c).id + 1 ≠ (s.cpu k).l "self" := fun c hck => by
      rw [hself, h.ids c, hidk]; intro e; exact hck (Fin.ext (by omega))
    refine h.wr k _ _ rfl (fun y => by simp [Store.set_def]) ?_
      (fun c hck => (h.cpu c).frame (fun y => by simp [Store.set_def])
        (fun y _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
        (fun _ => by simp [Store.set_def, hne c hck])
        (fun a => by simpa [Store.set_def, hne c hck] using a)
        (fun _ u _ => by simp [Store.set_def]))
      (by ch_keep hp)
      (fun u a _ => by simpa [Store.set_def] using a)
      (fun u a hu => by
        have : u ≠ (s.cpu k).l "self" := by rw [hself, hidk]; exact hu
        simpa [Store.set_def, this] using a)
      (by pin_c hp) (by simp [pinning, hp, upd_apply]) (by simp [hp, upd_apply])
      (by simp [hp, upd_apply])
      (fun t ht => by simpa [Store.set_def] using h.onDead t ht)
    cpu_close hp
  · lc_k hp   -- 166
  · serve_k hp   -- 167
  · lc_k hp   -- 168
  · lc_k hp   -- 169
    intro _ hne
    have hs := hk.self (by omega)
    have hne' : s.g "state" ((s.cpu k).l "self") ≠ 0 := by simpa [upd_apply] using hne
    rw [hs] at hne'
    exact ⟨Classical.byContradiction fun h0 => hne' (hk.sleepSt (by omega) h0), hne'⟩
  · lb_k hp   -- 170
    · lc_fin hp
    · have hne : (s.cpu k).l "st" ≠ 0 := by simpa using hc
      have hso := hk.stOn (Or.inl hp) hne
      have hstn : s.g "state" (k.val + 1) ≠ 0 := by have := hso.2; rw [h.ids k] at this; exact this
      lc_fin hp
  · lc_k hp   -- 171
  · lc_k hp   -- 172
    intro _ hne
    have hs := hk.self (by omega)
    have hne' : s.g "state" ((s.cpu k).l "self") ≠ 0 := by simpa [upd_apply] using hne
    rw [hs] at hne'
    exact ⟨Classical.byContradiction fun h0 => hne' (hk.sleepSt (by omega) h0), hne'⟩
  · lc_k hp   -- 173
  · have hk := h.cpu k   -- 174
    have hself := hk.self (by omega)
    have hidk := h.ids k
    have hkn := k.isLt
    have hon0k : s.g "on" ((s.cpu k).l "self") = 0 := by
      rw [hself]
      exact hk.woke (by omega)
    step_simp hp prog_eq
    have hne : ∀ c : Fin n, c ≠ k → (s.cpu c).id + 1 ≠ (s.cpu k).l "self" := fun c hck => by
      rw [hself, h.ids c, hidk]; intro e; exact hck (Fin.ext (by omega))
    refine h.wr k _ _ rfl (fun y => by simp [Store.set_def]) ?_
      (fun c hck => (h.cpu c).frame (fun y => by simp [Store.set_def])
        (fun y _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def, hne c hck])
        (fun _ => by simp [Store.set_def])
        (fun a => by simpa [Store.set_def] using a)
        (fun hr u hu => by
          have hl := ((h.cpu c).relL (by unfold rel at hr; omega)).2
          have : u ≠ (s.cpu k).l "self" := fun e => hl (by rw [← hu, e, hon0k])
          simp [Store.set_def, this]))
      (by ch_keep hp)
      (fun u a hu => by
        have : u ≠ (s.cpu k).l "self" := by rw [hself, hidk]; exact hu
        simpa [Store.set_def, this] using a)
      (fun u a _ => by simpa [Store.set_def] using a)
      (by pin_c hp) (by simp [pinning, hp, upd_apply]) (by simp [hp, upd_apply])
      (by simp [hp, upd_apply])
      (fun t ht => by
        have : t ≠ (s.cpu k).l "self" := by rw [hself, hidk]; omega
        simpa [Store.set_def, this] using h.onDead t ht)
    cpu_close hp
  · have hk := h.cpu k   -- 175
    have hself := hk.self (by omega)
    have hidk := h.ids k
    have hkn := k.isLt
    step_simp hp prog_eq
    have hne : ∀ c : Fin n, c ≠ k → (s.cpu c).id + 1 ≠ (s.cpu k).l "self" := fun c hck => by
      rw [hself, h.ids c, hidk]; intro e; exact hck (Fin.ext (by omega))
    refine h.wr k _ _ rfl (fun y => by simp [Store.set_def]) ?_
      (fun c hck => (h.cpu c).frame (fun y => by simp [Store.set_def])
        (fun y _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
        (fun _ => by simp [Store.set_def, hne c hck])
        (fun a => by simpa [Store.set_def, hne c hck] using a)
        (fun _ u _ => by simp [Store.set_def]))
      (by ch_keep hp)
      (fun u a _ => by simpa [Store.set_def] using a)
      (fun u a hu => by
        have : u ≠ (s.cpu k).l "self" := by rw [hself, hidk]; exact hu
        simpa [Store.set_def, this] using a)
      (by pin_c hp) (by simp [pinning, hp, upd_apply]) (by simp [hp, upd_apply])
      (by simp [hp, upd_apply])
      (fun t ht => by simpa [Store.set_def] using h.onDead t ht)
    cpu_close hp
  · lc_k hp   -- 176
  · lc_k hp   -- 177
  · lc_k hp   -- 178
  · lb_k hp   -- 179
    · lc_fin hp
    · have hne : (s.cpu k).l "top" ≠ 0 := by simpa using hc
      lc_fin hp
  · lc_k hp   -- 180
  · lc_k hp   -- 181
  · lc_k hp   -- 182
    intro _
    have hr := hk.relL (by omega)
    have ho := hk.topOwned (by rw [← hr.1]; exact hr.2) (by omega)
    have := hk.stackOK ((s.cpu k).l "l") (by rw [hr.1]; exact ho) (by rw [hr.1]; exact Nat.le_refl _)
    simpa [upd_apply] using this
  · have hk := h.cpu k   -- 183
    have hidk := h.ids k
    have hkn := k.isLt
    have hr := hk.relL (by omega)
    have hto := hk.topOwned (by rw [← hr.1]; exact hr.2) (by omega)
    have hnb := hk.nbOK (by omega)
    step_simp hp prog_eq
    refine h.mk' k _ _ rfl ?_ (fun c hck => (h.cpu c).frame (fun y => ?_)
        (fun y _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
        (fun _ => by simp [Store.set_def]) (fun a => by simpa [Store.set_def] using a)
        (fun _ u _ => by simp [Store.set_def]))
      (by ch_keep hp)
      (h.pinned.own k _ _ (fun u => by simp [Store.set_def])
        (fun t b ht hb => by
          by_cases e : b = (s.cpu k).l "l"
          · right
            refine ⟨?_, by simp [upd_apply, e], by simp [relWin]⟩
            rw [← hb, e, hr.1, hto, hidk]
          · left; simp [Store.set_def, e, hb])
        (fun hw => by exfalso; unfold relWin tranWin at hw; omega) (by simp [pinning]))
      (h.popped.keep k _ _ (fun u a _ => by simpa [Store.set_def] using a)
        (fun u a _ => by simpa [Store.set_def] using a) (by simp [hp, upd_apply])
        (by simp [hp, upd_apply]))
      (fun t ht => by simpa [Store.set_def] using h.onDead t ht) (fun y => ?_)
    · cpu_close hp
      · intro y hy
        by_cases e : y = (s.cpu k).l "l"
        · simp [Store.set_def, e] at hy
        · left
          have hy' : s.g "owner" y = (s.cpu k).id + 1 := by simpa [Store.set_def, e] using hy
          rcases hk.ownsBelow y hy' with a | a
          · simpa [upd_apply] using a
          · exfalso; have := a.1; simp [pushing, hp] at this
      · intro y hy hle
        have hle' : y ≤ (s.cpu k).l "top" := by simpa [upd_apply] using hle
        by_cases e : y = (s.cpu k).l "l"
        · simp [Store.set_def, e] at hy
        · have hy' : s.g "owner" y = (s.cpu k).id + 1 := by simpa [Store.set_def, e] using hy
          obtain ⟨a1, a2, a3⟩ := hk.stackOK y hy' hle'
          have eb : s.g "below" y ≠ (s.cpu k).l "l" := by omega
          refine ⟨by simpa [Store.set_def] using a1, fun hb => ?_, fun z hz hlt => ?_⟩
          · have := a2 (by simpa [Store.set_def] using hb)
            simp [Store.set_def, eb, this]
          · have ez : z ≠ (s.cpu k).l "l" := by omega
            have := a3 z (by simpa [Store.set_def, ez] using hz) hlt
            simpa [Store.set_def] using this
      · intro _
        have enb : (s.cpu k).l "nb" ≠ (s.cpu k).l "l" := by omega
        refine ⟨by simpa [upd_apply] using hnb.1, fun hb => ?_, fun z hz hlt => ?_⟩
        · have := hnb.2.1 (by simpa [upd_apply] using hb)
          simp [Store.set_def, upd_apply, enb, this]
        · have hlt' : z < (s.cpu k).l "l" := by simpa [upd_apply] using hlt
          have ez : z ≠ (s.cpu k).l "l" := by omega
          have := hnb.2.2 z (by simpa [Store.set_def, ez] using hz) hlt'
          simpa [upd_apply] using this
    · have hne : (s.cpu k).id + 1 ≠ (s.cpu c).id + 1 := by
        rw [h.ids c, hidk]; intro e; exact hck (Fin.ext (by omega))
      by_cases e : y = (s.cpu k).l "l"
      · have : s.g "owner" ((s.cpu k).l "l") ≠ (s.cpu c).id + 1 := by rw [hr.1, hto]; exact hne
        simp [Store.set_def, e, this]
      · simp [Store.set_def, e]
    · by_cases e : y = (s.cpu k).l "l"
      · simp [Store.set_def, e]
      · simpa [Store.set_def, e] using h.ownerRange y
  · lc_k hp   -- 184
  · lc_k hp   -- 185
  · draw_k hp   -- 186
  · lc_k hp   -- 187
  · lb_k hp   -- 188
    · lc_fin hp
    · enter_k hp
  · lc_k hp   -- 189
  · lc_k hp   -- 190
  · lc_k hp   -- 191
  · lc_k hp   -- 192
  · lc_k hp   -- 193
  · lc_k hp   -- 194
  · lb_k hp   -- 195
    · lc_fin hp
    · lc_fin hp
  · lc_k hp   -- 196
  · exact absurd hp (by have := (h.cpu k).dead; omega)   -- 197
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem inv_step_198_231 (h : Inv s) (k : Fin n) (v : Nat)
    (hlo : 198 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 231) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 198 .. 231 with hp
  · omega
  · lc_k hp   -- 198
  · lc_k hp   -- 199
  · lc_k hp   -- 200
  · lc_k hp   -- 201
  · lc_k hp   -- 202
  · lc_k hp   -- 203
  · lc_k hp   -- 204
  · lb_k hp   -- 205
    · lc_fin hp
    · lc_fin hp
  · lc_k hp   -- 206
  · lb_k hp   -- 207
    · have hm : (s.cpu k).l "m" = (s.cpu k).l "l" := by simpa using hc
      lc_fin hp
      intro _; exact hk.mRd hp hm
    · lc_fin hp
  · lc_k hp   -- 208
  · lb_k hp   -- 209
    · lc_fin hp
    · lc_fin hp
  · lc_k hp   -- 210
  · lc_k hp   -- 211
    intro _ _
    simpa [upd_apply] using hk.mOn (by omega)
  · lc_k hp   -- 212
  · lc_k hp   -- 213
  · lc_k hp   -- 214
  · lc_k hp   -- 215
  · lb_k hp   -- 216
    · lc_fin hp
    · have hwk0 : (s.cpu k).l "wk" = 0 := by simpa using hc
      lc_fin hp
  · have hk := h.cpu k   -- 217
    have hidk := h.ids k
    have hkn := k.isLt
    have hr := hk.relL (by omega)
    have hwo := hk.wkOn (by omega)
    step_simp hp prog_eq
    refine h.wr k _ _ rfl (fun y => by simp [Store.set_def]) ?_
      (fun c hck => (h.cpu c).frame (fun y => by simp [Store.set_def])
        (fun y _ => by simp [Store.set_def])
        (fun hne => by
          by_cases e : (s.cpu c).id + 1 = (s.cpu k).l "wk" <;> simp [Store.set_def, e] at hne ⊢)
        (fun _ => by simp [Store.set_def]) (fun a => by simpa [Store.set_def] using a)
        (fun hrc u hu => by
          have hlc := ((h.cpu c).relL (by unfold rel at hrc; omega)).2
          have : u ≠ (s.cpu k).l "wk" := fun e => by
            subst e
            have hwk : (s.cpu k).l "wk" ≠ 0 := fun e0 =>
              hlc (by rw [← hu, e0]; exact h.onDead 0 (Or.inl rfl))
            have e2 := hwo hwk
            exact hck (h.chains.one c k _ (Or.inl ⟨Or.inr hrc, rfl⟩)
              (Or.inl ⟨Or.inr (by unfold rel; omega), by rw [← hu, e2]⟩))
          simp [Store.set_def, this]))
      (by ch_keep hp)
      (fun u a _ => by by_cases e : u = (s.cpu k).l "wk" <;> simp [Store.set_def, e, a])
      (fun u a _ => by simpa [Store.set_def] using a)
      (by pin_c hp) (by simp [pinning, hp, upd_apply]) (by simp [hp, upd_apply]) ?_
      (fun t ht => by
        by_cases e : t = (s.cpu k).l "wk"
        · simp [Store.set_def, e]
        · simpa [Store.set_def, e] using h.onDead t ht)
    · cpu_close hp
      intro hne
      exfalso
      apply hne
      have h0 : s.g "on" ((s.cpu k).id + 1) = 0 := Classical.byContradiction fun hn => by
        have := (hk.asleepAbove hn).1; unfold blocking at this; omega
      by_cases e : (s.cpu k).id + 1 = (s.cpu k).l "wk" <;> simp [Store.set_def, e, h0]
    · intro _ hne
      have hne' : (s.cpu k).l "wk" ≠ 0 := by simpa [upd_apply] using hne
      have hon := hwo hne'
      have hrng : 1 ≤ (s.cpu k).l "wk" ∧ (s.cpu k).l "wk" ≤ n := by
        refine Classical.byContradiction fun hno => hr.2 ?_
        rw [← hon]; exact h.onDead _ (by omega)
      have hk2 := h.cpu ⟨(s.cpu k).l "wk" - 1, by omega⟩
      have hid2 : (s.cpu ⟨(s.cpu k).l "wk" - 1, by omega⟩).id + 1 = (s.cpu k).l "wk" := by
        rw [h.ids]; show _ - 1 + 1 = _; omega
      have hasl := hk2.asleepAbove (by rw [hid2, hon]; exact hr.2)
      rw [hid2, hon] at hasl
      have hnout : ¬ outer (s.cpu ⟨(s.cpu k).l "wk" - 1, by omega⟩) := fun ho => by
        have e := h.chains.one ⟨(s.cpu k).l "wk" - 1, by omega⟩ k _ (Or.inl ⟨Or.inl ho, hasl.2⟩)
          (Or.inl ⟨Or.inr (by unfold rel; omega), rfl⟩)
        rw [e] at ho; unfold outer at ho; omega
      have hb := hasl.1
      unfold blocking at hb; unfold outer at hnout
      have hpc2 : (s.cpu ⟨(s.cpu k).l "wk" - 1, by omega⟩).pc ≤ 173 := by
        refine Classical.byContradiction fun hno => ?_
        have := hk2.woke (by omega); rw [hid2, hon] at this; exact hr.2 this
      have hst := hk2.sleepSt (by omega) (by rw [hid2, hon]; exact hr.2)
      rw [hid2] at hst
      refine Or.inr ⟨⟨(s.cpu k).l "wk" - 1, by omega⟩, ?_, ?_, by omega, hpc2, ?_, ?_, ?_⟩
      · show _ - 1 + 1 = _; simp only [upd_apply, String.reduceEq, ↓reduceIte]; omega
      · intro e; rw [e] at hpc2; omega
      · simpa [upd_apply] using hasl.2.symm
      · simp [Store.set_def, upd_apply]
      · simpa [Store.set_def, upd_apply] using hst
  · lc_k hp   -- 218
  · lb_k hp   -- 219
    · lc_fin hp
    · lc_fin hp
  · lc_k hp   -- 220
  · lc_k hp   -- 221
  · lb_k hp   -- 222
    · lc_fin hp
    · lc_fin hp
  · lc_k hp   -- 223
  · lb_k hp   -- 224
    · lc_fin hp
    · lc_fin hp
  · lc_k hp   -- 225
  · lb_k hp   -- 226
    · lc_fin hp
    · lc_fin hp
  · lc_k hp   -- 227
  · lc_k hp   -- 228
  · lc_k hp   -- 229
  · lc_k hp   -- 230
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem inv_step_231_259 (h : Inv s) (k : Fin n) (v : Nat)
    (hlo : 231 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 259) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 231 .. 259 with hp
  · omega
  · lc_k hp   -- 231
  · lb_k hp   -- 232
    · lc_fin hp
    · lc_fin hp
  · lc_k hp   -- 233
  · lc_k hp   -- 234
  · lb_k hp   -- 235
    · lc_fin hp
    · lc_fin hp
  · lc_k hp   -- 236
  · lc_k hp   -- 237
  · exact absurd hp (by have := (h.cpu k).dead; omega)   -- 238
  · lb_k hp   -- 239
    · lc_fin hp
    · lc_fin hp
  · lc_k hp   -- 240
  · lc_k hp   -- 241
  · lc_k hp   -- 242
  · lc_k hp   -- 243
  · lc_k hp   -- 244
  · lb_k hp   -- 245
    · lc_fin hp
    · lc_fin hp
  · lc_k hp   -- 246
  · lc_k hp   -- 247
  · lc_k hp   -- 248
  · lc_k hp   -- 249
  · lc_k hp   -- 250
  · lc_k hp   -- 251
  · lc_k hp   -- 252
  · have hk := h.cpu k   -- 253
    have hpop := h.popped k (by omega)
    step_simp hp prog_eq
    by_cases hb : s.g "state" ((s.cpu k).l "wk") = 0
    · simp only [hb, ↓reduceIte]
      refine h.mk' k _ _ rfl ?_
        (fun c hck => (h.cpu c).frame (fun y => by simp [Store.set_def])
          (fun y _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
          (fun hne => by
            have : (s.cpu c).id + 1 ≠ (s.cpu k).l "wk" := fun e => by
              have hw : (s.cpu k).l "wk" ≠ 0 := by omega
              obtain ⟨_, _, _, _, _, eon, _⟩ := hpop hw
              exact hne (by rw [e]; exact eon)
            simp [Store.set_def, this])
          (fun a => by by_cases e : (s.cpu c).id + 1 = (s.cpu k).l "wk" <;> simp [Store.set_def, e, a])
          (fun _ u _ => by simp [Store.set_def]))
        (by ch_keep hp)
        (h.pinned.keep h k _ _ (fun y => by simp [Store.set_def])
          (fun u a _ => by simpa [Store.set_def] using a) (by pin_c hp)
          (by simp [pinning, hp, upd_apply]))
        (h.popped.wake h k _ _ (by omega) (by simp [hp]))
        (fun t ht => by simpa [Store.set_def] using h.onDead t ht)
        (fun y => by simpa [Store.set_def] using h.ownerRange y)
      cpu_close hp
    · simp only [hb, ↓reduceIte]
      lc_fin hp
  · lc_k hp   -- 254
  · serve_k hp   -- 255
  · lc_k hp   -- 256
  · have hk0 := h.cpu k   -- 257
    have hnb := hk0.nbOK (by omega)
    have hr := hk0.relL (by omega)
    have hg := hk0.gave (by omega)
    lc_k hp
    · have htb := hk0.topB
      simp only [upd_same]
      omega
    · intro y hy
      left
      have hyl : y ≠ (s.cpu k).l "l" := fun e => hg (e ▸ hy)
      have hyt : y ≤ (s.cpu k).l "top" := by
        rcases hk.ownsBelow y hy with a | a
        · exact a
        · exfalso; have := a.1; simp [pushing, hp] at this
      have := hnb.2.2 y hy (by omega)
      simpa [upd_apply] using this
    · intro y hy hle
      have hle' : y ≤ (s.cpu k).l "nb" := by simpa [upd_apply] using hle
      exact hk.stackOK y hy (by omega)
  · lc_k hp   -- 258
  · omega

/-! ## One step -/

/-- The invariant across a step, given that every turnstile lends
only to a candidate of its lock (the cover's clause, read by the walk
at one instruction, where it takes the inheritor of a free lock). -/
theorem inv_step (h : Inv s) (hLO : ∀ b, s.g "inh" b ≠ 0 → Cand s (s.g "inh" b) b)
    (k : Fin n) (v : Nat) : Inv (step prog s k v) := by
  have hmax := (h.cpu k).pcMax
  by_cases h1 : (s.cpu k).pc < 33
  · exact inv_step_0_33 h k v (by omega) h1
  by_cases h2 : (s.cpu k).pc < 66
  · exact inv_step_33_66 h hLO k v (by omega) h2
  by_cases h3 : (s.cpu k).pc < 99
  · exact inv_step_66_99 h k v (by omega) h3
  by_cases h4 : (s.cpu k).pc < 132
  · exact inv_step_99_132 h k v (by omega) h4
  by_cases h5 : (s.cpu k).pc < 165
  · exact inv_step_132_165 h k v (by omega) h5
  by_cases h6 : (s.cpu k).pc < 198
  · exact inv_step_165_198 h k v (by omega) h6
  by_cases h7 : (s.cpu k).pc < 231
  · exact inv_step_198_231 h k v (by omega) h7
  · exact inv_step_231_259 h k v (by omega) (by omega)

end Concurrency.LendWalk2
