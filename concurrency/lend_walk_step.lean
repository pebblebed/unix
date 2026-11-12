-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lend_walk_inv

/-!
# concurrency/lend_walk_step.lean

The walk's invariant, proved, and the theorems from it.
`inv_init` and `inv_step` (188 instructions, in six windows) give
`inv_reach`: the invariant of lend_walk_inv.lean holds of every
state the program reaches on n ≤ NTHREADS CPUs. From it:

  `lock_order`       a CPU waits for a chain lock only while every
                     chain lock it holds has a lower index, so no
                     cycle of waiters: no deadlock by the ranks
  `two_chains`       a CPU holds at most two, its own lock's the
                     lower
  `hop_bound`        a walk stands at a lock at or above its own and
                     at most NLOCKS; `hop_up`: each hop moves it
                     strictly up, so a walk makes fewer than NLOCKS
  `chain_exclusive`  a chain lock has one holder

and the first three under x86-TSO (`_tso`), the program having no
plain store.

How the step proof is laid out. The chain locks' clauses cross four
kinds of step: one that gains its CPU no role (`Chains.keep`), a
ticket drawn (`Chains.draw`), a chain entered (`Chains.enter`:
nobody holds it, since a holder's presence keeps every waiter's
ticket off the owner word) and a chain served (`Chains.serve`). A
step is assembled from its parts by `Inv.mk'`; the pinned owners
cross a step that writes no owner word by `ownerPinned.keep`, a CAS
won by `ownerPinned.win` and the release's clear by
`ownerPinned.clear`; another CPU's clauses cross a write that is
not its business by `CpuOK.frame`. Whole steps: one that writes no
memory (`Inv.local`), the branch that enters a chain (`Inv.enter`),
a write the invariant does not read (`Inv.other`), a ticket drawn
and a chain served (`Inv.draw`, `Inv.serve`). The steps that write
an owner word, a `below` word or an `on` word are done by hand.

Owed, and not here: what a walk leaves true of the holder's
counters at each hop (the cover lend_walk_sim.py checks at
quiescence), which needs lend.lean's counts beside this invariant.
The test's woken thread clears its own `on` word; in the kernel
that is turnstile2's wake, and composition discharges it by
turnstile2_inv.lean's WakeCleared and AwakeOff.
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

set_option hygiene false in
/-- The chain locks across a write to a word that is not theirs, the
stepping CPU's roles as they were. -/
macro "chains_keep " hp:ident : tactic => `(tactic| (
  refine h.chains.keep k _ _ (fun b => by simp [Store.set_def]) ?_ ?_ ?_
  · simp [Holds, outer, rel, hopNew, hopOld, $hp:ident, upd_apply]
  · simp [waiting, $hp:ident, upd_apply]
  · simp [freshSv, $hp:ident, upd_apply]))

set_option hygiene false in
/-- The pins across a write to no owner word. -/
macro "pins_keep " hp:ident : tactic => `(tactic| (
  refine h.pinned.keep k _ _ (fun y => by simp [Store.set_def]) ?_ ?_
  · simp [pinning, $hp:ident, upd_apply]
  · simp [clearing, $hp:ident, upd_apply]))

/-- The pins across a lock won: its owner word was 0, so no pin
rested on it. -/
theorem ownerPinned.win (h : ownerPinned s) (k : Fin n) (c' : Cpu) (L v : Nat)
    (h0 : s.g "owner" L = 0) (hnp : ¬ pinning c') (hnc : ¬ clearing (s.cpu k)) :
    ownerPinned { g := s.g.set "owner" L v, cpu := upd s.cpu k c', ctx := s.ctx } := by
  intro c hp ho
  replace hp : pinning (upd s.cpu k c' c) := hp
  replace ho : (upd s.cpu k c' c).l "o" ≠ 0 := ho
  show (s.g.set "owner" L v) "owner" ((upd s.cpu k c' c).l "x") = (upd s.cpu k c' c).l "o" ∨
    ∃ c2 : Fin n, c2.val + 1 = (upd s.cpu k c' c).l "o" ∧ clearing (upd s.cpu k c' c2) ∧
      (upd s.cpu k c' c2).l "l" = (upd s.cpu k c' c).l "x"
  by_cases e : c = k
  · subst e; rw [upd_same] at hp; exact absurd hp hnp
  · rw [upd_ne _ _ _ _ e] at hp ho ⊢
    rcases h c hp ho with a | ⟨c2, e1, e2, e3⟩
    · left
      have hx : (s.cpu c).l "x" ≠ L := fun ex => ho (by rw [← a, ex]; exact h0)
      simp [Store.set_def, hx, a]
    · have hck : c2 ≠ k := fun ek => hnc (ek ▸ e2)
      exact Or.inr ⟨c2, e1, by rw [upd_ne _ _ _ _ hck]; exact ⟨e2, e3⟩⟩

/-- The pins across a lock given up: a pin that rested on the owner
word now rests on the releaser, which is clearing. -/
theorem ownerPinned.clear (h : ownerPinned s) (k : Fin n) (c' : Cpu) (L : Nat)
    (hown : s.g "owner" L = k.val + 1) (hnp : ¬ pinning c') (hcl : clearing c')
    (hl : c'.l "l" = L) (hnc : ¬ clearing (s.cpu k)) :
    ownerPinned { g := s.g.set "owner" L 0, cpu := upd s.cpu k c', ctx := s.ctx } := by
  intro c hp ho
  replace hp : pinning (upd s.cpu k c' c) := hp
  replace ho : (upd s.cpu k c' c).l "o" ≠ 0 := ho
  show (s.g.set "owner" L 0) "owner" ((upd s.cpu k c' c).l "x") = (upd s.cpu k c' c).l "o" ∨
    ∃ c2 : Fin n, c2.val + 1 = (upd s.cpu k c' c).l "o" ∧ clearing (upd s.cpu k c' c2) ∧
      (upd s.cpu k c' c2).l "l" = (upd s.cpu k c' c).l "x"
  by_cases e : c = k
  · subst e; rw [upd_same] at hp; exact absurd hp hnp
  · rw [upd_ne _ _ _ _ e] at hp ho ⊢
    rcases h c hp ho with a | ⟨c2, e1, e2, e3⟩
    · by_cases hx : (s.cpu c).l "x" = L
      · right
        refine ⟨k, ?_, ?_⟩
        · rw [← a, hx, hown]
        · rw [upd_same]; exact ⟨hcl, hl.trans hx.symm⟩
      · left; simp [Store.set_def, hx, a]
    · have hck : c2 ≠ k := fun ek => hnc (ek ▸ e2)
      exact Or.inr ⟨c2, e1, by rw [upd_ne _ _ _ _ hck]; exact ⟨e2, e3⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem inv_step_0_32 (h : Inv s) (k : Fin n) (v : Nat)
    (hlo : 0 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 32) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 0 .. 32 with hp
  · omega
  · lc_k hp   -- 0
  · lc_k hp   -- 1
  · wo_k hp   -- 2
  · wo_k hp   -- 3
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
  · have hk := h.cpu k   -- 10
    have hself := hk.self (by omega)
    have hidk := h.ids k
    have hkn := k.isLt
    have hla := hk.lAbove (by omega)
    by_cases h0 : s.g "owner" ((s.cpu k).l "l") = 0
    · step_simp hp prog_eq
      simp only [h0, ↓reduceIte]
      refine h.mk' k _ _ rfl ?_ (fun c hck => (h.cpu c).frame (fun y => ?_)
          (fun y _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def]))
        (by chains_keep hp)
        (h.pinned.win k _ _ _ h0 (by simp [pinning, hp]) (by simp [clearing, hp]))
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
  · lb_k hp   -- 11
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
  · have hk := h.cpu k   -- 12
    have hw := hk.won (by unfold pushing; omega)
    have hla := hk.lAbove (by omega)
    have hidk := h.ids k
    step_simp hp prog_eq
    refine h.mk' k _ _ rfl ?_ (fun c hck => (h.cpu c).frame (fun y => by simp [Store.set_def])
        (fun y hy => ?_) (fun _ => by simp [Store.set_def])) (by chains_keep hp) (by pins_keep hp)
      (fun t ht => by simpa [Store.set_def] using h.onDead t ht)
      (fun y => by simpa [Store.set_def] using h.ownerRange y)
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
  · have hk0 := h.cpu k   -- 13
    have hw := hk0.won (by unfold pushing; omega)
    have hpu := hk0.pushed (Or.inl hp)
    have hla := hk0.lAbove (by omega)
    lc_k hp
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
  · lc_k hp   -- 14
  · lc_k hp   -- 15
  · lc_k hp   -- 16
  · draw_k hp   -- 17
  · lc_k hp   -- 18
  · lb_k hp   -- 19
    · lc_fin hp
    · enter_k hp
  · lc_k hp   -- 20
  · lc_k hp   -- 21
  · lc_k hp   -- 22
  · have hk := h.cpu k   -- 23
    have hself := hk.self (by omega)
    have hidk := h.ids k
    have hkn := k.isLt
    have hla := hk.lAbove (by omega)
    by_cases h0 : s.g "owner" ((s.cpu k).l "l") = 0
    · step_simp hp prog_eq
      simp only [h0, ↓reduceIte]
      refine h.mk' k _ _ rfl ?_ (fun c hck => (h.cpu c).frame (fun y => ?_)
          (fun y _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def]))
        (by chains_keep hp)
        (h.pinned.win k _ _ _ h0 (by simp [pinning, hp]) (by simp [clearing, hp]))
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
  · lb_k hp   -- 24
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
  · serve_k hp   -- 25
  · lc_k hp   -- 26
  · have hk := h.cpu k   -- 27
    have hw := hk.won (by unfold pushing; omega)
    have hla := hk.lAbove (by omega)
    have hidk := h.ids k
    step_simp hp prog_eq
    refine h.mk' k _ _ rfl ?_ (fun c hck => (h.cpu c).frame (fun y => by simp [Store.set_def])
        (fun y hy => ?_) (fun _ => by simp [Store.set_def])) (by chains_keep hp) (by pins_keep hp)
      (fun t ht => by simpa [Store.set_def] using h.onDead t ht)
      (fun y => by simpa [Store.set_def] using h.ownerRange y)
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
  · have hk0 := h.cpu k   -- 28
    have hw := hk0.won (by unfold pushing; omega)
    have hpu := hk0.pushed (Or.inr hp)
    have hla := hk0.lAbove (by omega)
    lc_k hp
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
  · lc_k hp   -- 29
  · have hk := h.cpu k   -- 30
    have hself := hk.self (by omega)
    have hidk := h.ids k
    have hkn := k.isLt
    step_simp hp prog_eq
    refine h.mk' k _ _ rfl ?_ (fun c hck => (h.cpu c).frame (fun y => by simp [Store.set_def])
        (fun y _ => by simp [Store.set_def]) (fun _ => ?_)) (by chains_keep hp) (by pins_keep hp)
      (fun t ht => ?_)
      (fun y => by simpa [Store.set_def] using h.ownerRange y)
    · cpu_close hp
    · have hne : (s.cpu c).id + 1 ≠ (s.cpu k).l "self" := by
        rw [hself, h.ids c, hidk]; intro e; exact hck (Fin.ext (by omega))
      simp [Store.set_def, hne]
    · have hne : t ≠ (s.cpu k).l "self" := by rw [hself, hidk]; omega
      simpa [Store.set_def, hne] using h.onDead t ht
  · lc_k hp   -- 31
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem inv_step_32_64 (h : Inv s) (k : Fin n) (v : Nat)
    (hlo : 32 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 64) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 32 .. 64 with hp
  · omega
  · lc_k hp   -- 32
  · lc_k hp   -- 33
  · lb_k hp   -- 34
    · lc_fin hp
    · lc_fin hp
  · lc_k hp   -- 35
  · lc_k hp   -- 36
  · lb_k hp   -- 37
    · lc_fin hp
    · lc_fin hp
  · lc_k hp   -- 38
  · lc_k hp   -- 39
  · exact absurd hp (by have := (h.cpu k).dead; omega)   -- 40
  · lc_k hp   -- 41
  · lc_k hp   -- 42
  · lc_k hp   -- 43
  · lc_k hp   -- 44
  · wo_k hp   -- 45
  · have hlr := (h.cpu k).lRange (by omega) (by omega)   -- 46
    lc_k hp
  · lb_k hp   -- 47
    · lc_fin hp
    · lc_fin hp
  · lc_k hp   -- 48
  · lb_k hp   -- 49
    · lc_fin hp
    · lc_fin hp
  · lb_k hp   -- 50
    · have hne : (s.cpu k).l "x" ≠ (s.cpu k).l "l" := by simpa using hc
      lc_fin hp
    · lc_fin hp
  · lc_k hp   -- 51
  · serve_k hp   -- 52
  · lc_k hp   -- 53
  · lc_k hp   -- 54
  · lc_k hp   -- 55
  · exact absurd hp (by have := (h.cpu k).dead; omega)   -- 56
  · lc_k hp   -- 57
  · lc_k hp   -- 58
  · lc_k hp   -- 59
  · lb_k hp   -- 60
    · lc_fin hp
    · lc_fin hp
  · lc_k hp   -- 61
  · lc_k hp   -- 62
  · exact absurd hp (by have := (h.cpu k).dead; omega)   -- 63
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem inv_step_64_96 (h : Inv s) (k : Fin n) (v : Nat)
    (hlo : 64 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 96) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 64 .. 96 with hp
  · omega
  · lb_k hp   -- 64
    · lc_fin hp
    · lc_fin hp
  · wo_k hp   -- 65
  · wo_k hp   -- 66
  · wo_k hp   -- 67
  · lc_k hp   -- 68
  · lc_k hp   -- 69
  · lb_k hp   -- 70
    · lc_fin hp
    · lc_fin hp
  · wo_k hp   -- 71
  · wo_k hp   -- 72
  · wo_k hp   -- 73
  · lc_k hp   -- 74
  · lc_k hp   -- 75
  · lc_k hp   -- 76
  · lb_k hp   -- 77
    · lc_fin hp
    · lc_fin hp
  · lc_k hp   -- 78
  · lb_k hp   -- 79
    · lc_fin hp
    · lc_fin hp
  · lc_k hp   -- 80
  · exact absurd hp (by have := (h.cpu k).dead; omega)   -- 81
  · lc_k hp   -- 82
  · wo_k hp   -- 83
  · wo_k hp   -- 84
  · lc_k hp   -- 85
  · lc_k hp   -- 86
  · lc_k hp   -- 87
  · lc_k hp   -- 88
  · lb_k hp   -- 89
    · lc_fin hp
    · lc_fin hp
  · lc_k hp   -- 90
  · lc_k hp   -- 91
  · exact absurd hp (by have := (h.cpu k).dead; omega)   -- 92
  · lb_k hp   -- 93
    · lc_fin hp
    · lc_fin hp
  · wo_k hp   -- 94
  · wo_k hp   -- 95
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem inv_step_96_128 (h : Inv s) (k : Fin n) (v : Nat)
    (hlo : 96 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 128) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 96 .. 128 with hp
  · omega
  · wo_k hp   -- 96
  · lc_k hp   -- 97
  · lc_k hp   -- 98
  · lb_k hp   -- 99
    · lc_fin hp
    · lc_fin hp
  · wo_k hp   -- 100
  · wo_k hp   -- 101
  · wo_k hp   -- 102
  · lc_k hp   -- 103
  · lc_k hp   -- 104
  · lc_k hp   -- 105
  · lc_k hp   -- 106
  · have hpin := h.pinned k (by unfold pinning; omega)   -- 107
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
      rcases hpin ho with a | ⟨c2, e1, e2, -⟩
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
        have := (key c2 e1).1
        unfold blocking at this; unfold clearing at e2; omega
  · lb_k hp   -- 108
    · have hne : (s.cpu k).l "x" ≠ (s.cpu k).l "l" := by simpa using hc
      lc_fin hp
    · lc_fin hp
  · lc_k hp   -- 109
  · serve_k hp   -- 110
  · lc_k hp   -- 111
  · lc_k hp   -- 112
  · lb_k hp   -- 113
    · lc_fin hp
    · have hne : (s.cpu k).l "l2" ≠ 0 := by simpa using hc
      lc_fin hp
  · lc_k hp   -- 114
  · exact absurd hp (by have := (h.cpu k).dead; omega)   -- 115
  · lc_k hp   -- 116
  · lc_k hp   -- 117
  · draw_k hp   -- 118
  · lc_k hp   -- 119
  · lb_k hp   -- 120
    · lc_fin hp
    · enter_k hp
  · lc_k hp   -- 121
  · lc_k hp   -- 122
  · lc_k hp   -- 123
  · lc_k hp   -- 124
  · lb_k hp   -- 125
    · lc_fin hp
    · lc_fin hp
  · serve_k hp   -- 126
  · lc_k hp   -- 127
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem inv_step_128_160 (h : Inv s) (k : Fin n) (v : Nat)
    (hlo : 128 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 160) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 128 .. 160 with hp
  · omega
  · lc_k hp   -- 128
  · exact absurd hp (by have := (h.cpu k).dead; omega)   -- 129
  · lc_k hp   -- 130
  · lb_k hp   -- 131
    · lc_fin hp
    · lc_fin hp
  · lc_k hp   -- 132
  · serve_k hp   -- 133
  · lc_k hp   -- 134
  · lc_k hp   -- 135
  · wo_k hp   -- 136
  · have hx := (h.cpu k).xAbove (by omega)   -- 137
    have hl2 := (h.cpu k).l2Above (by omega)
    have hl2p := (h.cpu k).l2Pos (by omega)
    lc_k hp
  · lc_k hp   -- 138
  · wo_k hp   -- 139
  · lc_k hp   -- 140
  · serve_k hp   -- 141
  · lc_k hp   -- 142
  · lc_k hp   -- 143
  · lb_k hp   -- 144
    · lc_fin hp
    · lc_fin hp
  · lc_k hp   -- 145
  · lc_k hp   -- 146
  · lc_k hp   -- 147
  · have hk := h.cpu k   -- 148
    have hself := hk.self (by omega)
    have hidk := h.ids k
    have hkn := k.isLt
    step_simp hp prog_eq
    refine h.mk' k _ _ rfl ?_ (fun c hck => (h.cpu c).frame (fun y => by simp [Store.set_def])
        (fun y _ => by simp [Store.set_def]) (fun _ => ?_)) (by chains_keep hp) (by pins_keep hp)
      (fun t ht => ?_)
      (fun y => by simpa [Store.set_def] using h.ownerRange y)
    · cpu_close hp
    · have hne : (s.cpu c).id + 1 ≠ (s.cpu k).l "self" := by
        rw [hself, h.ids c, hidk]; intro e; exact hck (Fin.ext (by omega))
      simp [Store.set_def, hne]
    · have hne : t ≠ (s.cpu k).l "self" := by rw [hself, hidk]; omega
      simpa [Store.set_def, hne] using h.onDead t ht
  · wo_k hp   -- 149
  · lc_k hp   -- 150
  · lc_k hp   -- 151
  · lb_k hp   -- 152
    · lc_fin hp
    · have hne : (s.cpu k).l "top" ≠ 0 := by simpa using hc
      lc_fin hp
  · lc_k hp   -- 153
  · lc_k hp   -- 154
  · lc_k hp   -- 155
    intro _
    have hr := hk.relL (by omega)
    have ho := hk.topOwned (by rw [← hr.1]; exact hr.2) (by omega)
    have := hk.stackOK ((s.cpu k).l "l") (by rw [hr.1]; exact ho) (by rw [hr.1]; exact Nat.le_refl _)
    simpa [upd_apply] using this
  · have hk := h.cpu k   -- 156
    have hidk := h.ids k
    have hkn := k.isLt
    have hr := hk.relL (by omega)
    have hto := hk.topOwned (by rw [← hr.1]; exact hr.2) (by omega)
    have hnb := hk.nbOK (by omega)
    step_simp hp prog_eq
    refine h.mk' k _ _ rfl ?_ (fun c hck => (h.cpu c).frame (fun y => ?_)
        (fun y _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def]))
      (by chains_keep hp)
      (h.pinned.clear k _ _ (by rw [hr.1, hto, hidk]) (by simp [pinning]) (by simp [clearing])
        (by simp [upd_apply]) (by simp [clearing, hp]))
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
  · lc_k hp   -- 157
  · lc_k hp   -- 158
  · draw_k hp   -- 159
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem inv_step_160_188 (h : Inv s) (k : Fin n) (v : Nat)
    (hlo : 160 ≤ (s.cpu k).pc) (hhi : (s.cpu k).pc < 188) : Inv (step prog s k v) := by
  pc_cases (s.cpu k).pc : 160 .. 188 with hp
  · omega
  · lc_k hp   -- 160
  · lb_k hp   -- 161
    · lc_fin hp
    · enter_k hp
  · lc_k hp   -- 162
  · lc_k hp   -- 163
  · lc_k hp   -- 164
  · lc_k hp   -- 165
  · lc_k hp   -- 166
  · lb_k hp   -- 167
    · lc_fin hp
    · lc_fin hp
  · lc_k hp   -- 168
  · exact absurd hp (by have := (h.cpu k).dead; omega)   -- 169
  · lc_k hp   -- 170
  · wo_k hp   -- 171
  · wo_k hp   -- 172
  · lc_k hp   -- 173
  · lc_k hp   -- 174
  · lc_k hp   -- 175
  · lb_k hp   -- 176
    · lc_fin hp
    · lc_fin hp
  · lc_k hp   -- 177
  · lb_k hp   -- 178
    · lc_fin hp
    · lc_fin hp
  · have hk := h.cpu k   -- 179
    step_simp hp prog_eq
    refine h.mk' k _ _ rfl ?_ (fun c hck => (h.cpu c).frame (fun y => by simp [Store.set_def])
        (fun y _ => by simp [Store.set_def]) (fun hne => ?_)) (by chains_keep hp) (by pins_keep hp)
      (fun t ht => ?_)
      (fun y => by simpa [Store.set_def] using h.ownerRange y)
    · cpu_close hp
      intro hne
      by_cases e : (s.cpu k).id + 1 = (s.cpu k).l "w"
      · simp [Store.set_def, e] at hne
      · have := (hk.asleepAbove (by simpa [Store.set_def, e] using hne)).1
        simp [blocking, hp] at this
    · by_cases e : (s.cpu c).id + 1 = (s.cpu k).l "w"
      · simp [Store.set_def, e] at hne
      · simp [Store.set_def, e]
    · by_cases e : t = (s.cpu k).l "w"
      · simp [Store.set_def, e]
      · simpa [Store.set_def, e] using h.onDead t ht
  · have hk := h.cpu k   -- 180
    step_simp hp prog_eq
    by_cases hb : s.g "state" ((s.cpu k).l "w") = 0 <;> simp only [hb, ↓reduceIte] <;> wo_fin hp
  · lc_k hp   -- 181
  · lc_k hp   -- 182
  · lc_k hp   -- 183
  · serve_k hp   -- 184
  · lc_k hp   -- 185
  · have hk0 := h.cpu k   -- 186
    have hnb := hk0.nbOK (by omega)
    have hr := hk0.relL (by omega)
    have hg := hk0.gave (by omega)
    lc_k hp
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
  · lc_k hp   -- 187
  · omega

/-! ## Every reachable state -/

theorem inv_step (h : Inv s) (k : Fin n) (v : Nat) : Inv (step prog s k v) := by
  have hmax := (h.cpu k).pcMax
  by_cases h1 : (s.cpu k).pc < 32
  · exact inv_step_0_32 h k v (by omega) h1
  by_cases h2 : (s.cpu k).pc < 64
  · exact inv_step_32_64 h k v (by omega) h2
  by_cases h3 : (s.cpu k).pc < 96
  · exact inv_step_64_96 h k v (by omega) h3
  by_cases h4 : (s.cpu k).pc < 128
  · exact inv_step_96_128 h k v (by omega) h4
  by_cases h5 : (s.cpu k).pc < 160
  · exact inv_step_128_160 h k v (by omega) h5
  · exact inv_step_160_188 h k v (by omega) (by omega)

theorem inv_reach (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) : Inv s :=
  Reach.inv (inv_init hn) (fun _ i v hI => inv_step hI i v) h

/-! ## The theorems -/

/-- **No deadlock by the ranks.** A CPU waits for a chain lock only
while every chain lock it holds has a lower index: the caller's chain
is its own lock's, a hop's chain is a lock above (`l2Above`), and the
hop before it is released before the next is asked for. -/
theorem lock_order (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) : LockOrder s := by
  intro c hw b hb
  have hc := (inv_reach hn h).cpu c
  unfold waiting at hw
  unfold Holds outer rel hopNew hopOld at hb
  rcases hw with hw | hw | hw
  · omega
  · have h1 := hc.xAbove (by omega)
    have h2 := hc.l2Above (by omega)
    have h3 := hc.l2Pos (by omega)
    have h4 := hc.chHop (by omega)
    omega
  · omega

/-- **Two chains at most.** A CPU holding two chain locks holds its
own lock's as the lower. -/
theorem two_chains (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) : TwoChains s := by
  intro c b b' hb hb' hlt
  have hc := (inv_reach hn h).cpu c
  unfold Holds outer rel hopNew hopOld at hb hb'
  unfold outer
  by_cases hx : 47 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 138
  · have h1 := hc.xAbove hx
    by_cases hl : 108 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 137
    · have h2 := hc.l2Above hl
      by_cases hq : 116 ≤ (s.cpu c).pc
      · have h3 := hc.l2Pos ⟨hq, hl.2⟩
        omega
      · omega
    · omega
  · omega

/-- **The walk ends.** A walk stands at a lock at or above its own
and at most the last; each hop moves it strictly up (`l2Above`), so
it makes fewer than NLOCKS of them. -/
theorem hop_bound (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) : HopBound s :=
  fun c hc => ((inv_reach hn h).cpu c).xAbove hc

/-- **A hop goes up.** The lock a walk is about to move to is above
the one it stands at. -/
theorem hop_up (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) (c : Fin n)
    (hp : 116 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 137) :
    (s.cpu c).l "x" < (s.cpu c).l "l2" ∧ (s.cpu c).l "l2" ≤ NLOCKS := by
  have hc := (inv_reach hn h).cpu c
  have h2 := hc.l2Above (by omega)
  have h3 := hc.l2Pos hp
  omega

/-- **One holder to a chain.** -/
theorem chain_exclusive (hn : n ≤ NTHREADS) (h : Reach prog (init n) s) (c c' : Fin n) (b : Nat)
    (hb : Holds (s.cpu c) b) (hb' : Holds (s.cpu c') b) : c = c' :=
  (inv_reach hn h).chains.one c c' b hb hb'

/-! ## Under x86-TSO

The program has no plain store (`prog_storeFree`), so every state
x86-TSO reaches is one of these with its buffers empty. -/

theorem lock_order_tso {T : SysT n} (hn : n ≤ NTHREADS) (h : ReachT prog (initT n) T) :
    LockOrder T.toSC :=
  lock_order hn (ReachT_storeFree prog_storeFree h).1

theorem two_chains_tso {T : SysT n} (hn : n ≤ NTHREADS) (h : ReachT prog (initT n) T) :
    TwoChains T.toSC :=
  two_chains hn (ReachT_storeFree prog_storeFree h).1

theorem hop_bound_tso {T : SysT n} (hn : n ≤ NTHREADS) (h : ReachT prog (initT n) T) :
    HopBound T.toSC :=
  hop_bound hn (ReachT_storeFree prog_storeFree h).1

/-- info: 'Concurrency.LendWalk.lock_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lock_order
/-- info: 'Concurrency.LendWalk.two_chains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms two_chains
/-- info: 'Concurrency.LendWalk.hop_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hop_bound
/-- info: 'Concurrency.LendWalk.hop_up' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hop_up
/-- info: 'Concurrency.LendWalk.chain_exclusive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms chain_exclusive
/-- info: 'Concurrency.LendWalk.lock_order_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lock_order_tso
/-- info: 'Concurrency.LendWalk.two_chains_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms two_chains_tso
/-- info: 'Concurrency.LendWalk.hop_bound_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hop_bound_tso

end Concurrency.LendWalk
