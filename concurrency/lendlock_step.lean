-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lendlock_data
import model.Tactics
import model.Cut

/-!
# concurrency/lendlock_step.lean

The first invariant of concurrency/lendlock.lean's listing
(concurrency/lendlock_inv.lean) across a step, of every reachable
state, and what it gives of the emitted text (PLAN.md, "G8a"):

* `mutual_exclusion`, `release_by_owner`, `owner_on_stack`: the
  lock's owner word. No two threads have one lock in hand; a
  release clears the word of a lock its thread owns; a word names a
  thread only while the lock is on that thread's stack or just won.
* `chain_exclusive`, `two_chains`, `no_self_wait`: the chain locks.
  One holder to a chain; a CPU holds two at most, one of them its
  own lock's; a CPU that waits for a chain it holds is not served.
* `flag_under_chain`: the lock's flag is set from the blocker's
  second compare-and-swap to the end of turnstile_block's chain
  section.

These are theorems of lendlock.lean's 351 instructions, a model
that emits nothing (turnstile.c was printed from them for one day;
the kernel's lock is concurrency/lendlock2.lean's). What is NOT
here, and is still only checked on executions
(concurrency/lendlock_sim.py): that two chains are taken in
ascending order, the hop bound, that a wake finds its thread
BLOCKED, waiters_flagged, and every statement of the walk. Each
needs the queue's lists first (lendlock_inv.lean's header).

The method is HACKING.md's "Slow step theorems". The clauses are
data (concurrency/lendlock_data.lean, written by
concurrency/lendlock_regen.py). An instruction that writes none of
the eight words the invariant reads, and whose step carries every
clause and gains its CPU no role, keeps the invariant for that
reason alone: `okN`, a Bool of the instruction and its pc,
`neutral_step`, and `tbl`, the kernel's run of the check over the
listing. 285 of the 351 instructions pass. The other 66
(`namedPcs`) have a case each: the kernel's check of the clauses
the step carries (`ck_p_q`) and the excepted clauses by hand.

The chain locks' clauses cross four kinds of step (`Chains.keep`,
`.draw`, `.enter`, `.serve`), which are lend_walk2_step.lean's
lemmas with the ticket's chain read through `wch`.

No sorry, no axiom beyond the three standard ones.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Concurrency.LendLock
open Model

variable {n : Nat} {s : Sys n}

/-! ## The chain locks across a step -/

/-- A step of CPU `k` that writes neither word of any chain lock and
gains `k` no role: what it holds or waits for after the step it did
before, with the same ticket, and a fresh read is of the owner word. -/
theorem Chains.keep (h : Chains s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hw : ∀ b, g' "lk_owner" b = s.g "lk_owner" b ∧ g' "lk_next" b = s.g "lk_next" b)
    (hH : ∀ b, Holds c' b → Holds (s.cpu k) b)
    (hW : waitP c'.pc → waitP (s.cpu k).pc ∧ wch c' = wch (s.cpu k) ∧
      c'.l "tk" = (s.cpu k).l "tk")
    (hF : freshP c'.pc → c'.l "sv" ≤ s.g "lk_owner" (wch c')) :
    Chains { g := g', cpu := upd s.cpu k c', ctx := s.ctx } := by
  have HH : ∀ c b, Holds (upd s.cpu k c' c) b → Holds (s.cpu c) b := fun c b hb => by
    by_cases e : c = k
    · subst e; rw [upd_same] at hb; exact hH b hb
    · rw [upd_ne _ _ _ _ e] at hb; exact hb
  have WW : ∀ c, waitP (upd s.cpu k c' c).pc → waitP (s.cpu c).pc ∧
      wch (upd s.cpu k c' c) = wch (s.cpu c) ∧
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
    show g' "lk_owner" (wch (upd s.cpu k c' c)) ≤ (upd s.cpu k c' c).l "tk" ∧
      (upd s.cpu k c' c).l "tk" < g' "lk_next" (wch (upd s.cpu k c' c))
    rw [a2, a3, (hw _).1, (hw _).2]; exact h.tk c a1
  · intro c c2 hne h1 h2 e
    obtain ⟨a1, a2, a3⟩ := WW c h1
    obtain ⟨b1, b2, b3⟩ := WW c2 h2
    show (upd s.cpu k c' c).l "tk" ≠ (upd s.cpu k c' c2).l "tk"
    rw [a3, b3]
    exact h.tkU c c2 hne a1 b1 (by
      have e' : wch (upd s.cpu k c' c) = wch (upd s.cpu k c' c2) := e
      rw [a2, b2] at e'; exact e')
  · intro c c2 b h1 h2 e
    obtain ⟨b1, b2, b3⟩ := WW c2 h2
    show (upd s.cpu k c' c2).l "tk" ≠ g' "lk_owner" b
    rw [b3, (hw b).1]
    exact h.tkNot c c2 b (HH c b h1) b1 (by
      have e' : wch (upd s.cpu k c' c2) = b := e
      rw [b2] at e'; exact e')
  · intro c hc
    replace hc : freshP (upd s.cpu k c' c).pc := hc
    show (upd s.cpu k c' c).l "sv" ≤ g' "lk_owner" (wch (upd s.cpu k c' c))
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
    (hnw : ¬ waitP (s.cpu k).pc) (hnf : ¬ freshP c'.pc)
    (hH : ∀ x, Holds c' x → Holds (s.cpu k) x)
    (hch : wch c' = b) (htk : c'.l "tk" = s.g "lk_next" b) :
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
    replace hc : waitP (upd s.cpu k c' c).pc := hc
    show g' "lk_owner" (wch (upd s.cpu k c' c)) ≤ (upd s.cpu k c' c).l "tk" ∧
      (upd s.cpu k c' c).l "tk" < g' "lk_next" (wch (upd s.cpu k c' c))
    by_cases e : c = k
    · subst e
      rw [upd_same, hch, htk, ho, hn]
      simp only [↓reduceIte]
      have := h.le b; omega
    · rw [upd_ne _ _ _ _ e] at hc ⊢
      rw [ho, hn]; have := h.tk c hc; split <;> omega
  · intro c c2 hne h1 h2 e
    replace h1 : waitP (upd s.cpu k c' c).pc := h1
    replace h2 : waitP (upd s.cpu k c' c2).pc := h2
    replace e : wch (upd s.cpu k c' c) = wch (upd s.cpu k c' c2) := e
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
    replace h2 : waitP (upd s.cpu k c' c2).pc := h2
    replace e : wch (upd s.cpu k c' c2) = x := e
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
    replace hc : freshP (upd s.cpu k c' c).pc := hc
    show (upd s.cpu k c' c).l "sv" ≤ g' "lk_owner" (wch (upd s.cpu k c' c))
    by_cases e : c = k
    · subst e; rw [upd_same] at hc; exact absurd hc hnf
    · rw [upd_ne _ _ _ _ e] at hc ⊢; rw [ho]; exact h.sv c hc

/-- A chain entered: CPU `k`, waiting for chain `ch`, has read its
ticket in the owner word. Nobody holds the chain; `k` does now. -/
theorem Chains.enter (h : Chains s) (k : Fin n) (c' : Cpu)
    (hw : waitP (s.cpu k).pc) (hf : freshP (s.cpu k).pc)
    (hsv : (s.cpu k).l "sv" = (s.cpu k).l "tk")
    (hnw : ¬ waitP c'.pc) (hnf : ¬ freshP c'.pc)
    (hH : ∀ x, Holds c' x → Holds (s.cpu k) x ∨ x = wch (s.cpu k)) :
    Chains { g := s.g, cpu := upd s.cpu k c', ctx := s.ctx } := by
  have hsvk := h.sv k hf
  have htkk := h.tk k hw
  have hown : (s.cpu k).l "tk" = s.g "lk_owner" (wch (s.cpu k)) := by omega
  have hfree : ∀ c, ¬ Holds (s.cpu c) (wch (s.cpu k)) := fun c hc =>
    h.tkNot c k _ hc hw rfl hown
  have WW : ∀ c, waitP (upd s.cpu k c' c).pc → c ≠ k ∧ waitP (s.cpu c).pc := fun c hc => by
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
    show s.g "lk_owner" (wch (upd s.cpu k c' c)) ≤ (upd s.cpu k c' c).l "tk" ∧
      (upd s.cpu k c' c).l "tk" < s.g "lk_next" (wch (upd s.cpu k c' c))
    rw [upd_ne _ _ _ _ e]; exact h.tk c hc'
  · intro c c2 hne h1 h2 e
    obtain ⟨e1, h1'⟩ := WW c h1
    obtain ⟨e2, h2'⟩ := WW c2 h2
    replace e : wch (upd s.cpu k c' c) = wch (upd s.cpu k c' c2) := e
    show (upd s.cpu k c' c).l "tk" ≠ (upd s.cpu k c' c2).l "tk"
    rw [upd_ne _ _ _ _ e1] at e ⊢; rw [upd_ne _ _ _ _ e2] at e ⊢
    exact h.tkU c c2 hne h1' h2' e
  · intro c c2 x h1 h2 e
    obtain ⟨e2, h2'⟩ := WW c2 h2
    replace h1 : Holds (upd s.cpu k c' c) x := h1
    replace e : wch (upd s.cpu k c' c2) = x := e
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
    replace hc : freshP (upd s.cpu k c' c).pc := hc
    show (upd s.cpu k c' c).l "sv" ≤ s.g "lk_owner" (wch (upd s.cpu k c' c))
    by_cases e : c = k
    · subst e; rw [upd_same] at hc; exact absurd hc hnf
    · rw [upd_ne _ _ _ _ e] at hc ⊢; exact h.sv c hc

/-- A chain served: CPU `k`, holding chain `b`, serves the next
ticket and holds `b` no longer. -/
theorem Chains.serve (h : Chains s) (k : Fin n) (c' : Cpu) (g' : Store) (b : Nat)
    (ho : ∀ x, g' "lk_owner" x = if x = b then s.g "lk_owner" x + 1 else s.g "lk_owner" x)
    (hn : ∀ x, g' "lk_next" x = s.g "lk_next" x)
    (hb : Holds (s.cpu k) b) (hnw : ¬ waitP c'.pc) (hnf : ¬ freshP c'.pc)
    (hH : ∀ x, Holds c' x → Holds (s.cpu k) x ∧ x ≠ b) :
    Chains { g := g', cpu := upd s.cpu k c', ctx := s.ctx } := by
  have HH : ∀ c x, Holds (upd s.cpu k c' c) x → Holds (s.cpu c) x ∧ x ≠ b := fun c x hx => by
    by_cases e : c = k
    · subst e; rw [upd_same] at hx; exact hH x hx
    · rw [upd_ne _ _ _ _ e] at hx
      exact ⟨hx, fun e' => e (h.one c k b (e' ▸ hx) hb)⟩
  have WW : ∀ c, waitP (upd s.cpu k c' c).pc → c ≠ k ∧ waitP (s.cpu c).pc := fun c hc => by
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
    show g' "lk_owner" (wch (upd s.cpu k c' c)) ≤ (upd s.cpu k c' c).l "tk" ∧
      (upd s.cpu k c' c).l "tk" < g' "lk_next" (wch (upd s.cpu k c' c))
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
    replace e : wch (upd s.cpu k c' c) = wch (upd s.cpu k c' c2) := e
    show (upd s.cpu k c' c).l "tk" ≠ (upd s.cpu k c' c2).l "tk"
    rw [upd_ne _ _ _ _ e1] at e ⊢; rw [upd_ne _ _ _ _ e2] at e ⊢
    exact h.tkU c c2 hne h1' h2' e
  · intro c c2 x h1 h2 e
    obtain ⟨a1, a2⟩ := HH c x h1
    obtain ⟨e2, h2'⟩ := WW c2 h2
    replace e : wch (upd s.cpu k c' c2) = x := e
    show (upd s.cpu k c' c2).l "tk" ≠ g' "lk_owner" x
    rw [upd_ne _ _ _ _ e2] at e ⊢
    rw [ho]; simp only [a2, ↓reduceIte]
    exact h.tkNot c c2 x a1 h2' e
  · intro c hc
    replace hc : freshP (upd s.cpu k c' c).pc := hc
    show (upd s.cpu k c' c).l "sv" ≤ g' "lk_owner" (wch (upd s.cpu k c' c))
    by_cases e : c = k
    · subst e; rw [upd_same] at hc; exact absurd hc hnf
    · rw [upd_ne _ _ _ _ e] at hc ⊢
      rw [ho]; have := h.sv c hc
      split <;> omega


/-! ## The per-CPU clauses across a write -/

/-- A CPU's clauses across a write that leaves alone the owner words
that name its thread, the `below` words of the locks it owns and its
own `current` word, the flag of its lock while it holds the lock's
chain in the block path, and its thread's base level, and leaves
every `on` word a lock or none. -/
theorem CpuOK.frame' {g g' : Store} {c : Cpu} (h : CpuOK g c)
    (ho : ∀ y, g' "owner" y = c.id + 1 ↔ g "owner" y = c.id + 1)
    (hb : ∀ y, g "owner" y = c.id + 1 → g' "below" y = g "below" y)
    (hc : g' "current" c.id = g "current" c.id)
    (hw : ((31 ≤ c.pc ∧ c.pc ≤ 33) ∨ (37 ≤ c.pc ∧ c.pc ≤ 218)) →
      g' "waiters" (c.l "l") = g "waiters" (c.l "l"))
    (hbs : g' "base" (c.id + 1) = g "base" (c.id + 1))
    (hon : ∀ τ, g' "on" τ ≤ NLOCKS) : CpuOK g' c where
  dead := h.dead
  cur := fun hp => by rw [hc]; exact h.cur hp
  meId := h.meId
  selfId := h.selfId
  lChosen := h.lChosen
  lRange := h.lRange
  lAbove := h.lAbove
  topB := h.topB
  topOwned := fun hp ht => (ho _).2 (h.topOwned hp ht)
  topPos := h.topPos
  wonA := fun hp => (ho _).2 (h.wonA hp)
  wonB := fun hp h0 => (ho _).2 (h.wonB hp h0)
  pushed := fun hp => by
    rw [hb _ (h.wonA (Or.inr (Or.inr (Or.inr hp))))]; exact h.pushed hp
  gave := fun hp e => h.gave hp ((ho _).1 e)
  relL := h.relL
  ownsA := fun hp y hy => h.ownsA hp y ((ho y).1 hy)
  ownsB := fun hp y hy => h.ownsB hp y ((ho y).1 hy)
  ownsC := fun hp h0 y hy => h.ownsC hp h0 y ((ho y).1 hy)
  stackOK := fun y hy hyt => by
    have hy' := (ho y).1 hy
    obtain ⟨a, b, c⟩ := h.stackOK y hy' hyt
    rw [hb y hy']
    exact ⟨a, fun hne => (ho _).2 (b hne), fun z hz hzy => c z ((ho z).1 hz) hzy⟩
  nbOK := fun hp => by
    obtain ⟨a, b, c⟩ := h.nbOK hp
    exact ⟨a, fun hne => (ho _).2 (b hne), fun z hz hzl => c z ((ho z).1 hz) hzl⟩
  chB := h.chB
  chHop := h.chHop
  hopNe := h.hopNe
  xNe := h.xNe
  chDrop := h.chDrop
  chOwn := h.chOwn
  flagOuter := fun hp => by rw [hw hp]; exact h.flagOuter hp
  pChosen := h.pChosen
  baseB := fun hp => by rw [hbs]; exact h.baseB hp
  bB := h.bB
  qB := h.qB
  rB := h.rB
  pB := h.pB
  qP := h.qP
  onB := hon
  l2B := h.l2B
  l2Pos := h.l2Pos
  xB := h.xB
  selfOff := h.selfOff

/-- The same of a write to neither `base` nor `on`. -/
theorem CpuOK.frame {g g' : Store} {c : Cpu} (h : CpuOK g c)
    (ho : ∀ y, g' "owner" y = c.id + 1 ↔ g "owner" y = c.id + 1)
    (hb : ∀ y, g "owner" y = c.id + 1 → g' "below" y = g "below" y)
    (hc : g' "current" c.id = g "current" c.id)
    (hw : ((31 ≤ c.pc ∧ c.pc ≤ 33) ∨ (37 ≤ c.pc ∧ c.pc ≤ 218)) →
      g' "waiters" (c.l "l") = g "waiters" (c.l "l"))
    (hbs : g' "base" = g "base" := by funext x; simp [Store.set_def])
    (hon : g' "on" = g "on" := by funext x; simp [Store.set_def]) : CpuOK g' c :=
  h.frame' ho hb hc hw (by rw [hbs]) (fun τ => by rw [hon]; exact h.onB τ)

/-- The clauses read six arrays of the store and no more. -/
theorem CpuOK.congr_g {g g' : Store} {c : Cpu} (h : CpuOK g c)
    (ho : g' "owner" = g "owner") (hb : g' "below" = g "below")
    (hc : g' "current" = g "current") (hw : g' "waiters" = g "waiters")
    (hbs : g' "base" = g "base") (hon : g' "on" = g "on") : CpuOK g' c :=
  h.frame (fun y => by rw [ho]) (fun y _ => by rw [hb]) (by rw [hc]) (fun _ => by rw [hw]) hbs hon

/-! ## Assembling a step -/

/-- The invariant after a step of CPU `k`, from its parts. -/
theorem Inv.mk' (h : Inv s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hid : c'.id = (s.cpu k).id) (hcpu : CpuOK g' c')
    (hoth : ∀ c, c ≠ k → CpuOK g' (s.cpu c))
    (hch : Chains { g := g', cpu := upd s.cpu k c', ctx := s.ctx }) :
    Inv { g := g', cpu := upd s.cpu k c', ctx := s.ctx } where
  ids := forall_upd (P := fun c x => x.id = c.val) h.ids (hid.trans (h.ids k))
  cpu := fun c => by
    show CpuOK g' (upd s.cpu k c' c)
    by_cases e : c = k
    · subst e; rw [upd_same]; exact hcpu
    · rw [upd_ne _ _ _ _ e]; exact hoth c e
  chains := hch

theorem wch_eq {c c' : Cpu} (e : hopP c.pc ↔ hopP c'.pc) (h1 : c'.l "ch" = c.l "ch")
    (h2 : c'.l "b" = c.l "b") : wch c' = wch c := by
  unfold wch
  rw [h1, h2]
  by_cases hh : hopP c.pc
  · simp only [eq_true hh, eq_true (e.1 hh), ↓reduceIte]
  · simp only [eq_false hh, eq_false (fun a => hh (e.2 a)), ↓reduceIte]

/-- What `rolesOK` says, of two CPUs a step apart. -/
theorem rolesOK_sound {c c' : Cpu} {x : Option String}
    (hl : ∀ y, x ≠ some y → c'.l y = c.l y) (hid : c'.id = c.id)
    (h : rolesOK c.pc c'.pc x = true) :
    (∀ b, Holds c' b → Holds c b) ∧
    (waitP c'.pc → waitP c.pc ∧ wch c' = wch c ∧ c'.l "tk" = c.l "tk") ∧
    (freshP c'.pc → freshP c.pc ∧ wch c' = wch c ∧ c'.l "sv" = c.l "sv") := by
  unfold rolesOK at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, beq_iff_eq, decide_eq_decide] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨fun b hb => ?_, fun hw => ?_, fun hf => ?_⟩
  · rw [← Holds_fm] at hb ⊢
    exact Fm.imp_sound hl hid h1 hb
  · rcases h2 with h2 | ⟨⟨a, e⟩, f⟩
    · exact absurd hw h2
    · have F := notIn_frame f hl
      exact ⟨a, wch_eq e (F "ch" (by simp)) (F "b" (by simp)), F "tk" (by simp)⟩
  · rcases h3 with h3 | ⟨⟨a, e⟩, f⟩
    · exact absurd hf h3
    · have F := notIn_frame f hl
      exact ⟨a, wch_eq e (F "ch" (by simp)) (F "b" (by simp)), F "sv" (by simp)⟩

/-- A step that writes neither word of a chain lock and gains its CPU
no role, from the kernel's two checks of it: the clauses carried,
the excepted ones as goals, and the other CPUs' clauses asked of
the step where it writes a word they read. -/
theorem Inv.wr (h : Inv s) (k : Fin n) (c' : Cpu) (g' : Store) {p q : Nat}
    {x w : Option String} {ex : List Nat}
    (hk : carryOK p q x w ex 0 cpuCl = true) (hr : rolesOK p q x = true)
    (hp : (s.cpu k).pc = p) (hq : c'.pc = q) (hg : ∀ u, w ≠ some u → g' u = s.g u)
    (hl : ∀ y, x ≠ some y → c'.l y = (s.cpu k).l y) (hid : c'.id = (s.cpu k).id)
    (hlo : w ≠ some "lk_owner") (hln : w ≠ some "lk_next")
    (hoth : ∀ c, c ≠ k → CpuOK g' (s.cpu c)) (hex : Obls g' c' cpuCl ex) :
    Inv { g := g', cpu := upd s.cpu k c', ctx := s.ctx } := by
  subst hp; subst hq
  obtain ⟨r1, r2, r3⟩ := rolesOK_sound hl hid hr
  refine h.mk' k c' g' hid (CpuOK.carry hk (h.cpu k) rfl rfl hg hl hid hex) hoth
    (h.chains.keep k c' g' (fun b => ⟨by rw [hg _ hlo], by rw [hg _ hln]⟩) r1 r2
      (fun hf => ?_))
  obtain ⟨a, b, c⟩ := r3 hf
  rw [c, b]; exact h.chains.sv k a

/-- The same of a step that writes no word. -/
theorem Inv.loc (h : Inv s) (k : Fin n) (c' : Cpu) {p q : Nat} {x : Option String}
    {ex : List Nat} (hk : carryOK p q x none ex 0 cpuCl = true) (hr : rolesOK p q x = true)
    (hp : (s.cpu k).pc = p) (hq : c'.pc = q)
    (hl : ∀ y, x ≠ some y → c'.l y = (s.cpu k).l y) (hid : c'.id = (s.cpu k).id)
    (hex : Obls s.g c' cpuCl ex) :
    Inv { g := s.g, cpu := upd s.cpu k c', ctx := s.ctx } :=
  h.wr k c' s.g hk hr hp hq (fun _ _ => rfl) hl hid (by simp) (by simp) (fun c _ => h.cpu c) hex

/-! ## The table -/

/-- The instruction at `p` writes none of the eight words the
invariant reads, and each step it can make carries every clause and
gains its CPU no role. -/
def okN (p : Nat) (ins : Instr) : Bool :=
  ins.plain && ins.keepsW "owner" && ins.keepsW "below" && ins.keepsW "current" &&
  ins.keepsW "waiters" && ins.keepsW "lk_owner" && ins.keepsW "lk_next" &&
  ins.keepsW "base" && ins.keepsW "on" &&
  (ins.nextPcs p).all fun q => carryOK p q ins.def? none [] 0 cpuCl && rolesOK p q ins.def?

/-- An instruction that passes keeps the invariant. -/
theorem neutral_step {k : Fin n} {v : Nat} {ins : Instr} (h : Inv s)
    (hi : prog[(s.cpu k).pc]? = some ins) (hx : okN (s.cpu k).pc ins = true) :
    Inv (step prog s k v) := by
  simp only [okN, Bool.and_eq_true, List.all_eq_true] at hx
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hpl, k1⟩, k2⟩, k3⟩, k6⟩, k4⟩, k5⟩, k7⟩, k8⟩, hq⟩ := hx
  rw [step_plain hi hpl]
  obtain ⟨c1, c2⟩ := hq _ (Wait.exec_pc_mem s.g (s.cpu k) v ins)
  have hl := exec_frame s.g (s.cpu k) v ins
  have hid := Wait.exec_id s.g (s.cpu k) v ins
  obtain ⟨r1, r2, r3⟩ := rolesOK_sound hl hid c2
  refine h.mk' k _ _ hid
    ((CpuOK.carry c1 (h.cpu k) rfl rfl (fun _ _ => rfl) hl hid trivial).congr_g
      (exec_keepsW k1 _ _ _) (exec_keepsW k2 _ _ _) (exec_keepsW k3 _ _ _)
      (exec_keepsW k6 _ _ _) (exec_keepsW k7 _ _ _) (exec_keepsW k8 _ _ _))
    (fun c _ => (h.cpu c).congr_g (exec_keepsW k1 _ _ _) (exec_keepsW k2 _ _ _)
      (exec_keepsW k3 _ _ _) (exec_keepsW k6 _ _ _) (exec_keepsW k7 _ _ _)
      (exec_keepsW k8 _ _ _))
    (h.chains.keep k _ _ (fun b => ⟨by rw [exec_keepsW k4], by rw [exec_keepsW k5]⟩) r1 r2
      (fun hf => ?_))
  obtain ⟨a, b, c⟩ := r3 hf
  rw [c, b]; exact h.chains.sv k a

/-- The listing, as a term the kernel reads. -/
def progL : { L : List Instr // prog = L } := ⟨_, prog_eq⟩

set_option maxRecDepth 100000 in
/-- **The table.** Every instruction but the 66 of `namedPcs`
passes `okN`. -/
theorem tbl : allPcs progL.1 351 (fun p => namedPcs.contains p) okN = true := by
  decide +kernel

/-- A CPU at a pc of the table keeps the invariant. -/
theorem table_step {k : Fin n} {v : Nat} (h : Inv s) (hN : (s.cpu k).pc < 351)
    (hx : namedPcs.contains (s.cpu k).pc = false) : Inv (step prog s k v) := by
  obtain ⟨ins, hi, ho⟩ := allPcs_get tbl hN hx
  rw [← progL.2] at hi
  exact neutral_step h hi ho

/-! ## The cases by name

Each begins with the old clauses in force at the pc as plain facts
(`kf`), runs the instruction (`step_simp`), and gives the step's
lemma the kernel's check; what is left is the excepted clauses,
opened in their own words (`obs`). -/

-- `step_simp` crosses the listing to the pc.
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

set_option hygiene false in
/-- The old clauses of CPU `k`, cut at the pc: the ones in force as
`f_name`, the others gone. -/
macro "kf " hp:ident : tactic => `(tactic| (
  have f_dead := (h.cpu k).dead
  have f_cur := (h.cpu k).cur
  have f_meId := (h.cpu k).meId
  have f_selfId := (h.cpu k).selfId
  have f_lChosen := (h.cpu k).lChosen
  have f_lRange := (h.cpu k).lRange
  have f_lAbove := (h.cpu k).lAbove
  have f_topB := (h.cpu k).topB
  have f_topOwned := (h.cpu k).topOwned
  have f_topPos := (h.cpu k).topPos
  have f_wonA := (h.cpu k).wonA
  have f_wonB := (h.cpu k).wonB
  have f_pushed := (h.cpu k).pushed
  have f_gave := (h.cpu k).gave
  have f_relL := (h.cpu k).relL
  have f_ownsA := (h.cpu k).ownsA
  have f_ownsB := (h.cpu k).ownsB
  have f_ownsC := (h.cpu k).ownsC
  have f_stackOK := (h.cpu k).stackOK
  have f_nbOK := (h.cpu k).nbOK
  have f_chB := (h.cpu k).chB
  have f_chHop := (h.cpu k).chHop
  have f_hopNe := (h.cpu k).hopNe
  have f_xNe := (h.cpu k).xNe
  have f_chDrop := (h.cpu k).chDrop
  have f_chOwn := (h.cpu k).chOwn
  have f_flagOuter := (h.cpu k).flagOuter
  have f_pChosen := (h.cpu k).pChosen
  have f_baseB := (h.cpu k).baseB
  have f_bB := (h.cpu k).bB
  have f_qB := (h.cpu k).qB
  have f_rB := (h.cpu k).rB
  have f_pB := (h.cpu k).pB
  have f_qP := (h.cpu k).qP
  have f_onB := (h.cpu k).onB
  have f_l2B := (h.cpu k).l2B
  have f_l2Pos := (h.cpu k).l2Pos
  have f_xB := (h.cpu k).xB
  have f_selfOff := (h.cpu k).selfOff
  cut_simp [$hp:ident] at f_dead f_cur f_meId f_selfId f_lChosen f_lRange f_lAbove f_topOwned
  cut_simp [$hp:ident] at f_topPos f_wonA f_wonB f_pushed f_gave f_relL f_ownsA f_ownsB f_ownsC
  cut_simp [$hp:ident] at f_nbOK f_chB f_chHop f_hopNe f_xNe f_chDrop f_chOwn f_flagOuter
  cut_simp [$hp:ident] at f_pChosen f_baseB f_bB f_qB f_rB f_pB f_qP f_l2B f_l2Pos
  cut_simp [$hp:ident] at f_xB f_selfOff))

/-- The excepted clauses, each in its own words. -/
macro "obs" : tactic => `(tactic| simp only [Obls, ob_dead, ob_cur, ob_meId, ob_selfId,
  ob_lChosen, ob_lRange, ob_lAbove, ob_topB, ob_topOwned, ob_topPos, ob_wonA, ob_wonB,
  ob_pushed, ob_gave, ob_relL, ob_ownsA, ob_ownsB, ob_ownsC, ob_stackOK, ob_nbOK, ob_chB,
  ob_chHop, ob_hopNe, ob_xNe, ob_chDrop, ob_chOwn, ob_flagOuter, ob_pChosen, ob_baseB, ob_bB,
  ob_qB, ob_rB, ob_pB, ob_qP, ob_onB, ob_l2B, ob_l2Pos, ob_xB, ob_selfOff])

/-- A range of the tickets' at a numeral pc, decided. -/
macro "rp0" : tactic => `(tactic| simp [waitP, freshP])
macro "rp " hp:ident : tactic => `(tactic| simp [waitP, freshP, $hp:ident])

set_option hygiene false in
/-- A step that writes no word and gains no role, nothing excepted or
the excepted clauses left as the goal. -/
macro "loc_k " hp:ident ck:ident rk:ident : tactic => `(tactic| (
  refine h.loc k _ $ck $rk $hp rfl (by frame_l) rfl ?_
  first | exact trivial | obs))

theorem step_0 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 0) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq
  refine h.wr k _ _ ck_0_1 rk_0_1 hp rfl (by frame_g) (by frame_l) rfl (by simp) (by simp)
    (fun c hck => (h.cpu c).frame (fun y => by simp [Store.set_def])
      (fun y _ => by simp [Store.set_def]) ?_ (fun _ => by simp [Store.set_def])) ?_
  · have : (s.cpu c).id ≠ (s.cpu k).id := by
      rw [h.ids c, h.ids k]; exact fun e => hck (Fin.ext e)
    simp [Store.set_def, this]
  · obs; simp [Store.set_def]

theorem step_8 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 8) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq
  loc_k hp ck_8_9 rk_8_9
  refine ⟨fun _ => ?_, trivial⟩
  simp only [upd_same, NLOCKS]
  by_cases hv : v < 3 <;> simp [hv]

theorem step_9 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 9) :
    Inv (step prog s k v) := by
  kf hp
  step_simp hp prog_eq
  loc_k hp ck_9_10 rk_9_10
  refine ⟨fun _ => ?_, trivial⟩
  simp only [upd_same, NLOCKS] at f_lChosen ⊢
  omega

theorem step_10 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 10) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq
  split <;> rename_i hc
  · loc_k hp ck_10_11 rk_10_11
    exact ⟨fun _ => of_decide_eq_true hc, trivial⟩
  · loc_k hp ck_10_229 rk_10_229

theorem step_11 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 11) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq
  loc_k hp ck_11_12 rk_11_12
  simp [upd_apply]

theorem step_12 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 12) :
    Inv (step prog s k v) := by
  kf hp
  step_simp hp prog_eq
  loc_k hp ck_12_13 rk_12_13
  simp [upd_apply, f_meId, f_cur]

theorem step_13 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 13) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq
  simp only [↓reduceIte]
  loc_k hp ck_13_14 rk_13_14

set_option hygiene false in
/-- The lock's compare-and-swap, at 14 and at 31. Won: the word names
the thread, which no other CPU's clause reads as its own. Lost:
nothing is written. -/
macro "cas_k " hp:ident ck:ident rk:ident : tactic => `(tactic| (
  kf $hp
  have hidk := h.ids k
  by_cases h0 : s.g "owner" ((s.cpu k).l "l") = 0
  · step_simp $hp prog_eq
    simp only [h0, ↓reduceIte]
    refine h.wr k _ _ $ck $rk $hp rfl (by frame_g) (by frame_l) rfl (by simp) (by simp)
      (fun c hck => (h.cpu c).frame (fun y => ?_) (fun y _ => by simp [Store.set_def])
        (by simp [Store.set_def])
      (fun _ => by simp [Store.set_def])) ?_
    · have hne : (s.cpu k).id + 1 ≠ (s.cpu c).id + 1 := by
        rw [h.ids c, hidk]; exact fun e => hck (Fin.ext (by omega))
      by_cases e : y = (s.cpu k).l "l"
      · subst e
        simp only [Store.set_def, f_selfId, h0, and_self, ↓reduceIte]
        constructor
        · intro a; exact absurd a hne
        · intro a; omega
      · simp [Store.set_def, e]
    · obs
      refine ⟨fun _ ht => ?_, fun _ _ => ?_, fun _ y hy => ?_, fun _ ho => ?_,
        fun _ y hy hyt => ?_, trivial⟩
      · have hne : (s.cpu k).l "top" ≠ (s.cpu k).l "l" := by omega
        simpa [Store.set_def, upd_apply, hne] using f_topOwned ht
      · simp [Store.set_def, upd_apply, f_selfId]
      · by_cases e : y = (s.cpu k).l "l"
        · exact Or.inr (by simpa [upd_apply] using e)
        · refine Or.inl ?_
          have := f_ownsA y (by simpa [Store.set_def, e] using hy)
          simpa [upd_apply] using this
      · exact absurd (by simp [upd_apply]) ho
      · have hyt' : y ≤ (s.cpu k).l "top" := by simpa [upd_apply] using hyt
        have e : y ≠ (s.cpu k).l "l" := by omega
        have hy' : s.g "owner" y = (s.cpu k).id + 1 := by simpa [Store.set_def, e] using hy
        obtain ⟨a, b, c⟩ := f_stackOK y hy' hyt'
        have e2 : s.g "below" y ≠ (s.cpu k).l "l" := by omega
        refine ⟨by simpa [Store.set_def] using a, fun hb => ?_, fun z hz hzy => ?_⟩
        · have := b (by simpa [Store.set_def] using hb)
          simpa [Store.set_def, e2] using this
        · have e3 : z ≠ (s.cpu k).l "l" := by omega
          have := c z (by simpa [Store.set_def, e3] using hz) hzy
          simpa [Store.set_def] using this
  · step_simp $hp prog_eq
    simp only [h0, ↓reduceIte]
    refine h.wr k _ _ $ck $rk $hp rfl (fun _ _ => rfl) (by frame_l) rfl (by simp) (by simp)
      (fun c _ => h.cpu c) ?_
    obs
    refine ⟨fun _ ht => ?_, fun _ ho => ?_, fun _ y hy => ?_, fun _ _ y hy => ?_,
      fun _ y hy hyt => ?_, trivial⟩
    · simpa [upd_apply] using f_topOwned (by simpa [upd_apply] using ht)
    · exact absurd (by simpa [upd_apply] using ho) h0
    · exact Or.inl (by simpa [upd_apply] using f_ownsA y hy)
    · simpa [upd_apply] using f_ownsA y hy
    · simpa [upd_apply] using f_stackOK y hy (by simpa [upd_apply] using hyt)))

theorem step_14 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 14) :
    Inv (step prog s k v) := by
  cas_k hp ck_14_15 rk_14_15

theorem step_31 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 31) :
    Inv (step prog s k v) := by
  cas_k hp ck_31_32 rk_31_32

theorem step_15 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 15) :
    Inv (step prog s k v) := by
  kf hp
  step_simp hp prog_eq
  split <;> rename_i hc
  · loc_k hp ck_15_16 rk_15_16
    exact ⟨fun _ => f_wonB (by simpa using hc), trivial⟩
  · loc_k hp ck_15_18 rk_15_18
    exact ⟨fun _ => f_ownsC (by simpa using hc), trivial⟩

theorem step_32 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 32) :
    Inv (step prog s k v) := by
  kf hp
  step_simp hp prog_eq
  split <;> rename_i hc
  · loc_k hp ck_32_33 rk_32_33
    exact ⟨fun _ => f_wonB (by simpa using hc), trivial⟩
  · loc_k hp ck_32_37 rk_32_37
    exact ⟨fun _ => f_ownsC (by simpa using hc), trivial⟩

theorem step_22 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 22) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq
  loc_k hp ck_22_23 rk_22_23
  simp [upd_apply]

theorem step_240 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 240) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq
  loc_k hp ck_240_241 rk_240_241
  simp [upd_apply]

theorem step_37 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 37) :
    Inv (step prog s k v) := by
  kf hp
  step_simp hp prog_eq
  loc_k hp ck_37_38 rk_37_38
  simp [upd_apply, f_cur]

theorem step_89 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 89) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq
  loc_k hp ck_89_90 rk_89_90
  simp [upd_apply]

theorem step_161 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 161) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq
  loc_k hp ck_161_162 rk_161_162
  simp [upd_apply]

theorem step_168 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 168) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq
  loc_k hp ck_168_169 rk_168_169
  simp [upd_apply]

theorem step_215 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 215) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq
  loc_k hp ck_215_216 rk_215_216
  simp [upd_apply]

theorem step_88 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 88) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq
  split <;> rename_i hc
  · loc_k hp ck_88_89 rk_88_89
    exact ⟨fun _ => by simpa using hc, trivial⟩
  · loc_k hp ck_88_93 rk_88_93

theorem step_160 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 160) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq
  split <;> rename_i hc
  · loc_k hp ck_160_161 rk_160_161
    exact ⟨fun _ => by simpa using hc, trivial⟩
  · loc_k hp ck_160_165 rk_160_165

theorem step_94 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 94) :
    Inv (step prog s k v) :=
  ((h.cpu k).dead (Or.inl hp)).elim

theorem step_182 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 182) :
    Inv (step prog s k v) :=
  ((h.cpu k).dead (Or.inr hp)).elim

theorem step_231 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 231) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq
  split <;> rename_i hc
  · loc_k hp ck_231_232 rk_231_232
  · loc_k hp ck_231_233 rk_231_233
    exact ⟨fun _ => by simpa using hc, trivial⟩

theorem step_233 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 233) :
    Inv (step prog s k v) := by
  kf hp
  step_simp hp prog_eq
  loc_k hp ck_233_234 rk_233_234
  simpa [upd_apply] using f_topPos

theorem step_234 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 234) :
    Inv (step prog s k v) := by
  kf hp
  step_simp hp prog_eq
  loc_k hp ck_234_235 rk_234_235
  have hown := f_topOwned (by rw [← f_relL.1]; exact f_relL.2)
  rw [← f_relL.1] at hown
  obtain ⟨a, b, c⟩ := f_stackOK _ hown (by omega)
  refine ⟨fun _ => ?_, trivial⟩
  simp only [upd_apply]
  simpa using ⟨a, b, c⟩

/-! ### The flag's two writes -/

theorem step_30 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 30) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq
  refine h.wr k _ _ ck_30_31 rk_30_31 hp rfl (by frame_g) (by frame_l) rfl (by simp) (by simp)
    (fun c hck => (h.cpu c).frame (fun y => by simp [Store.set_def])
      (fun y _ => by simp [Store.set_def]) (by simp [Store.set_def]) (fun hr => ?_)) ?_
  · have := (h.cpu c).flagOuter hr
    by_cases e : (s.cpu c).l "l" = (s.cpu k).l "l"
    · simp [Store.set_def, e, ← this]
    · simp [Store.set_def, e]
  · obs; simp [Store.set_def, upd_apply]

/-- The release's clear. No CPU in the block path of the same lock
reads it: that CPU and the releaser would hold one chain. -/
theorem step_341 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 341) :
    Inv (step prog s k v) := by
  have hrel : Holds (s.cpu k) ((s.cpu k).l "l") := Or.inl ⟨Or.inr (by rw [hp]; decide), rfl⟩
  step_simp hp prog_eq
  refine h.wr k _ _ ck_341_342 rk_341_342 hp rfl (by frame_g) (by frame_l) rfl (by simp)
    (by simp) (fun c hck => (h.cpu c).frame (fun y => by simp [Store.set_def])
      (fun y _ => by simp [Store.set_def]) (by simp [Store.set_def]) (fun hr => ?_)) trivial
  have e : (s.cpu c).l "l" ≠ (s.cpu k).l "l" := fun e =>
    hck (h.chains.one c k _ (Or.inl ⟨Or.inl (by unfold outerP; omega), e.symm⟩) hrel)
  simp [Store.set_def, e]

/-! ### The stack's three writes -/

theorem step_226 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 226) :
    Inv (step prog s k v) := by
  kf hp
  have hidk := h.ids k
  step_simp hp prog_eq
  refine h.wr k _ _ ck_226_227 rk_226_227 hp rfl (by frame_g) (by frame_l) rfl (by simp)
    (by simp) (fun c hck => (h.cpu c).frame (fun y => by simp [Store.set_def])
      (fun y hy => ?_) (by simp [Store.set_def])
      (fun _ => by simp [Store.set_def])) ?_
  · have e : y ≠ (s.cpu k).l "l" := by
      intro e; rw [e, f_wonA, h.ids c, hidk] at hy
      exact hck (Fin.ext (by omega))
    simp [Store.set_def, e]
  · obs
    refine ⟨fun _ => by simp [Store.set_def, upd_apply], fun _ y hy hyt => ?_, trivial⟩
    have hyt' : y ≤ (s.cpu k).l "top" := by simpa [upd_apply] using hyt
    have e : y ≠ (s.cpu k).l "l" := by omega
    have hy' : s.g "owner" y = (s.cpu k).id + 1 := by simpa [Store.set_def] using hy
    simpa [Store.set_def, e] using f_stackOK y hy' hyt'

theorem step_227 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 227) :
    Inv (step prog s k v) := by
  kf hp
  step_simp hp prog_eq
  loc_k hp ck_227_228 rk_227_228
  refine ⟨fun _ => ?_, fun _ _ => ?_, fun _ y hy => ?_, fun _ y hy hyt => ?_, trivial⟩
  · simpa [upd_apply] using f_lRange.2
  · simpa [upd_apply] using f_wonA
  · rcases f_ownsB y hy with a | a
    · simp only [upd_same]; omega
    · simp only [upd_same]; omega
  · rcases f_ownsB y hy with a | a
    · exact f_stackOK y hy a
    · subst a
      rw [f_pushed]
      refine ⟨f_lAbove, fun ht => f_topOwned ht, fun z hz hzl => ?_⟩
      rcases f_ownsB z hz with a | a <;> omega

theorem step_235 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 235) :
    Inv (step prog s k v) := by
  kf hp
  have hidk := h.ids k
  have hown := f_topOwned (by rw [← f_relL.1]; exact f_relL.2)
  rw [← f_relL.1] at hown
  step_simp hp prog_eq
  refine h.wr k _ _ ck_235_236 rk_235_236 hp rfl (by frame_g) (by frame_l) rfl (by simp)
    (by simp) (fun c hck => (h.cpu c).frame (fun y => ?_)
      (fun y _ => by simp [Store.set_def]) (by simp [Store.set_def])
      (fun _ => by simp [Store.set_def])) ?_
  · have hne : (s.cpu k).id + 1 ≠ (s.cpu c).id + 1 := by
      rw [h.ids c, hidk]; exact fun e => hck (Fin.ext (by omega))
    by_cases e : y = (s.cpu k).l "l"
    · subst e
      simp only [Store.set_def, and_self, ↓reduceIte, hown]
      constructor
      · intro a; omega
      · intro a; exact absurd a hne
    · simp [Store.set_def, e]
  · obs
    have hno : ∀ y, (s.g.set "owner" ((s.cpu k).l "l") 0) "owner" y = (s.cpu k).id + 1 →
        y ≠ (s.cpu k).l "l" ∧ s.g "owner" y = (s.cpu k).id + 1 := fun y hy => by
      by_cases e : y = (s.cpu k).l "l"
      · subst e; simp [Store.set_def] at hy
      · exact ⟨e, by simpa [Store.set_def, e] using hy⟩
    have hon : ∀ y, y ≠ (s.cpu k).l "l" → s.g "owner" y = (s.cpu k).id + 1 →
        (s.g.set "owner" ((s.cpu k).l "l") 0) "owner" y = (s.cpu k).id + 1 := fun y e hy => by
      simpa [Store.set_def, e] using hy
    obtain ⟨n1, n2, n3⟩ := f_nbOK
    refine ⟨fun _ => by simp [Store.set_def, upd_apply], fun _ y hy => ?_,
      fun _ y hy hyt => ?_, fun _ => ⟨?_, fun hnb => ?_, fun z hz hzl => ?_⟩, trivial⟩
    · simpa [upd_apply] using f_ownsA y (hno y hy).2
    · obtain ⟨e, hy'⟩ := hno y hy
      have hyt' : y ≤ (s.cpu k).l "top" := by simpa [upd_apply] using hyt
      obtain ⟨a, b, c⟩ := f_stackOK y hy' hyt'
      have e2 : s.g "below" y ≠ (s.cpu k).l "l" := by omega
      refine ⟨by simpa [Store.set_def] using a, fun hb => ?_, fun z hz hzy => ?_⟩
      · have hb' : s.g "below" y ≠ 0 := by simpa [Store.set_def] using hb
        have := hon _ e2 (b hb')
        simpa [Store.set_def] using this
      · have := c z (hno z hz).2 hzy
        simpa [Store.set_def] using this
    · simpa [upd_apply] using n1
    · have hnb' : (s.cpu k).l "nb" ≠ 0 := by simpa [upd_apply] using hnb
      have := hon _ (by omega) (n2 hnb')
      simpa [upd_apply] using this
    · have := n3 z (hno z hz).2 (by simpa [upd_apply] using hzl)
      simpa [upd_apply] using this

theorem step_345 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 345) :
    Inv (step prog s k v) := by
  kf hp
  obtain ⟨n1, n2, n3⟩ := f_nbOK
  step_simp hp prog_eq
  loc_k hp ck_345_346 rk_345_346
  have hlt : ∀ y, s.g "owner" y = (s.cpu k).id + 1 → y ≤ (s.cpu k).l "nb" := fun y hy => by
    have a := f_ownsA y hy
    have e : y ≠ (s.cpu k).l "l" := fun e => f_gave (e ▸ hy)
    exact n3 y hy (by omega)
  refine ⟨fun _ => ?_, fun _ ht => ?_, fun _ y hy => ?_, fun _ y hy hyt => ?_, trivial⟩
  · simp only [upd_same]; omega
  · simpa [upd_apply] using n2 (by simpa [upd_apply] using ht)
  · simpa [upd_apply] using hlt y hy
  · exact f_stackOK y hy (by have := hlt y hy; omega)

/-! ### The levels, and where a thread sleeps -/

theorem step_3 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 3) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq
  loc_k hp ck_3_4 rk_3_4
  refine ⟨fun _ => ?_, trivial⟩
  simp only [upd_same, NPRIO, Concurrency.Lend.NPRIO]
  by_cases hv : v < 4 <;> simp [hv]

theorem step_4 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 4) :
    Inv (step prog s k v) := by
  kf hp
  step_simp hp prog_eq
  refine h.wr k _ _ ck_4_5 rk_4_5 hp rfl (by frame_g) (by frame_l) rfl (by simp) (by simp)
    (fun c hck => (h.cpu c).frame' (fun y => by simp [Store.set_def])
      (fun y _ => by simp [Store.set_def]) (by simp [Store.set_def])
      (fun _ => by simp [Store.set_def]) ?_
      (fun τ => by simpa [Store.set_def] using (h.cpu c).onB τ)) ?_
  · have : (s.cpu c).id ≠ (s.cpu k).id := by
      rw [h.ids c, h.ids k]; exact fun e => hck (Fin.ext e)
    simp [Store.set_def, this]
  · obs
    refine ⟨fun _ => ?_, trivial⟩
    simpa [Store.set_def, upd_apply] using f_pChosen

set_option hygiene false in
/-- An exchange on `on`: the value is a lock or none, which is all
any clause reads of the word. -/
macro "on_k " hp:ident ck:ident rk:ident : tactic => `(tactic| (
  kf $hp
  step_simp $hp prog_eq
  refine h.wr k _ _ $ck $rk $hp rfl (by frame_g) (by frame_l) rfl (by simp) (by simp)
    (fun c hck => (h.cpu c).frame' (fun y => by simp [Store.set_def])
      (fun y _ => by simp [Store.set_def]) (by simp [Store.set_def])
      (fun _ => by simp [Store.set_def]) (by simp [Store.set_def]) (fun τ => ?_)) ?_
  · simp only [Store.set_def, true_and]
    split
    · first | exact f_lRange.2 | exact Nat.zero_le _
    · exact f_onB τ
  · obs
    refine ⟨fun _ τ => ?_, trivial⟩
    simp only [Store.set_def, true_and]
    split
    · first | exact f_lRange.2 | exact Nat.zero_le _
    · exact f_onB τ))

theorem step_38 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 38) :
    Inv (step prog s k v) := by
  on_k hp ck_38_39 rk_38_39

theorem step_279 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 279) :
    Inv (step prog s k v) := by
  on_k hp ck_279_280 rk_279_280

theorem step_50 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 50) :
    Inv (step prog s k v) := by
  kf hp
  step_simp hp prog_eq
  loc_k hp ck_50_51 rk_50_51
  refine ⟨fun _ => ?_, trivial⟩
  simpa [upd_apply, f_selfId] using f_baseB

theorem step_52 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 52) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq
  split <;> rename_i hc
  · loc_k hp ck_52_53 rk_52_53
    exact ⟨fun _ => of_decide_eq_true hc, trivial⟩
  · loc_k hp ck_52_61 rk_52_61

theorem step_56 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 56) :
    Inv (step prog s k v) := by
  kf hp
  step_simp hp prog_eq
  loc_k hp ck_56_57 rk_56_57
  refine ⟨fun _ => ?_, trivial⟩
  simp only [upd_same]; omega

theorem step_61 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 61) :
    Inv (step prog s k v) := by
  kf hp
  step_simp hp prog_eq
  loc_k hp ck_61_62 rk_61_62
  refine ⟨fun _ => ?_, trivial⟩
  simpa [upd_apply] using f_bB

theorem step_62 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 62) :
    Inv (step prog s k v) := by
  kf hp
  step_simp hp prog_eq
  loc_k hp ck_62_63 rk_62_63
  refine ⟨fun _ => ?_, trivial⟩
  simpa [upd_apply] using f_rB

theorem step_100 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 100) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq
  split <;> rename_i hc
  · loc_k hp ck_100_101 rk_100_101
    exact ⟨fun _ => of_decide_eq_true hc, trivial⟩
  · loc_k hp ck_100_108 rk_100_108

theorem step_103 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 103) :
    Inv (step prog s k v) := by
  kf hp
  step_simp hp prog_eq
  loc_k hp ck_103_104 rk_103_104
  refine ⟨fun _ => ?_, trivial⟩
  simp only [upd_same]; omega

theorem step_159 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 159) :
    Inv (step prog s k v) := by
  kf hp
  step_simp hp prog_eq
  loc_k hp ck_159_160 rk_159_160
  refine ⟨fun _ => ?_, trivial⟩
  simpa [upd_apply] using f_onB _

theorem step_347 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 347) :
    Inv (step prog s k v) := by
  kf hp
  step_simp hp prog_eq
  loc_k hp ck_347_348 rk_347_348
  simp [upd_apply, f_cur]

theorem step_165 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 165) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq
  split <;> rename_i hc
  · loc_k hp ck_165_166 rk_165_166
  · loc_k hp ck_165_168 rk_165_168
    exact ⟨fun _ => by simpa using hc, trivial⟩

/-! ### The chain locks' steps -/

set_option hygiene false in
/-- A ticket drawn for the chain named by local `nm`. -/
macro "draw_k " hp:ident ck:ident nm:str : tactic => `(tactic| (
  step_simp $hp prog_eq
  refine h.mk' k _ _ rfl
    (CpuOK.carry $ck (h.cpu k) $hp rfl (by frame_g) (by frame_l) rfl trivial)
    (fun c _ => (h.cpu c).frame (fun y => by simp [Store.set_def])
      (fun y _ => by simp [Store.set_def]) (by simp [Store.set_def])
      (fun _ => by simp [Store.set_def]))
    (h.chains.draw k _ _ ((s.cpu k).l $nm) (fun x => by simp [Store.set_def])
      (fun x => by by_cases e : x = (s.cpu k).l $nm <;> simp [Store.set_def, e])
      (by simp [waitP, freshP, $hp:ident]) (by rp0)
      (by simp [Holds, outerP, relP, hopNewP, hopOldP, $hp:ident, upd_apply])
      (by simp [wch, hopP, waitP, freshP, upd_apply]) (by simp [upd_apply]))))

theorem step_24 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 24) :
    Inv (step prog s k v) := by
  draw_k hp ck_24_25 "b"

theorem step_170 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 170) :
    Inv (step prog s k v) := by
  draw_k hp ck_170_171 "ch"

theorem step_242 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 242) :
    Inv (step prog s k v) := by
  draw_k hp ck_242_243 "b"

set_option hygiene false in
/-- A read of the owner word of the chain waited for. -/
macro "sv_k " hp:ident ck:ident : tactic => `(tactic| (
  step_simp $hp prog_eq
  refine h.mk' k _ _ rfl
    (CpuOK.carry $ck (h.cpu k) $hp rfl (fun _ _ => rfl) (by frame_l) rfl trivial)
    (fun c _ => h.cpu c)
    (h.chains.keep k _ _ (fun b => ⟨rfl, rfl⟩)
      (by simp [Holds, outerP, relP, hopNewP, hopOldP, $hp:ident, upd_apply])
      (by simp [wch, hopP, waitP, freshP, $hp:ident, upd_apply])
      (by simp [wch, hopP, waitP, freshP, upd_apply]))))

theorem step_25 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 25) :
    Inv (step prog s k v) := by
  sv_k hp ck_25_26

theorem step_28 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 28) :
    Inv (step prog s k v) := by
  sv_k hp ck_28_29

theorem step_171 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 171) :
    Inv (step prog s k v) := by
  sv_k hp ck_171_172

theorem step_174 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 174) :
    Inv (step prog s k v) := by
  sv_k hp ck_174_175

theorem step_243 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 243) :
    Inv (step prog s k v) := by
  sv_k hp ck_243_244

theorem step_246 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 246) :
    Inv (step prog s k v) := by
  sv_k hp ck_246_247

/-- The ticket a CPU has read as served is the chain's owner word. -/
theorem served (h : Inv s) (k : Fin n) (hw : waitP (s.cpu k).pc) (hf : freshP (s.cpu k).pc)
    (hsv : (s.cpu k).l "sv" = (s.cpu k).l "tk") :
    (s.cpu k).l "tk" = s.g "lk_owner" (wch (s.cpu k)) := by
  have a := h.chains.sv k hf
  have b := (h.chains.tk k hw).1
  omega

theorem step_26 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 26) :
    Inv (step prog s k v) := by
  kf hp
  step_simp hp prog_eq
  split <;> rename_i hc
  · loc_k hp ck_26_27 rk_26_27
  · have hsv : (s.cpu k).l "sv" = (s.cpu k).l "tk" := by simpa using hc
    refine h.mk' k _ _ rfl
      (CpuOK.carry ck_26_30 (h.cpu k) hp rfl (fun _ _ => rfl) (by frame_l) rfl trivial)
      (fun c _ => h.cpu c)
      (h.chains.enter k _ (by rp hp) (by rp hp) hsv (by rp0) (by rp0)
        (fun x hx => Or.inr ?_))
    simp [Holds, outerP, relP, hopNewP, hopOldP] at hx
    simp [wch, hopP, waitP, freshP, hp, hx, f_chB]

theorem step_244 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 244) :
    Inv (step prog s k v) := by
  kf hp
  step_simp hp prog_eq
  split <;> rename_i hc
  · loc_k hp ck_244_245 rk_244_245
  · have hsv : (s.cpu k).l "sv" = (s.cpu k).l "tk" := by simpa using hc
    refine h.mk' k _ _ rfl
      (CpuOK.carry ck_244_248 (h.cpu k) hp rfl (fun _ _ => rfl) (by frame_l) rfl trivial)
      (fun c _ => h.cpu c)
      (h.chains.enter k _ (by rp hp) (by rp hp) hsv (by rp0) (by rp0)
        (fun x hx => Or.inr ?_))
    simp [Holds, outerP, relP, hopNewP, hopOldP] at hx
    simp [wch, hopP, waitP, freshP, hp, hx, f_chB]

/-- The hop's serve. The walker holds its own lock's chain and now
the hop's; that the two differ is the tickets': had it waited for
the chain it holds, its ticket would not have come up. -/
theorem step_172 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 172) :
    Inv (step prog s k v) := by
  kf hp
  have hwc : wch (s.cpu k) = (s.cpu k).l "l2" := by
    simp [wch, hopP, waitP, freshP, hp, f_chHop]
  have hout : Holds (s.cpu k) ((s.cpu k).l "l") := Or.inl ⟨Or.inl (by rw [hp]; decide), rfl⟩
  step_simp hp prog_eq
  split <;> rename_i hc
  · loc_k hp ck_172_173 rk_172_173
  · have hsv : (s.cpu k).l "sv" = (s.cpu k).l "tk" := by simpa using hc
    have hne : (s.cpu k).l "l2" ≠ (s.cpu k).l "l" := fun e =>
      h.chains.tkNot k k _ hout (by rp hp) (hwc.trans e)
        (by rw [← e, ← hwc]; exact served h k (by rp hp) (by rp hp) hsv)
    refine h.mk' k _ _ rfl
      (CpuOK.carry ck_172_176 (h.cpu k) hp rfl (fun _ _ => rfl) (by frame_l) rfl ?_)
      (fun c _ => h.cpu c)
      (h.chains.enter k _ (by rp hp) (by rp hp) hsv (by rp0) (by rp0)
        (fun x hx => ?_))
    · obs; exact ⟨fun _ => hne, trivial⟩
    · simp [Holds, outerP, relP, hopNewP, hopOldP] at hx
      rcases hx with hx | hx
      · exact Or.inl (hx ▸ hout)
      · exact Or.inr (hx.trans hwc.symm)

set_option hygiene false in
/-- A chain served: the fetch-add of the owner word of the chain
named by local `nm`. The two goals left: the CPU holds that chain,
and what it holds after it held before and is another chain. -/
macro "serve_k " hp:ident ck:ident nm:str : tactic => `(tactic| (
  step_simp $hp prog_eq
  refine h.mk' k _ _ rfl
    (CpuOK.carry $ck (h.cpu k) $hp rfl (by frame_g) (by frame_l) rfl trivial)
    (fun c _ => (h.cpu c).frame (fun y => by simp [Store.set_def])
      (fun y _ => by simp [Store.set_def]) (by simp [Store.set_def])
      (fun _ => by simp [Store.set_def]))
    (h.chains.serve k _ _ ((s.cpu k).l $nm)
      (fun x => by by_cases e : x = (s.cpu k).l $nm <;> simp [Store.set_def, e])
      (fun x => by simp [Store.set_def]) ?_ (by rp0) (by rp0) ?_)))

theorem step_33 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 33) :
    Inv (step prog s k v) := by
  kf hp
  serve_k hp ck_33_34 "b"
  · exact Or.inl ⟨Or.inl (by rw [hp]; decide), f_chB⟩
  · simp [Holds, outerP, relP, hopNewP, hopOldP]

theorem step_343 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 343) :
    Inv (step prog s k v) := by
  kf hp
  serve_k hp ck_343_344 "b"
  · exact Or.inl ⟨Or.inr (by rw [hp]; decide), f_chB⟩
  · simp [Holds, outerP, relP, hopNewP, hopOldP]

theorem step_218 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 218) :
    Inv (step prog s k v) := by
  kf hp
  serve_k hp ck_218_219 "ch"
  · exact Or.inl ⟨Or.inl (by rw [hp]; decide), f_chOwn⟩
  · simp [Holds, outerP, relP, hopNewP, hopOldP]

theorem step_90 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 90) :
    Inv (step prog s k v) := by
  kf hp
  serve_k hp ck_90_91 "ch"
  · exact Or.inr (Or.inr ⟨by rw [hp]; decide, f_xNe, f_chDrop⟩)
  · intro x hx
    simp [Holds, outerP, relP, hopNewP, hopOldP, upd_apply] at hx
    exact ⟨Or.inl ⟨Or.inl (by rw [hp]; decide), hx⟩,
      by rw [hx, f_chDrop]; exact Ne.symm f_xNe⟩

theorem step_162 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 162) :
    Inv (step prog s k v) := by
  kf hp
  serve_k hp ck_162_163 "ch"
  · exact Or.inr (Or.inr ⟨by rw [hp]; decide, f_xNe, f_chDrop⟩)
  · intro x hx
    simp [Holds, outerP, relP, hopNewP, hopOldP, upd_apply] at hx
    exact ⟨Or.inl ⟨Or.inl (by rw [hp]; decide), hx⟩,
      by rw [hx, f_chDrop]; exact Ne.symm f_xNe⟩

theorem step_179 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 179) :
    Inv (step prog s k v) := by
  kf hp
  serve_k hp ck_179_180 "ch"
  · exact Or.inr (Or.inl ⟨by rw [hp]; decide, f_chHop⟩)
  · intro x hx
    simp [Holds, outerP, relP, hopNewP, hopOldP, upd_apply] at hx
    exact ⟨Or.inl ⟨Or.inl (by rw [hp]; decide), hx⟩,
      by rw [hx, f_chHop]; exact Ne.symm f_hopNe⟩

theorem step_186 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 186) :
    Inv (step prog s k v) := by
  kf hp
  serve_k hp ck_186_187 "ch"
  · exact Or.inr (Or.inl ⟨by rw [hp]; decide, f_chHop⟩)
  · intro x hx
    simp [Holds, outerP, relP, hopNewP, hopOldP, upd_apply] at hx
    exact ⟨Or.inl ⟨Or.inl (by rw [hp]; decide), hx⟩,
      by rw [hx, f_chHop]; exact Ne.symm f_hopNe⟩

/-! ### The walk's two assignments of `x` -/

theorem step_81 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 81) :
    Inv (step prog s k v) := by
  kf hp
  step_simp hp prog_eq
  refine h.mk' k _ _ rfl
    (CpuOK.carry ck_81_82 (h.cpu k) hp rfl (fun _ _ => rfl) (by frame_l) rfl
      (by obs; exact ⟨fun _ => by simpa [upd_apply] using f_lRange, trivial⟩))
    (fun c _ => h.cpu c)
    (h.chains.keep k _ _ (fun b => ⟨rfl, rfl⟩) (fun b hb => ?_) (by rp0) (by rp0))
  simp [Holds, outerP, relP, hopNewP, hopOldP, upd_apply] at hb
  exact Or.inl ⟨Or.inl (by rw [hp]; decide), hb⟩

theorem step_213 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 213) :
    Inv (step prog s k v) := by
  kf hp
  step_simp hp prog_eq
  refine h.mk' k _ _ rfl
    (CpuOK.carry ck_213_214 (h.cpu k) hp rfl (fun _ _ => rfl) (by frame_l) rfl
      (by obs; exact ⟨fun _ => by simp only [upd_same]; omega, trivial⟩))
    (fun c _ => h.cpu c)
    (h.chains.keep k _ _ (fun b => ⟨rfl, rfl⟩) (fun b hb => ?_) (by rp0) (by rp0))
  simp [Holds, outerP, relP, hopNewP, hopOldP, upd_apply] at hb
  rcases hb with hb | hb
  · exact Or.inl ⟨Or.inl (by rw [hp]; decide), hb⟩
  · exact Or.inr (Or.inl ⟨by rw [hp]; decide, hb.2⟩)

/-! ## Every step, every reachable state -/

theorem inv_init : Inv (init n) where
  ids := fun _ => rfl
  cpu := fun c => by
    constructor <;> simp [init]
  chains := {
    le := fun _ => Nat.le_refl _
    one := fun c _ b h => absurd h (by simp [Holds, outerP, relP, hopNewP, hopOldP, init])
    held := fun c b h => absurd h (by simp [Holds, outerP, relP, hopNewP, hopOldP, init])
    tk := fun c h => by simp [waitP, init] at h
    tkU := fun c _ _ h => by simp [waitP, init] at h
    tkNot := fun c _ b h => absurd h (by simp [Holds, outerP, relP, hopNewP, hopOldP, init])
    sv := fun c h => by simp [freshP, init] at h }

theorem named_step (h : Inv s) (k : Fin n) (v : Nat)
    (hx : namedPcs.contains (s.cpu k).pc = true) : Inv (step prog s k v) := by
  simp only [namedPcs, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
    beq_iff_eq] at hx
  rcases hx with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
    hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
    hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
    hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
    hp | hp
  · exact step_0 h k v hp
  · exact step_3 h k v hp
  · exact step_4 h k v hp
  · exact step_8 h k v hp
  · exact step_9 h k v hp
  · exact step_10 h k v hp
  · exact step_11 h k v hp
  · exact step_12 h k v hp
  · exact step_13 h k v hp
  · exact step_14 h k v hp
  · exact step_15 h k v hp
  · exact step_22 h k v hp
  · exact step_24 h k v hp
  · exact step_25 h k v hp
  · exact step_26 h k v hp
  · exact step_28 h k v hp
  · exact step_30 h k v hp
  · exact step_31 h k v hp
  · exact step_32 h k v hp
  · exact step_33 h k v hp
  · exact step_37 h k v hp
  · exact step_38 h k v hp
  · exact step_50 h k v hp
  · exact step_52 h k v hp
  · exact step_56 h k v hp
  · exact step_61 h k v hp
  · exact step_62 h k v hp
  · exact step_81 h k v hp
  · exact step_88 h k v hp
  · exact step_89 h k v hp
  · exact step_90 h k v hp
  · exact step_94 h k v hp
  · exact step_100 h k v hp
  · exact step_103 h k v hp
  · exact step_159 h k v hp
  · exact step_160 h k v hp
  · exact step_161 h k v hp
  · exact step_162 h k v hp
  · exact step_165 h k v hp
  · exact step_168 h k v hp
  · exact step_170 h k v hp
  · exact step_171 h k v hp
  · exact step_172 h k v hp
  · exact step_174 h k v hp
  · exact step_179 h k v hp
  · exact step_182 h k v hp
  · exact step_186 h k v hp
  · exact step_213 h k v hp
  · exact step_215 h k v hp
  · exact step_218 h k v hp
  · exact step_226 h k v hp
  · exact step_227 h k v hp
  · exact step_231 h k v hp
  · exact step_233 h k v hp
  · exact step_234 h k v hp
  · exact step_235 h k v hp
  · exact step_240 h k v hp
  · exact step_242 h k v hp
  · exact step_243 h k v hp
  · exact step_244 h k v hp
  · exact step_246 h k v hp
  · exact step_279 h k v hp
  · exact step_341 h k v hp
  · exact step_343 h k v hp
  · exact step_345 h k v hp
  · exact step_347 h k v hp

/-- **The invariant across a step.** -/
theorem inv_step (h : Inv s) (k : Fin n) (v : Nat) : Inv (step prog s k v) := by
  by_cases hN : (s.cpu k).pc < 351
  · cases hx : namedPcs.contains (s.cpu k).pc with
    | true => exact named_step h k v hx
    | false => exact table_step h hN hx
  · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]
    exact h

/-- **The invariant of every reachable state.** -/
theorem inv_reach (h : Reach prog (init n) s) : Inv s :=
  Reach.inv inv_init (fun _ i v hs => inv_step hs i v) h

/-! ## The theorems -/

/-- A lock in hand names its thread in its owner word. -/
theorem HasLock.owner (h : Inv s) {c : Fin n} {y : Nat} (hc : HasLock (s.cpu c) y) :
    s.g "owner" y = c.val + 1 := by
  rw [← h.ids c]
  rcases hc with ⟨e, hy, hp⟩ | ⟨hpu, e⟩
  · rw [e]; exact (h.cpu c).topOwned hp (e ▸ hy)
  · rw [e]
    rcases hpu with ⟨hp, h0⟩ | hp
    · exact (h.cpu c).wonB hp h0
    · exact (h.cpu c).wonA hp

/-- **Mutual exclusion**, of the emitted lock: no two threads have
one lock in hand. -/
theorem mutual_exclusion (h : Reach prog (init n) s) : MutualExclusion s := by
  intro c c' y hc hc'
  have a := hc.owner (inv_reach h)
  have b := hc'.owner (inv_reach h)
  exact Fin.ext (by omega)

/-- **A release is the owner's.** -/
theorem release_by_owner (h : Reach prog (init n) s) : ReleaseByOwner s := by
  intro c hp
  have hc := (inv_reach h).cpu c
  have hr := hc.relL (by omega)
  rw [← (inv_reach h).ids c, hr.1]
  exact hc.topOwned (Or.inl (by omega)) (hr.1 ▸ hr.2)

/-- **The owner word and the stack.** -/
theorem owner_on_stack (h : Reach prog (init n) s) : OwnerOnStack s := by
  intro c y hy
  have hc := (inv_reach h).cpu c
  rw [← (inv_reach h).ids c] at hy ⊢
  refine ⟨?_, fun hyt => ?_⟩
  · by_cases hpu : pushP (s.cpu c).pc
    · rcases hc.ownsB hpu y hy with a | a
      · exact Or.inl a
      · by_cases h15 : (s.cpu c).pc = 15 ∨ (s.cpu c).pc = 32
        · by_cases h0 : (s.cpu c).l "old" = 0
          · exact Or.inr ⟨Or.inl ⟨h15, h0⟩, a⟩
          · exact Or.inl (hc.ownsC h15 h0 y hy)
        · exact Or.inr ⟨Or.inr (by unfold pushP at hpu; omega), a⟩
    · exact Or.inl (hc.ownsA (by unfold pushP at hpu; omega) y hy)
  · obtain ⟨a, b, _⟩ := hc.stackOK y hy hyt
    exact ⟨a, b⟩

/-- **One holder to a chain.** -/
theorem chain_exclusive (h : Reach prog (init n) s) : ChainExclusive s :=
  (inv_reach h).chains.one

/-- **Two chains at most**, one of them the CPU's own lock's. -/
theorem two_chains (_h : Reach prog (init n) s) : TwoChains s := by
  intro c b b' hb hb' hne
  have key : ∀ {x y : Nat}, Holds (s.cpu c) x → Holds (s.cpu c) y → x ≠ y →
      outerP (s.cpu c).pc ∧ (x = (s.cpu c).l "l" ∨ y = (s.cpu c).l "l") ∧
      ((hopNewP (s.cpu c).pc ∧ (x = (s.cpu c).l "l2" ∨ y = (s.cpu c).l "l2")) ∨
       (hopOldP (s.cpu c).pc ∧ (x = (s.cpu c).l "x" ∨ y = (s.cpu c).l "x"))) := by
    intro x y hx hy hxy
    rcases hx with ⟨hp1, e1⟩ | ⟨hp1, e1⟩ | ⟨hp1, _, e1⟩ <;>
      rcases hy with ⟨hp2, e2⟩ | ⟨hp2, e2⟩ | ⟨hp2, _, e2⟩
    · exact absurd (e1.trans e2.symm) hxy
    · exact ⟨by unfold hopNewP at hp2; unfold outerP; omega, Or.inl e1, Or.inl ⟨hp2, Or.inr e2⟩⟩
    · exact ⟨by unfold hopOldP at hp2; unfold outerP; omega, Or.inl e1, Or.inr ⟨hp2, Or.inr e2⟩⟩
    · exact ⟨by unfold hopNewP at hp1; unfold outerP; omega, Or.inr e2, Or.inl ⟨hp1, Or.inl e1⟩⟩
    · exact absurd (e1.trans e2.symm) hxy
    · exact absurd hp1 (by unfold hopOldP at hp2; unfold hopNewP; omega)
    · exact ⟨by unfold hopOldP at hp1; unfold outerP; omega, Or.inr e2, Or.inr ⟨hp1, Or.inl e1⟩⟩
    · exact absurd hp2 (by unfold hopOldP at hp1; unfold hopNewP; omega)
    · exact absurd (e1.trans e2.symm) hxy
  obtain ⟨ho, hl, hrest⟩ := key hb hb' hne
  refine ⟨ho, hl, fun b'' hb'' => ?_⟩
  rcases hb'' with ⟨_, e⟩ | ⟨hp, e⟩ | ⟨hp, _, e⟩
  · rcases hl with a | a
    · exact Or.inl (e.trans a.symm)
    · exact Or.inr (e.trans a.symm)
  · rcases hrest with ⟨_, a | a⟩ | ⟨hq, _⟩
    · exact Or.inl (e.trans a.symm)
    · exact Or.inr (e.trans a.symm)
    · exact absurd hp (by unfold hopOldP at hq; unfold hopNewP; omega)
  · rcases hrest with ⟨hq, _⟩ | ⟨_, a | a⟩
    · exact absurd hq (by unfold hopOldP at hp; unfold hopNewP; omega)
    · exact Or.inl (e.trans a.symm)
    · exact Or.inr (e.trans a.symm)

/-- **The flag under the chain.** -/
theorem flag_under_chain (h : Reach prog (init n) s) : FlagUnderChain s :=
  fun c hp => ((inv_reach h).cpu c).flagOuter hp

/-- **No CPU is served a chain it holds.** -/
theorem no_self_wait (h : Reach prog (init n) s) : NoSelfWait s :=
  fun c hw hh => (inv_reach h).chains.tkNot c c _ hh hw rfl

/-! The words the invariant reads are written by read-modify-writes
alone but for none: `owner`, `below`, `current`, `lk_owner` and
`lk_next` are not among lendlock.lean's `plainWords`. The theorems
are of the SC semantics; x86-TSO for this program is owed with the
queue's (PLAN.md, "G8", (e)). -/

/-- info: 'Concurrency.LendLock.mutual_exclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mutual_exclusion

/-- info: 'Concurrency.LendLock.chain_exclusive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms chain_exclusive

/-- info: 'Concurrency.LendLock.two_chains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms two_chains

/-- info: 'Concurrency.LendLock.owner_on_stack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms owner_on_stack

/-- info: 'Concurrency.LendLock.flag_under_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms flag_under_chain

end Concurrency.LendLock
