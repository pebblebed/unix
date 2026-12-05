-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.gatelock2_data
import model.Tactics
import model.Cut

/-!
# concurrency/gatelock2_step.lean

The first invariant of concurrency/gatelock2.lean's listing
(concurrency/gatelock2_inv.lean) across a step, of every reachable
state, and what it gives of the listing (Linear PEB-1144). This is
concurrency/gatelock_step.lean at this listing's pcs, ported by
concurrency/gatelock2_renum.py and then by hand where the listing
differs: the walk stands a second time, in a release that lost its
retake of the gate (318 to 459), and each of the walk's 26 cases
has its twin there, the walker holding its lock's chain as a
release does. Its theorems are lendlock2_step.lean's, of this
listing; `two_chains` alone is changed, to admit that walker:

* `mutual_exclusion`, `release_by_owner`, `owner_on_stack`: the
  lock's owner word. No two threads have one lock in hand; a
  release clears the word of a lock its thread owns; a word names a
  thread only while the lock is on that thread's stack, which
  descends in class, or just won.
* `chain_exclusive`, `two_chains`, `no_self_wait`, `lock_order`,
  `chain_asked`: the chain locks, and the order they are taken in.
* `flag_under_chain`: the lock's flag is set from the gate's second
  compare-and-swap, under the lock's chain, to the end of
  turnstile_block's chain section, the store of `lost` included.
* `used_alive`, `release_reads_alive`, `retired_unused`,
  `class_read_alive`: a lock a CPU holds a reference on, or that
  has an owner, is alive; a retirer's lock has no owner and no
  reference out; the class word is read only of a live lock where
  it is read by the lock's own name.
* `count_kept`, `count_not_back`, `own_chain_named`: the parts of
  the joining line that read no queue.

What is NOT here. This layer reads no gate word: that the owner
word's compare-and-swap never loses, and that the owner word is the
gate's shadow, is concurrency/gatelock2_gate.lean's. The joining
line but for the three parts above, the queue's lists, and every
statement that stands on them are not proved of this listing yet
and are only checked on executions (concurrency/gatelock2_sim.py).

The method is HACKING.md's "Slow step theorems". The clauses are
data (concurrency/gatelock2_data.lean, written by
concurrency/gatelock2_regen.py). An instruction that writes none of
the thirteen words the invariant reads, and whose step carries
every clause, gains its CPU no role and leaves it the reference it
held, keeps the invariant for that reason alone: `okN`, a Bool of
the instruction and its pc, `neutral_step`, and `tbl`, the kernel's
run of the check over the listing. All but the pcs of `namedPcs`
pass (463 of 598; 135 by name); each of those has a case: the
kernel's check of the clauses the step carries (`ck_p_q`) and the
excepted clauses by hand. The gate's own instructions, the retake
among them, are all of the table: they write a word this invariant
does not read.

The chain locks' clauses cross four kinds of step (`Chains.keep`,
`.draw`, `.enter`, `.serve`). The references cross six (`Life.keep`,
`.get`, `.owner`, `.put`, `.retire`, `.publish`).

No sorry, no axiom beyond the three standard ones.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Concurrency.GateLock2
open Model
open Concurrency.LendLock2 (NLOCKS NPRIO NCLASS)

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


/-! ## The references across a step -/

/-- The sum of what the CPUs hold moves by what the stepping CPU
held and holds. -/
theorem refs_upd (k : Fin n) (c' : Cpu) (y : Nat) :
    cpuSum (upd s.cpu k c') (fun c => (useL c).count y) + (useL (s.cpu k)).count y =
    cpuSum s.cpu (fun c => (useL c).count y) + (useL c').count y :=
  cpuSum_upd s.cpu k c' _

/-- A CPU that holds a reference on a lock: the lock is alive. -/
theorem Life.useAlive (h : Life s) (c : Fin n) (hu : inUse (s.cpu c)) :
    s.g "gets" ((s.cpu c).l "l") % 2 = 0 := by
  rcases Nat.mod_two_eq_zero_or_one (s.g "gets" ((s.cpu c).l "l")) with e | e
  · exact e
  · have := cpuSum_zero (h.dead _ e).1 c
    simp [useL, hu] at this

/-- A lock with an owner is alive. -/
theorem Life.ownAlive (h : Life s) {y : Nat} (ho : s.g "owner" y ≠ 0) :
    s.g "gets" y % 2 = 0 := by
  rcases Nat.mod_two_eq_zero_or_one (s.g "gets" y) with e | e
  · exact e
  · exact absurd (h.dead _ e).2.1 ho

/-- A step that takes and gives back no reference, clears and sets
no owner word, and writes the class of no live lock. -/
theorem Life.keep (h : Life s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hgets : g' "gets" = s.g "gets") (hputs : g' "puts" = s.g "puts")
    (how : ∀ y, g' "owner" y = 0 ↔ s.g "owner" y = 0)
    (hcls : ∀ y, s.g "gets" y % 2 = 0 → g' "cls" y = s.g "cls" y)
    (hu : useL c' = useL (s.cpu k))
    (hr : retP c' → retP (s.cpu k) ∧ c'.l "rl" = (s.cpu k).l "rl") :
    Life { g := g', cpu := upd s.cpu k c', ctx := s.ctx } := by
  have hs : ∀ y, cpuSum (upd s.cpu k c') (fun c => (useL c).count y) =
      cpuSum s.cpu (fun c => (useL c).count y) := by
    intro y; have := refs_upd (s := s) k c' y; rw [hu] at this; omega
  have RR : ∀ c, retP (upd s.cpu k c' c) → retP (s.cpu c) ∧
      (upd s.cpu k c' c).l "rl" = (s.cpu c).l "rl" := fun c hc => by
    by_cases e : c = k
    · subst e; rw [upd_same] at hc ⊢; exact hr hc
    · rw [upd_ne _ _ _ _ e] at hc ⊢; exact ⟨hc, rfl⟩
  refine { putsE := ?_, cnt := ?_, dead := ?_, one := ?_, clsB := ?_ }
  · intro y; show g' "puts" y % 2 = 0; rw [hputs]; exact h.putsE y
  · intro y hy
    replace hy : g' "gets" y % 2 = 0 := hy
    show g' "gets" y = g' "puts" y + 2 * (cpuSum (upd s.cpu k c') (fun c => (useL c).count y) +
      (if g' "owner" y = 0 then 0 else 1))
    rw [hgets] at hy ⊢; rw [hputs, hs]
    have := h.cnt y hy
    by_cases e : s.g "owner" y = 0
    · simp only [(how y).2 e, e, ite_true] at this ⊢; exact this
    · have e' : g' "owner" y ≠ 0 := fun a => e ((how y).1 a)
      simp only [e, e', ite_false] at this ⊢; exact this
  · intro y hy
    replace hy : g' "gets" y % 2 = 1 := hy
    show cpuSum (upd s.cpu k c') (fun c => (useL c).count y) = 0 ∧ g' "owner" y = 0 ∧
      g' "puts" y < g' "gets" y
    rw [hgets] at hy ⊢; rw [hputs, hs]
    obtain ⟨a, b, c⟩ := h.dead y hy
    exact ⟨a, (how y).2 b, c⟩
  · intro c c2 hne h1 h2
    obtain ⟨a1, a2⟩ := RR c h1
    obtain ⟨b1, b2⟩ := RR c2 h2
    show (upd s.cpu k c' c).l "rl" ≠ (upd s.cpu k c' c2).l "rl"
    rw [a2, b2]; exact h.one c c2 hne a1 b1
  · intro y hy
    replace hy : g' "gets" y % 2 = 0 := hy
    show g' "cls" y < NCLASS
    rw [hgets] at hy; rw [hcls y hy]; exact h.clsB y hy

/-- A reference taken: `gets` of `l` two more, and the CPU holds it
if the lock was alive. -/
theorem Life.get (h : Life s) (k : Fin n) (c' : Cpu) (l : Nat)
    (hu0 : useL (s.cpu k) = [])
    (hu1 : useL c' = if s.g "gets" l % 2 = 0 then [l] else [])
    (hr : retP c' → retP (s.cpu k) ∧ c'.l "rl" = (s.cpu k).l "rl") :
    Life { g := s.g.set "gets" l (s.g "gets" l + 2), cpu := upd s.cpu k c', ctx := s.ctx } := by
  have hs := fun y => refs_upd (s := s) k c' y
  have RR : ∀ c, retP (upd s.cpu k c' c) → retP (s.cpu c) ∧
      (upd s.cpu k c' c).l "rl" = (s.cpu c).l "rl" := fun c hc => by
    by_cases e : c = k
    · subst e; rw [upd_same] at hc ⊢; exact hr hc
    · rw [upd_ne _ _ _ _ e] at hc ⊢; exact ⟨hc, rfl⟩
  refine { putsE := ?_, cnt := ?_, dead := ?_, one := ?_, clsB := ?_ }
  · intro y; simpa [Store.set_def] using h.putsE y
  · intro y hy
    have hsy := hs y
    rw [hu0, hu1] at hsy
    by_cases e : y = l
    · subst e
      have hy' : s.g "gets" y % 2 = 0 := by
        simp only [Store.set_def, and_self, ite_true] at hy; omega
      have := h.cnt y hy'
      simp only [hy', ite_true, List.count_nil, List.count_cons_self, Nat.add_zero] at hsy
      simp only [Store.set_def, and_self, ite_true, String.reduceEq, false_and, ite_false]
      omega
    · have hy' : s.g "gets" y % 2 = 0 := by simpa [Store.set_def, e] using hy
      have := h.cnt y hy'
      have hc0 : (if s.g "gets" l % 2 = 0 then [l] else []).count y = 0 := by
        split <;> simp [Ne.symm e]
      rw [hc0] at hsy
      simp only [List.count_nil, Nat.add_zero] at hsy
      simp only [Store.set_def, e, and_false, false_and, ite_false, String.reduceEq]
      omega
  · intro y hy
    have hsy := hs y
    rw [hu0, hu1] at hsy
    by_cases e : y = l
    · subst e
      have hy' : s.g "gets" y % 2 = 1 := by
        simp only [Store.set_def, and_self, ite_true] at hy; omega
      obtain ⟨a, b, c⟩ := h.dead y hy'
      have hn : ¬ s.g "gets" y % 2 = 0 := by omega
      simp only [hn, ite_false, List.count_nil, Nat.add_zero] at hsy
      simp only [Store.set_def, and_self, ite_true, String.reduceEq, false_and, ite_false]
      exact ⟨by omega, b, by omega⟩
    · have hy' : s.g "gets" y % 2 = 1 := by simpa [Store.set_def, e] using hy
      obtain ⟨a, b, c⟩ := h.dead y hy'
      have hc0 : (if s.g "gets" l % 2 = 0 then [l] else []).count y = 0 := by
        split <;> simp [Ne.symm e]
      rw [hc0] at hsy
      simp only [List.count_nil, Nat.add_zero] at hsy
      simp only [Store.set_def, e, and_false, false_and, ite_false, String.reduceEq]
      exact ⟨by omega, b, c⟩
  · intro c c2 hne h1 h2
    obtain ⟨a1, a2⟩ := RR c h1
    obtain ⟨b1, b2⟩ := RR c2 h2
    show (upd s.cpu k c' c).l "rl" ≠ (upd s.cpu k c' c2).l "rl"
    rw [a2, b2]; exact h.one c c2 hne a1 b1
  · intro y hy
    have hy' : s.g "gets" y % 2 = 0 := by
      by_cases e : y = l
      · subst e; simp only [Store.set_def, and_self, ite_true] at hy; omega
      · simpa [Store.set_def, e] using hy
    simpa [Store.set_def] using h.clsB y hy'

/-- The retirers after a step that makes its CPU none. -/
theorem retP_keep (k : Fin n) (c' : Cpu)
    (hr : retP c' → retP (s.cpu k) ∧ c'.l "rl" = (s.cpu k).l "rl") :
    ∀ c, retP (upd s.cpu k c' c) → retP (s.cpu c) ∧
      (upd s.cpu k c' c).l "rl" = (s.cpu c).l "rl" := fun c hc => by
  by_cases e : c = k
  · subst e; rw [upd_same] at hc ⊢; exact hr hc
  · rw [upd_ne _ _ _ _ e] at hc ⊢; exact ⟨hc, rfl⟩

/-- An owner word set or cleared with the reference changing hands:
the lock won (the CPU's reference becomes the owner word's) or
given up (the owner word's becomes the CPU's). `d` is 1 after a win. -/
theorem Life.owner (h : Life s) (k : Fin n) (c' : Cpu) (l t : Nat)
    (hsw : (s.g "owner" l = 0 ∧ t ≠ 0 ∧ useL (s.cpu k) = [l] ∧ useL c' = []) ∨
           (s.g "owner" l ≠ 0 ∧ t = 0 ∧ useL (s.cpu k) = [] ∧ useL c' = [l]))
    (hr : retP c' → retP (s.cpu k) ∧ c'.l "rl" = (s.cpu k).l "rl") :
    Life { g := s.g.set "owner" l t, cpu := upd s.cpu k c', ctx := s.ctx } := by
  have hs := fun y => refs_upd (s := s) k c' y
  have RR := retP_keep (s := s) k c' hr
  have hal : s.g "gets" l % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one (s.g "gets" l) with e | e
    · exact e
    · obtain ⟨a, b, _⟩ := h.dead l e
      rcases hsw with ⟨_, _, u, _⟩ | ⟨o, _, _, _⟩
      · have := cpuSum_zero a k; simp [u] at this
      · exact absurd b o
  refine { putsE := ?_, cnt := ?_, dead := ?_, one := ?_, clsB := ?_ }
  · intro y; simpa [Store.set_def] using h.putsE y
  · intro y hy
    have hy' : s.g "gets" y % 2 = 0 := by simpa [Store.set_def] using hy
    have hc := h.cnt y hy'
    have hsy := hs y
    by_cases e : y = l
    · subst e
      rcases hsw with ⟨o, t0, u0, u1⟩ | ⟨o, t0, u0, u1⟩
      · rw [u0, u1] at hsy
        simp only [List.count_nil, List.count_cons_self, Nat.add_zero] at hsy
        simp only [o, ite_true] at hc
        simp only [Store.set_def, and_self, ite_true, String.reduceEq, false_and, ite_false, t0]
        omega
      · rw [u0, u1] at hsy
        simp only [List.count_nil, List.count_cons_self, Nat.add_zero] at hsy
        simp only [o, ite_false] at hc
        simp only [Store.set_def, and_self, ite_true, String.reduceEq, false_and, ite_false, t0]
        omega
    · have hc0 : (useL (s.cpu k)).count y = 0 ∧ (useL c').count y = 0 := by
        rcases hsw with ⟨_, _, u0, u1⟩ | ⟨_, _, u0, u1⟩ <;> simp [u0, u1, Ne.symm e]
      rw [hc0.1, hc0.2] at hsy
      simp only [Store.set_def, e, and_false, false_and, ite_false, String.reduceEq]
      omega
  · intro y hy
    have hy' : s.g "gets" y % 2 = 1 := by simpa [Store.set_def] using hy
    obtain ⟨a, b, c⟩ := h.dead y hy'
    have e : y ≠ l := fun e => by subst e; omega
    have hsy := hs y
    have hc0 : (useL (s.cpu k)).count y = 0 ∧ (useL c').count y = 0 := by
      rcases hsw with ⟨_, _, u0, u1⟩ | ⟨_, _, u0, u1⟩ <;> simp [u0, u1, Ne.symm e]
    rw [hc0.1, hc0.2] at hsy
    simp only [Store.set_def, e, and_false, false_and, ite_false, String.reduceEq]
    exact ⟨by omega, b, c⟩
  · intro c c2 hne h1 h2
    obtain ⟨a1, a2⟩ := RR c h1
    obtain ⟨b1, b2⟩ := RR c2 h2
    show (upd s.cpu k c' c).l "rl" ≠ (upd s.cpu k c' c2).l "rl"
    rw [a2, b2]; exact h.one c c2 hne a1 b1
  · intro y hy
    have hy' : s.g "gets" y % 2 = 0 := by simpa [Store.set_def] using hy
    simpa [Store.set_def] using h.clsB y hy'

/-- A reference given back: `puts` of `l` two more, the CPU's
reference gone. -/
theorem Life.put (h : Life s) (k : Fin n) (c' : Cpu) (l : Nat)
    (hu0 : useL (s.cpu k) = [l]) (hu1 : useL c' = [])
    (hr : retP c' → retP (s.cpu k) ∧ c'.l "rl" = (s.cpu k).l "rl") :
    Life { g := s.g.set "puts" l (s.g "puts" l + 2), cpu := upd s.cpu k c', ctx := s.ctx } := by
  have hs := fun y => refs_upd (s := s) k c' y
  have RR := retP_keep (s := s) k c' hr
  have hal : s.g "gets" l % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one (s.g "gets" l) with e | e
    · exact e
    · have := cpuSum_zero (h.dead l e).1 k; simp [hu0] at this
  refine { putsE := ?_, cnt := ?_, dead := ?_, one := ?_, clsB := ?_ }
  · intro y
    have := h.putsE y
    by_cases e : y = l
    · subst e; simp only [Store.set_def, and_self, ite_true]; omega
    · simpa [Store.set_def, e] using this
  · intro y hy
    have hy' : s.g "gets" y % 2 = 0 := by simpa [Store.set_def] using hy
    have hc := h.cnt y hy'
    have hsy := hs y
    rw [hu0, hu1] at hsy
    by_cases e : y = l
    · subst e
      simp only [List.count_nil, List.count_cons_self, Nat.add_zero] at hsy
      simp only [Store.set_def, and_self, ite_true, String.reduceEq, false_and, ite_false]
      omega
    · simp only [List.count_nil, Nat.add_zero, List.count_cons, beq_iff_eq, Ne.symm e,
        ite_false] at hsy
      simp only [Store.set_def, e, and_false, false_and, ite_false, String.reduceEq]
      omega
  · intro y hy
    have hy' : s.g "gets" y % 2 = 1 := by simpa [Store.set_def] using hy
    obtain ⟨a, b, c⟩ := h.dead y hy'
    have e : y ≠ l := fun e => by subst e; omega
    have hsy := hs y
    rw [hu0, hu1] at hsy
    simp only [List.count_nil, Nat.add_zero, List.count_cons, beq_iff_eq, Ne.symm e,
      ite_false] at hsy
    simp only [Store.set_def, e, and_false, false_and, ite_false, String.reduceEq]
    exact ⟨by omega, b, c⟩
  · intro c c2 hne h1 h2
    obtain ⟨a1, a2⟩ := RR c h1
    obtain ⟨b1, b2⟩ := RR c2 h2
    show (upd s.cpu k c' c).l "rl" ≠ (upd s.cpu k c' c2).l "rl"
    rw [a2, b2]; exact h.one c c2 hne a1 b1
  · intro y hy
    have hy' : s.g "gets" y % 2 = 0 := by simpa [Store.set_def] using hy
    simpa [Store.set_def] using h.clsB y hy'

/-- What a retirer's compare-and-swap finds when it wins: the lock
alive with no reference out and no owner, `rp` its `puts` word. -/
theorem Life.last (h : Life s) {rl rp : Nat} (hle : rp ≤ s.g "puts" rl)
    (he : s.g "gets" rl = rp) :
    s.g "gets" rl % 2 = 0 ∧ rp = s.g "puts" rl ∧
    cpuSum s.cpu (fun c => (useL c).count rl) = 0 ∧ s.g "owner" rl = 0 := by
  rcases Nat.mod_two_eq_zero_or_one (s.g "gets" rl) with e | e
  · have hc := h.cnt rl e
    by_cases o : s.g "owner" rl = 0
    · simp only [o, ite_true] at hc; exact ⟨e, by omega, by omega, o⟩
    · simp only [o, ite_false] at hc; omega
  · have := (h.dead rl e).2.2; omega

/-- The retirer's compare-and-swap, won: the lock is dead. -/
theorem Life.retire (h : Life s) (k : Fin n) (c' : Cpu) (rl rp : Nat)
    (hle : rp ≤ s.g "puts" rl) (he : s.g "gets" rl = rp)
    (hu : useL c' = useL (s.cpu k)) (hrl : c'.l "rl" = rl)
    (hodd : ∀ c, c ≠ k → retP (s.cpu c) → s.g "gets" ((s.cpu c).l "rl") % 2 = 1) :
    Life { g := s.g.set "gets" rl (rp + 1), cpu := upd s.cpu k c', ctx := s.ctx } := by
  obtain ⟨l1, l2, l3, l4⟩ := h.last hle he
  have hs : ∀ y, cpuSum (upd s.cpu k c') (fun c => (useL c).count y) =
      cpuSum s.cpu (fun c => (useL c).count y) := by
    intro y; have := refs_upd (s := s) k c' y; rw [hu] at this; omega
  have hpe := h.putsE rl
  refine { putsE := ?_, cnt := ?_, dead := ?_, one := ?_, clsB := ?_ }
  · intro y; simpa [Store.set_def] using h.putsE y
  · intro y hy
    have e : y ≠ rl := fun e => by
      subst e; simp only [Store.set_def, and_self, ite_true] at hy; omega
    have hy' : s.g "gets" y % 2 = 0 := by simpa [Store.set_def, e] using hy
    have := h.cnt y hy'
    show (s.g.set "gets" rl (rp + 1)) "gets" y = (s.g.set "gets" rl (rp + 1)) "puts" y +
      2 * (cpuSum (upd s.cpu k c') (fun c => (useL c).count y) +
        (if (s.g.set "gets" rl (rp + 1)) "owner" y = 0 then 0 else 1))
    rw [hs y]
    simpa [Store.set_def, e] using this
  · intro y hy
    show cpuSum (upd s.cpu k c') (fun c => (useL c).count y) = 0 ∧
      (s.g.set "gets" rl (rp + 1)) "owner" y = 0 ∧
      (s.g.set "gets" rl (rp + 1)) "puts" y < (s.g.set "gets" rl (rp + 1)) "gets" y
    rw [hs y]
    by_cases e : y = rl
    · subst e
      simp only [Store.set_def, and_self, ite_true, String.reduceEq, false_and, ite_false]
      exact ⟨l3, l4, by omega⟩
    · have hy' : s.g "gets" y % 2 = 1 := by simpa [Store.set_def, e] using hy
      simpa [Store.set_def, e] using h.dead y hy'
  · intro c c2 hne h1 h2
    replace h1 : retP (upd s.cpu k c' c) := h1
    replace h2 : retP (upd s.cpu k c' c2) := h2
    show (upd s.cpu k c' c).l "rl" ≠ (upd s.cpu k c' c2).l "rl"
    by_cases e1 : c = k
    · subst e1
      have e2 : c2 ≠ c := fun e => hne e.symm
      rw [upd_same, upd_ne _ _ _ _ e2, hrl]
      rw [upd_ne _ _ _ _ e2] at h2
      intro e; have := hodd c2 e2 h2; rw [← e] at this; omega
    · by_cases e2 : c2 = k
      · subst e2
        rw [upd_same, upd_ne _ _ _ _ e1, hrl]
        rw [upd_ne _ _ _ _ e1] at h1
        intro e; have := hodd c e1 h1; rw [e] at this; omega
      · rw [upd_ne _ _ _ _ e1] at h1 ⊢; rw [upd_ne _ _ _ _ e2] at h2 ⊢
        exact h.one c c2 hne h1 h2
  · intro y hy
    have e : y ≠ rl := fun e => by
      subst e; simp only [Store.set_def, and_self, ite_true] at hy; omega
    have hy' : s.g "gets" y % 2 = 0 := by simpa [Store.set_def, e] using hy
    simpa [Store.set_def] using h.clsB y hy'

/-- The retirer's publication: the index is a live lock again, with
no reference out and no owner. -/
theorem Life.publish (h : Life s) (k : Fin n) (c' : Cpu) (rl rp : Nat)
    (hd : s.g "gets" rl % 2 = 1) (hrp : rp = s.g "puts" rl) (hcl : s.g "cls" rl < NCLASS)
    (hu : useL c' = useL (s.cpu k)) (hnr : ¬ retP c') :
    Life { g := s.g.set "gets" rl rp, cpu := upd s.cpu k c', ctx := s.ctx } := by
  obtain ⟨d1, d2, d3⟩ := h.dead rl hd
  have hs : ∀ y, cpuSum (upd s.cpu k c') (fun c => (useL c).count y) =
      cpuSum s.cpu (fun c => (useL c).count y) := by
    intro y; have := refs_upd (s := s) k c' y; rw [hu] at this; omega
  have hpe := h.putsE rl
  refine { putsE := ?_, cnt := ?_, dead := ?_, one := ?_, clsB := ?_ }
  · intro y; simpa [Store.set_def] using h.putsE y
  · intro y hy
    show (s.g.set "gets" rl rp) "gets" y = (s.g.set "gets" rl rp) "puts" y +
      2 * (cpuSum (upd s.cpu k c') (fun c => (useL c).count y) +
        (if (s.g.set "gets" rl rp) "owner" y = 0 then 0 else 1))
    rw [hs y]
    by_cases e : y = rl
    · subst e
      simp only [Store.set_def, and_self, ite_true, String.reduceEq, false_and, ite_false, d1, d2]
      omega
    · have hy' : s.g "gets" y % 2 = 0 := by simpa [Store.set_def, e] using hy
      simpa [Store.set_def, e] using h.cnt y hy'
  · intro y hy
    show cpuSum (upd s.cpu k c') (fun c => (useL c).count y) = 0 ∧
      (s.g.set "gets" rl rp) "owner" y = 0 ∧
      (s.g.set "gets" rl rp) "puts" y < (s.g.set "gets" rl rp) "gets" y
    rw [hs y]
    have e : y ≠ rl := fun e => by
      subst e; simp only [Store.set_def, and_self, ite_true] at hy; omega
    have hy' : s.g "gets" y % 2 = 1 := by simpa [Store.set_def, e] using hy
    simpa [Store.set_def, e] using h.dead y hy'
  · intro c c2 hne h1 h2
    replace h1 : retP (upd s.cpu k c' c) := h1
    replace h2 : retP (upd s.cpu k c' c2) := h2
    show (upd s.cpu k c' c).l "rl" ≠ (upd s.cpu k c' c2).l "rl"
    have n1 : c ≠ k := fun e => by subst e; rw [upd_same] at h1; exact hnr h1
    have n2 : c2 ≠ k := fun e => by subst e; rw [upd_same] at h2; exact hnr h2
    rw [upd_ne _ _ _ _ n1] at h1 ⊢; rw [upd_ne _ _ _ _ n2] at h2 ⊢
    exact h.one c c2 hne h1 h2
  · intro y hy
    by_cases e : y = rl
    · subst e; simpa [Store.set_def] using hcl
    · have hy' : s.g "gets" y % 2 = 0 := by simpa [Store.set_def, e] using hy
      simpa [Store.set_def] using h.clsB y hy'

/-! ## The per-CPU clauses across a write -/

/-- A CPU's clauses across a write that leaves alone the owner words
that name its thread, the `below` words of the locks it owns and its
own `current` word, the flag of its lock while it holds the lock's
chain in the block path, its thread's base level, the class words of
the locks it owns or holds a reference on, and, of a retirer, what
it reads of its dead lock; and leaves every `on` word a lock or
none. -/
theorem CpuOK.frameG {g g' : Store} {c : Cpu} (h : CpuOK g c)
    (ho : ∀ y, g' "owner" y = c.id + 1 ↔ g "owner" y = c.id + 1)
    (hb : ∀ y, g "owner" y = c.id + 1 → g' "below" y = g "below" y)
    (hc : g' "current" c.id = g "current" c.id)
    (hw : ((48 ≤ c.pc ∧ c.pc ≤ 50) ∨ (54 ≤ c.pc ∧ c.pc ≤ 245)) →
      g' "waiters" (c.l "l") = g "waiters" (c.l "l"))
    (hbs : g' "base" (c.id + 1) = g "base" (c.id + 1))
    (hon : ∀ τ, g' "on" τ ≤ NLOCKS)
    (hk : ∀ y, g "owner" y = c.id + 1 → g' "cls" y = g "cls" y)
    (hkl : inUse c → g' "cls" (c.l "l") = g "cls" (c.l "l"))
    (hrp : (c.pc = 587 ∨ c.pc = 588) → g "puts" (c.l "rl") ≤ g' "puts" (c.l "rl"))
    (hra : c.pc = 588 → c.l "rg" = c.l "rp" →
      g' "gets" (c.l "rl") % 2 = g "gets" (c.l "rl") % 2 ∧
      g' "puts" (c.l "rl") = g "puts" (c.l "rl"))
    (hrb : (589 ≤ c.pc ∧ c.pc ≤ 595) →
      g' "gets" (c.l "rl") % 2 = g "gets" (c.l "rl") % 2 ∧
      g' "puts" (c.l "rl") = g "puts" (c.l "rl"))
    (hrc : c.pc = 595 → g' "cls" (c.l "rl") = g "cls" (c.l "rl"))
    (htc : (38 ≤ c.pc ∧ c.pc ≤ 250) → g' "tchain" (c.id + 1) = g "tchain" (c.id + 1))
    (hep : ((177 ≤ c.pc ∧ c.pc ≤ 204) ∨ (396 ≤ c.pc ∧ c.pc ≤ 423)) →
      g "ep" (c.l "o") ≤ g' "ep" (c.l "o")) :
    CpuOK g' c := by
  -- The class of `l` where a clause reads it: a reference, or the
  -- owner word.
  have kl : (14 ≤ c.pc ∧ c.pc ≤ 261) ∨ (272 ≤ c.pc ∧ c.pc ≤ 557) →
      g' "cls" (c.l "l") = g "cls" (c.l "l") := fun hp => by
    by_cases hu : inUse c
    · exact hkl hu
    · refine hk _ ?_
      unfold inUse at hu
      by_cases e23 : c.pc = 255
      · exact h.wonB e23 (by
          rcases Nat.eq_zero_or_pos (c.l "old") with z | z
          · exact z
          · exact absurd (Or.inr (Or.inr (Or.inl ⟨e23, by omega⟩))) hu)
      · by_cases e261 : c.pc = 261
        · have := h.topL e261
          rw [← this]
          exact this ▸ h.topOwned (by omega) (by
            have := (h.lRange (by omega)).1; rw [h.topL e261]; omega)
        · exact h.wonA (by omega)
  have kt : c.pc ≠ 558 → c.l "top" ≠ 0 →
      g' "cls" (c.l "top") = g "cls" (c.l "top") := fun hp ht => by
    by_cases hr : 272 ≤ c.pc ∧ c.pc ≤ 557
    · rw [← (h.relL (by omega)).1]; exact kl (Or.inr hr)
    · by_cases hn : 559 ≤ c.pc ∧ c.pc ≤ 563
      · rw [h.nbTop hn] at ht ⊢
        exact hk _ ((h.nbOwn (by omega)).2.1 ht)
      · exact hk _ (h.topOwned (by omega) ht)
  have onstk : ∀ y, g "owner" y = c.id + 1 →
      c.pc ≠ 558 →
      (c.l "top" ≠ 0 ∧ g "cls" y ≤ g "cls" (c.l "top") ∧
        (g "cls" y = g "cls" (c.l "top") → y = c.l "top")) →
      (c.l "top" ≠ 0 ∧ g' "cls" y ≤ g' "cls" (c.l "top") ∧
        (g' "cls" y = g' "cls" (c.l "top") → y = c.l "top")) := fun y hy hp a => by
    rw [hk y hy, kt hp a.1]; exact a
  have under : ∀ y, g "owner" y = c.id + 1 →
      (g "below" y ≤ NLOCKS ∧ (g "below" y ≠ 0 → g "owner" (g "below" y) = c.id + 1 ∧
          g "cls" (g "below" y) < g "cls" y)) →
      (g' "below" y ≤ NLOCKS ∧ (g' "below" y ≠ 0 → g' "owner" (g' "below" y) = c.id + 1 ∧
          g' "cls" (g' "below" y) < g' "cls" y)) := fun y hy a => by
    rw [hb y hy, hk y hy]
    refine ⟨a.1, fun hne => ?_⟩
    obtain ⟨a1, a2⟩ := a.2 hne
    rw [hk _ a1]; exact ⟨(ho _).2 a1, a2⟩
  exact
  { dead := h.dead
    cur := fun hp => by rw [hc]; exact h.cur hp
    meId := h.meId
    selfId := h.selfId
    lChosen := h.lChosen
    lRange := h.lRange
    kcL := fun hp => by
      rw [hkl (by unfold inUse; omega)]; exact h.kcL hp
    ncK := fun hp => by rw [kl (Or.inl hp)]; exact h.ncK hp
    lAbove := h.lAbove
    topB := h.topB
    tcK := fun hp => by
      refine ⟨(h.tcK hp).1, fun ht => ?_⟩
      rw [kt (by omega) ht]; exact (h.tcK hp).2 ht
    topL := h.topL
    topOwned := fun hp ht => (ho _).2 (h.topOwned hp ht)
    topPos := h.topPos
    wonA := fun hp => (ho _).2 (h.wonA hp)
    wonB := fun hp h0 => (ho _).2 (h.wonB hp h0)
    pushed := fun hp => by
      rw [hb _ (h.wonA (Or.inr (Or.inr hp)))]; exact h.pushed hp
    gave := fun hp e => h.gave hp ((ho _).1 e)
    relL := h.relL
    ownsA := fun hp y hy => onstk y ((ho y).1 hy) (by omega) (h.ownsA hp y ((ho y).1 hy))
    ownsB := fun hp y hy => by
      rcases h.ownsB hp y ((ho y).1 hy) with a | a
      · exact Or.inl a
      · exact Or.inr (onstk y ((ho y).1 hy) (by omega) a)
    ownsC := fun hp h0 y hy => onstk y ((ho y).1 hy) (by omega) (h.ownsC hp h0 y ((ho y).1 hy))
    stackA := fun hp y hy => by
      have hy' := (ho y).1 hy
      obtain ⟨a0, a, b⟩ := h.stackA hp y hy'
      refine ⟨(under y hy' ⟨a0, a⟩).1, (under y hy' ⟨a0, a⟩).2, fun z hz hzy => ?_⟩
      have hz' := (ho z).1 hz
      rw [hk z hz', hk y hy'] at hzy
      obtain ⟨b1, b2, b3⟩ := b z hz' hzy
      rw [hb y hy', hk z hz', hk _ (a b1).1]
      exact ⟨b1, b2, b3⟩
    stackB := fun hp y hy hyl => by
      have hy' := (ho y).1 hy
      obtain ⟨a0, a, b⟩ := h.stackB hp y hy' hyl
      refine ⟨(under y hy' ⟨a0, a⟩).1, (under y hy' ⟨a0, a⟩).2, fun z hz hzl hzy => ?_⟩
      have hz' := (ho z).1 hz
      rw [hk z hz', hk y hy'] at hzy
      obtain ⟨b1, b2, b3⟩ := b z hz' hzl hzy
      rw [hb y hy', hk z hz', hk _ (a b1).1]
      exact ⟨b1, b2, b3⟩
    nbOK := fun hp => by
      obtain ⟨a0, a, b⟩ := h.nbOK hp
      have hl : g' "cls" (c.l "l") = g "cls" (c.l "l") := by
        by_cases e : c.pc = 271
        · have r := h.relL (by omega)
          rw [r.1]; exact hk _ (h.topOwned (by omega) (by rw [← r.1]; exact r.2))
        · exact kl (Or.inr (by omega))
      refine ⟨a0, fun hne => ?_, fun z hz hzl => ?_⟩
      · obtain ⟨a1, a2⟩ := a hne
        rw [hk _ a1, hl]; exact ⟨(ho _).2 a1, a2⟩
      · have hz' := (ho z).1 hz
        rw [hk z hz', hl] at hzl
        obtain ⟨b1, b2, b3⟩ := b z hz' hzl
        rw [hk z hz', hk _ (a b1).1]
        exact ⟨b1, b2, b3⟩
    nbOwn := fun hp => by
      obtain ⟨a0, a, b⟩ := h.nbOwn hp
      refine ⟨a0, fun hne => (ho _).2 (a hne), fun z hz => ?_⟩
      have hz' := (ho z).1 hz
      obtain ⟨b1, b2, b3⟩ := b z hz'
      rw [hk z hz', hk _ (a b1)]
      exact ⟨b1, b2, b3⟩
    nbTop := h.nbTop
    nbZero := h.nbZero
    nbPos := h.nbPos
    kcNb := fun hp => by
      rw [hk _ ((h.nbOwn (by omega)).2.1 (h.nbPos (Or.inr hp)))]; exact h.kcNb hp
    chB := h.chB
    ocK := fun hp => by rw [kl (by omega)]; exact h.ocK hp
    chOwn := h.chOwn
    mcOc := h.mcOc
    scAbove := h.scAbove
    chAbove := h.chAbove
    chPos := h.chPos
    chNz := h.chNz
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
    csId := h.csId
    rlChosen := h.rlChosen
    rlRange := h.rlRange
    rpPuts := fun hp => Nat.le_trans (h.rpPuts hp) (hrp hp)
    retA := fun hp e => by
      obtain ⟨a, b⟩ := hra hp e
      rw [a, b]; exact h.retA hp e
    retB := fun hp => by
      obtain ⟨a, b⟩ := hrb hp
      rw [a, b]; exact h.retB hp
    hvB := h.hvB
    retC := fun hp => by rw [hrc hp]; exact h.retC hp
    tchK := fun hp => by rw [htc hp, kl (Or.inl (by omega))]; exact h.tchK hp
    e0le := fun hp => Nat.le_trans (h.e0le hp) (hep hp)
    chSc := h.chSc }

/-- The same of a write to none of `cls`, `gets`, `puts`, `tchain`,
`ep`. -/
theorem CpuOK.frame' {g g' : Store} {c : Cpu} (h : CpuOK g c)
    (ho : ∀ y, g' "owner" y = c.id + 1 ↔ g "owner" y = c.id + 1)
    (hb : ∀ y, g "owner" y = c.id + 1 → g' "below" y = g "below" y)
    (hc : g' "current" c.id = g "current" c.id)
    (hw : ((48 ≤ c.pc ∧ c.pc ≤ 50) ∨ (54 ≤ c.pc ∧ c.pc ≤ 245)) →
      g' "waiters" (c.l "l") = g "waiters" (c.l "l"))
    (hbs : g' "base" (c.id + 1) = g "base" (c.id + 1))
    (hon : ∀ τ, g' "on" τ ≤ NLOCKS)
    (hcl : g' "cls" = g "cls" := by funext x; simp [Store.set_def])
    (hge : g' "gets" = g "gets" := by funext x; simp [Store.set_def])
    (hpu : g' "puts" = g "puts" := by funext x; simp [Store.set_def])
    (htc : g' "tchain" = g "tchain" := by funext x; simp [Store.set_def])
    (hep : g' "ep" = g "ep" := by funext x; simp [Store.set_def]) : CpuOK g' c :=
  h.frameG ho hb hc hw hbs hon
    (fun y _ => by rw [hcl]) (fun _ => by rw [hcl]) (fun _ => by rw [hpu]; exact Nat.le_refl _)
    (fun _ _ => by rw [hge, hpu]; exact ⟨rfl, rfl⟩) (fun _ => by rw [hge, hpu]; exact ⟨rfl, rfl⟩)
    (fun _ => by rw [hcl]) (fun _ => by rw [htc]) (fun _ => by rw [hep]; exact Nat.le_refl _)

/-- The same of a write to neither `base` nor `on`. -/
theorem CpuOK.frame {g g' : Store} {c : Cpu} (h : CpuOK g c)
    (ho : ∀ y, g' "owner" y = c.id + 1 ↔ g "owner" y = c.id + 1)
    (hb : ∀ y, g "owner" y = c.id + 1 → g' "below" y = g "below" y)
    (hc : g' "current" c.id = g "current" c.id)
    (hw : ((48 ≤ c.pc ∧ c.pc ≤ 50) ∨ (54 ≤ c.pc ∧ c.pc ≤ 245)) →
      g' "waiters" (c.l "l") = g "waiters" (c.l "l"))
    (hbs : g' "base" = g "base" := by funext x; simp [Store.set_def])
    (hon : g' "on" = g "on" := by funext x; simp [Store.set_def])
    (hcl : g' "cls" = g "cls" := by funext x; simp [Store.set_def])
    (hge : g' "gets" = g "gets" := by funext x; simp [Store.set_def])
    (hpu : g' "puts" = g "puts" := by funext x; simp [Store.set_def])
    (htc : g' "tchain" = g "tchain" := by funext x; simp [Store.set_def])
    (hep : g' "ep" = g "ep" := by funext x; simp [Store.set_def]) : CpuOK g' c :=
  h.frame' ho hb hc hw (by rw [hbs]) (fun τ => by rw [hon]; exact h.onB τ) hcl hge hpu htc hep

/-- A write that touches none of the words a CPU's clauses read but
a `gets` word, by two, and no word of a retirer's own lock but so:
a reference taken by another CPU. -/
theorem CpuOK.frameGets {g : Store} {c : Cpu} (h : CpuOK g c) (l : Nat) :
    CpuOK (g.set "gets" l (g "gets" l + 2)) c :=
  h.frameG (fun y => by simp [Store.set_def]) (fun y _ => by simp [Store.set_def])
    (by simp [Store.set_def]) (fun _ => by simp [Store.set_def]) (by simp [Store.set_def])
    (fun τ => by simpa [Store.set_def] using h.onB τ) (fun y _ => by simp [Store.set_def])
    (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
    (fun _ _ => by
      by_cases e : c.l "rl" = l
      · simp [Store.set_def, e]
      · simp [Store.set_def, e])
    (fun _ => by
      by_cases e : c.l "rl" = l
      · simp [Store.set_def, e]
      · simp [Store.set_def, e])
    (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
    (fun _ => by simp [Store.set_def])

/-- A reference given back by another CPU, on a lock that is not a
retirer's dead one. -/
theorem CpuOK.framePuts {g : Store} {c : Cpu} (h : CpuOK g c) (l : Nat)
    (hne : retP c → c.l "rl" ≠ l) : CpuOK (g.set "puts" l (g "puts" l + 2)) c :=
  h.frameG (fun y => by simp [Store.set_def]) (fun y _ => by simp [Store.set_def])
    (by simp [Store.set_def]) (fun _ => by simp [Store.set_def]) (by simp [Store.set_def])
    (fun τ => by simpa [Store.set_def] using h.onB τ) (fun y _ => by simp [Store.set_def])
    (fun _ => by simp [Store.set_def])
    (fun _ => by
      by_cases e : c.l "rl" = l
      · simp [Store.set_def, e]
      · simp [Store.set_def, e])
    (fun hp e => by
      have := hne (Or.inl ⟨hp, e⟩)
      simp [Store.set_def, this])
    (fun hp => by
      have := hne (Or.inr hp)
      simp [Store.set_def, this])
    (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
    (fun _ => by simp [Store.set_def])

/-- A count of enrolments made by any thread: it only grows, which
is all a walker's clause reads of it. -/
theorem CpuOK.frameEp {g : Store} {c : Cpu} (h : CpuOK g c) (t : Nat) :
    CpuOK (g.set "ep" t (g "ep" t + 1)) c :=
  h.frameG (fun y => by simp [Store.set_def]) (fun y _ => by simp [Store.set_def])
    (by simp [Store.set_def]) (fun _ => by simp [Store.set_def]) (by simp [Store.set_def])
    (fun τ => by simpa [Store.set_def] using h.onB τ) (fun y _ => by simp [Store.set_def])
    (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
    (fun _ _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
    (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
    (fun _ => by
      by_cases e : c.l "o" = t
      · simp [Store.set_def, e]
      · simp [Store.set_def, e])

/-- Another thread's `tchain` word written. -/
theorem CpuOK.frameTch {g : Store} {c : Cpu} (h : CpuOK g c) (t v : Nat)
    (hne : t ≠ c.id + 1) : CpuOK (g.set "tchain" t v) c :=
  h.frameG (fun y => by simp [Store.set_def]) (fun y _ => by simp [Store.set_def])
    (by simp [Store.set_def]) (fun _ => by simp [Store.set_def]) (by simp [Store.set_def])
    (fun τ => by simpa [Store.set_def] using h.onB τ) (fun y _ => by simp [Store.set_def])
    (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
    (fun _ _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
    (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def, Ne.symm hne])
    (fun _ => by simp [Store.set_def])

/-- The clauses read eleven arrays of the store and no more. -/
theorem CpuOK.congr_g {g g' : Store} {c : Cpu} (h : CpuOK g c)
    (ho : g' "owner" = g "owner") (hb : g' "below" = g "below")
    (hc : g' "current" = g "current") (hw : g' "waiters" = g "waiters")
    (hbs : g' "base" = g "base") (hon : g' "on" = g "on")
    (hcl : g' "cls" = g "cls") (hge : g' "gets" = g "gets") (hpu : g' "puts" = g "puts")
    (htc : g' "tchain" = g "tchain") (hep : g' "ep" = g "ep") : CpuOK g' c :=
  h.frame (fun y => by rw [ho]) (fun y _ => by rw [hb]) (by rw [hc]) (fun _ => by rw [hw])
    hbs hon hcl hge hpu htc hep

/-! ## Assembling a step -/

/-- The invariant after a step of CPU `k`, from its parts. -/
theorem Inv.mk' (h : Inv s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hid : c'.id = (s.cpu k).id) (hcpu : CpuOK g' c')
    (hoth : ∀ c, c ≠ k → CpuOK g' (s.cpu c))
    (hch : Chains { g := g', cpu := upd s.cpu k c', ctx := s.ctx })
    (hlife : Life { g := g', cpu := upd s.cpu k c', ctx := s.ctx }) :
    Inv { g := g', cpu := upd s.cpu k c', ctx := s.ctx } where
  ids := forall_upd (P := fun c x => x.id = c.val) h.ids (hid.trans (h.ids k))
  cpu := fun c => by
    show CpuOK g' (upd s.cpu k c' c)
    by_cases e : c = k
    · subst e; rw [upd_same]; exact hcpu
    · rw [upd_ne _ _ _ _ e]; exact hoth c e
  chains := hch
  life := hlife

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

/-- What `lifeOK` says, of two CPUs a step apart: the same reference
held, and no retirement begun. -/
theorem lifeOK_sound {c c' : Cpu} {x : Option String}
    (hl : ∀ y, x ≠ some y → c'.l y = c.l y) (hid : c'.id = c.id)
    (h : lifeOK c.pc c'.pc x = true) :
    useL c' = useL c ∧ (retP c' → retP c ∧ c'.l "rl" = c.l "rl") := by
  unfold lifeOK at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨u1, u2⟩, u3⟩, r1⟩, r2⟩ := h
  have hiff : inUse c' ↔ inUse c := by
    rw [← UseF_fm, ← UseF_fm]; exact Fm.same_sound hl hid u1 u2
  refine ⟨?_, fun hr => ?_⟩
  · unfold useL
    by_cases hu : inUse c
    · have hu' := hiff.2 hu
      have hm := Fm.may_sound ((UseF_fm c').2 hu')
      rcases u3 with u3 | u3
      · rw [hm] at u3; exact absurd u3 (by simp)
      · simp only [hu, hu', ite_true, notIn_frame u3 hl "l" (by simp)]
    · have hu' : ¬ inUse c' := fun a => hu (hiff.1 a)
      simp only [hu, hu', ite_false]
  · have hr' : RetF.eval 0 c' := by rw [RetF_fm]; exact hr
    have hm := Fm.may_sound hr'
    refine ⟨by rw [← RetF_fm]; exact Fm.imp_sound hl hid r1 hr', ?_⟩
    rcases r2 with r2 | r2
    · rw [hm] at r2; exact absurd r2 (by simp)
    · exact notIn_frame r2 hl "rl" (by simp)

/-- A step that writes neither word of a chain lock and gains its CPU
no role, from the kernel's two checks of it: the clauses carried,
the excepted ones as goals, the other CPUs' clauses asked of the
step where it writes a word they read, and the references. -/
theorem Inv.wr (h : Inv s) (k : Fin n) (c' : Cpu) (g' : Store) {p q : Nat}
    {x w : Option String} {ex : List Nat}
    (hk : carryOK p q x w ex 0 cpuCl = true) (hr : rolesOK p q x = true)
    (hp : (s.cpu k).pc = p) (hq : c'.pc = q) (hg : ∀ u, w ≠ some u → g' u = s.g u)
    (hl : ∀ y, x ≠ some y → c'.l y = (s.cpu k).l y) (hid : c'.id = (s.cpu k).id)
    (hlo : w ≠ some "lk_owner") (hln : w ≠ some "lk_next")
    (hoth : ∀ c, c ≠ k → CpuOK g' (s.cpu c)) (hex : Obls g' c' cpuCl ex)
    (hlife : Life { g := g', cpu := upd s.cpu k c', ctx := s.ctx }) :
    Inv { g := g', cpu := upd s.cpu k c', ctx := s.ctx } := by
  subst hp; subst hq
  obtain ⟨r1, r2, r3⟩ := rolesOK_sound hl hid hr
  refine h.mk' k c' g' hid (CpuOK.carry hk (h.cpu k) rfl rfl hg hl hid hex) hoth
    (h.chains.keep k c' g' (fun b => ⟨by rw [hg _ hlo], by rw [hg _ hln]⟩) r1 r2
      (fun hf => ?_)) hlife
  obtain ⟨a, b, c⟩ := r3 hf
  rw [c, b]; exact h.chains.sv k a

/-- The references across a step that writes none of the words they
are counted in, of a CPU that holds what it held. -/
theorem Life.same (h : Life s) (k : Fin n) (c' : Cpu) (g' : Store)
    (hge : g' "gets" = s.g "gets") (hpu : g' "puts" = s.g "puts")
    (hov : g' "owner" = s.g "owner") (hcl : g' "cls" = s.g "cls")
    (hu : useL c' = useL (s.cpu k))
    (hr : retP c' → retP (s.cpu k) ∧ c'.l "rl" = (s.cpu k).l "rl") :
    Life { g := g', cpu := upd s.cpu k c', ctx := s.ctx } :=
  h.keep k c' g' hge hpu (fun y => by rw [hov]) (fun y _ => by rw [hcl]) hu hr

/-- A step that writes no word, the references by hand. -/
theorem Inv.loc' (h : Inv s) (k : Fin n) (c' : Cpu) {p q : Nat} {x : Option String}
    {ex : List Nat} (hk : carryOK p q x none ex 0 cpuCl = true) (hr : rolesOK p q x = true)
    (hp : (s.cpu k).pc = p) (hq : c'.pc = q)
    (hl : ∀ y, x ≠ some y → c'.l y = (s.cpu k).l y) (hid : c'.id = (s.cpu k).id)
    (hu : useL c' = useL (s.cpu k))
    (hrt : retP c' → retP (s.cpu k) ∧ c'.l "rl" = (s.cpu k).l "rl")
    (hex : Obls s.g c' cpuCl ex) :
    Inv { g := s.g, cpu := upd s.cpu k c', ctx := s.ctx } :=
  h.wr k c' s.g hk hr hp hq (fun _ _ => rfl) hl hid (by simp) (by simp) (fun c _ => h.cpu c) hex
    (h.life.same k c' s.g rfl rfl rfl rfl hu hrt)

/-- The same, the references by the kernel's check. -/
theorem Inv.loc (h : Inv s) (k : Fin n) (c' : Cpu) {p q : Nat} {x : Option String}
    {ex : List Nat} (hk : carryOK p q x none ex 0 cpuCl = true) (hr : rolesOK p q x = true)
    (hlk : lifeOK p q x = true)
    (hp : (s.cpu k).pc = p) (hq : c'.pc = q)
    (hl : ∀ y, x ≠ some y → c'.l y = (s.cpu k).l y) (hid : c'.id = (s.cpu k).id)
    (hex : Obls s.g c' cpuCl ex) :
    Inv { g := s.g, cpu := upd s.cpu k c', ctx := s.ctx } := by
  subst hp; subst hq
  obtain ⟨a, b⟩ := lifeOK_sound hl hid hlk
  exact h.loc' k c' hk hr rfl rfl hl hid a b hex

/-! ## The table -/

/-- The instruction at `p` writes none of the thirteen words the
invariant reads, and each step it can make carries every clause,
gains its CPU no role and leaves it the reference it held. -/
def okN (p : Nat) (ins : Instr) : Bool :=
  ins.plain && ins.keepsW "owner" && ins.keepsW "below" && ins.keepsW "current" &&
  ins.keepsW "waiters" && ins.keepsW "lk_owner" && ins.keepsW "lk_next" &&
  ins.keepsW "base" && ins.keepsW "on" && ins.keepsW "cls" && ins.keepsW "gets" &&
  ins.keepsW "puts" && ins.keepsW "tchain" && ins.keepsW "ep" &&
  (ins.nextPcs p).all fun q => carryOK p q ins.def? none [] 0 cpuCl && rolesOK p q ins.def? &&
    lifeOK p q ins.def?

/-- An instruction that passes keeps the invariant. -/
theorem neutral_step {k : Fin n} {v : Nat} {ins : Instr} (h : Inv s)
    (hi : prog[(s.cpu k).pc]? = some ins) (hx : okN (s.cpu k).pc ins = true) :
    Inv (step prog s k v) := by
  simp only [okN, Bool.and_eq_true, List.all_eq_true] at hx
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpl, k1⟩, k2⟩, k3⟩, k6⟩, k4⟩, k5⟩, k7⟩, k8⟩, k9⟩, k10⟩, k11⟩, k12⟩,
    k13⟩, hq⟩ := hx
  rw [step_plain hi hpl]
  obtain ⟨⟨c1, c2⟩, c3⟩ := hq _ (Wait.exec_pc_mem s.g (s.cpu k) v ins)
  have hl := exec_frame s.g (s.cpu k) v ins
  have hid := Wait.exec_id s.g (s.cpu k) v ins
  obtain ⟨r1, r2, r3⟩ := rolesOK_sound hl hid c2
  obtain ⟨u1, u2⟩ := lifeOK_sound hl hid c3
  refine h.mk' k _ _ hid
    ((CpuOK.carry c1 (h.cpu k) rfl rfl (fun _ _ => rfl) hl hid trivial).congr_g
      (exec_keepsW k1 _ _ _) (exec_keepsW k2 _ _ _) (exec_keepsW k3 _ _ _)
      (exec_keepsW k6 _ _ _) (exec_keepsW k7 _ _ _) (exec_keepsW k8 _ _ _)
      (exec_keepsW k9 _ _ _) (exec_keepsW k10 _ _ _) (exec_keepsW k11 _ _ _)
      (exec_keepsW k12 _ _ _) (exec_keepsW k13 _ _ _))
    (fun c _ => (h.cpu c).congr_g (exec_keepsW k1 _ _ _) (exec_keepsW k2 _ _ _)
      (exec_keepsW k3 _ _ _) (exec_keepsW k6 _ _ _) (exec_keepsW k7 _ _ _)
      (exec_keepsW k8 _ _ _) (exec_keepsW k9 _ _ _) (exec_keepsW k10 _ _ _)
      (exec_keepsW k11 _ _ _) (exec_keepsW k12 _ _ _) (exec_keepsW k13 _ _ _))
    (h.chains.keep k _ _ (fun b => ⟨by rw [exec_keepsW k4], by rw [exec_keepsW k5]⟩) r1 r2
      (fun hf => ?_))
    (h.life.same k _ _ (exec_keepsW k10 _ _ _) (exec_keepsW k11 _ _ _) (exec_keepsW k1 _ _ _)
      (exec_keepsW k9 _ _ _) u1 u2)
  obtain ⟨a, b, c⟩ := r3 hf
  rw [c, b]; exact h.chains.sv k a

/-- The listing, as a term the kernel reads. -/
def progL : { L : List Instr // prog = L } := ⟨_, prog_eq⟩

set_option maxRecDepth 100000 in
/-- **The table.** Every instruction but those of `namedPcs` passes
`okN`. -/
theorem tbl : allPcs progL.1 598 (fun p => namedPcs.contains p) okN = true := by
  decide +kernel

/-- A CPU at a pc of the table keeps the invariant. -/
theorem table_step {k : Fin n} {v : Nat} (h : Inv s) (hN : (s.cpu k).pc < 598)
    (hx : namedPcs.contains (s.cpu k).pc = false) : Inv (step prog s k v) := by
  obtain ⟨ins, hi, ho⟩ := allPcs_get tbl hN hx
  rw [← progL.2] at hi
  exact neutral_step h hi ho

/-! ## The cases by name

Each begins with the old clauses in force at the pc as plain facts
(`kf`), runs the instruction (`step_simp`), and gives the step's
lemma the kernel's checks; what is left is the excepted clauses,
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
  have f_kcL := (h.cpu k).kcL
  have f_ncK := (h.cpu k).ncK
  have f_lAbove := (h.cpu k).lAbove
  have f_topB := (h.cpu k).topB
  have f_tcK := (h.cpu k).tcK
  have f_topL := (h.cpu k).topL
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
  have f_stackA := (h.cpu k).stackA
  have f_stackB := (h.cpu k).stackB
  have f_nbOK := (h.cpu k).nbOK
  have f_nbOwn := (h.cpu k).nbOwn
  have f_nbTop := (h.cpu k).nbTop
  have f_nbZero := (h.cpu k).nbZero
  have f_nbPos := (h.cpu k).nbPos
  have f_kcNb := (h.cpu k).kcNb
  have f_chB := (h.cpu k).chB
  have f_ocK := (h.cpu k).ocK
  have f_chOwn := (h.cpu k).chOwn
  have f_mcOc := (h.cpu k).mcOc
  have f_scAbove := (h.cpu k).scAbove
  have f_chAbove := (h.cpu k).chAbove
  have f_chPos := (h.cpu k).chPos
  have f_chNz := (h.cpu k).chNz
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
  have f_csId := (h.cpu k).csId
  have f_rlChosen := (h.cpu k).rlChosen
  have f_rlRange := (h.cpu k).rlRange
  have f_rpPuts := (h.cpu k).rpPuts
  have f_retA := (h.cpu k).retA
  have f_retB := (h.cpu k).retB
  have f_hvB := (h.cpu k).hvB
  have f_retC := (h.cpu k).retC
  have f_tchK := (h.cpu k).tchK
  have f_e0le := (h.cpu k).e0le
  have f_chSc := (h.cpu k).chSc
  cut_simp [$hp:ident] at f_dead f_cur f_meId f_selfId f_lChosen f_lRange f_kcL f_ncK
  cut_simp [$hp:ident] at f_lAbove f_tcK f_topL f_topOwned f_topPos f_wonA f_wonB f_pushed
  cut_simp [$hp:ident] at f_gave f_relL f_ownsA f_ownsB f_ownsC f_stackA f_stackB f_nbOK
  cut_simp [$hp:ident] at f_nbOwn f_nbTop f_nbZero f_nbPos f_kcNb f_chB f_ocK f_chOwn
  cut_simp [$hp:ident] at f_mcOc f_scAbove f_chAbove f_chPos f_chNz f_flagOuter f_pChosen f_baseB
  cut_simp [$hp:ident] at f_bB f_qB f_rB f_pB f_qP f_l2B f_l2Pos f_xB
  cut_simp [$hp:ident] at f_selfOff f_csId f_rlChosen f_rlRange f_rpPuts f_retA f_retB f_hvB
  cut_simp [$hp:ident] at f_retC f_tchK f_e0le f_chSc))

/-- The excepted clauses, each in its own words. -/
macro "obs" : tactic => `(tactic| simp only [Obls,
  ob_dead, ob_cur, ob_meId, ob_selfId, ob_lChosen, ob_lRange, ob_kcL,
  ob_ncK, ob_lAbove, ob_topB, ob_tcK, ob_topL, ob_topOwned, ob_topPos,
  ob_wonA, ob_wonB, ob_pushed, ob_gave, ob_relL, ob_ownsA, ob_ownsB,
  ob_ownsC, ob_stackA, ob_stackB, ob_nbOK, ob_nbOwn, ob_nbTop, ob_nbZero,
  ob_nbPos, ob_kcNb, ob_chB, ob_ocK, ob_chOwn, ob_mcOc, ob_scAbove,
  ob_chAbove, ob_chPos, ob_chNz, ob_flagOuter, ob_pChosen, ob_baseB, ob_bB,
  ob_qB, ob_rB, ob_pB, ob_qP, ob_onB, ob_l2B, ob_l2Pos,
  ob_xB, ob_selfOff, ob_csId, ob_rlChosen, ob_rlRange, ob_rpPuts, ob_retA,
  ob_retB, ob_hvB, ob_retC, ob_tchK, ob_e0le, ob_chSc])

/-- A range of the tickets' at a numeral pc, decided. -/
macro "rp0" : tactic => `(tactic| simp [waitP, freshP])
macro "rp " hp:ident : tactic => `(tactic| simp [waitP, freshP, $hp:ident])

/-- A step that writes one of the words the references are not
counted in, the references by the kernel's check. -/
theorem Inv.wrK (h : Inv s) (k : Fin n) (c' : Cpu) (g' : Store) {p q : Nat}
    {x w : Option String} {ex : List Nat}
    (hk : carryOK p q x w ex 0 cpuCl = true) (hr : rolesOK p q x = true)
    (hlk : lifeOK p q x = true)
    (hp : (s.cpu k).pc = p) (hq : c'.pc = q) (hg : ∀ u, w ≠ some u → g' u = s.g u)
    (hl : ∀ y, x ≠ some y → c'.l y = (s.cpu k).l y) (hid : c'.id = (s.cpu k).id)
    (hlo : w ≠ some "lk_owner") (hln : w ≠ some "lk_next")
    (hoth : ∀ c, c ≠ k → CpuOK g' (s.cpu c)) (hex : Obls g' c' cpuCl ex)
    (hge : g' "gets" = s.g "gets" := by funext x; simp [Store.set_def])
    (hpu : g' "puts" = s.g "puts" := by funext x; simp [Store.set_def])
    (hov : g' "owner" = s.g "owner" := by funext x; simp [Store.set_def])
    (hcl : g' "cls" = s.g "cls" := by funext x; simp [Store.set_def]) :
    Inv { g := g', cpu := upd s.cpu k c', ctx := s.ctx } := by
  subst hp; subst hq
  obtain ⟨a, b⟩ := lifeOK_sound hl hid hlk
  exact h.wr k c' g' hk hr rfl rfl hg hl hid hlo hln hoth hex (h.life.same k c' g' hge hpu hov hcl a b)

set_option hygiene false in
/-- A step that writes no word and gains no role, nothing excepted or
the excepted clauses left as the goal. -/
macro "loc_k " hp:ident ck:ident rk:ident lk:ident : tactic => `(tactic| (
  refine h.loc k _ $ck $rk $lk $hp rfl (by frame_l) rfl ?_
  first | exact trivial | obs))

theorem step_0 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 0) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq
  refine h.wrK k _ _ ck_0_1 rk_0_1 lk_0_1 hp rfl (by frame_g) (by frame_l) rfl (by simp)
    (by simp)
    (fun c hck => (h.cpu c).frame (fun y => by simp [Store.set_def])
      (fun y _ => by simp [Store.set_def]) ?_ (fun _ => by simp [Store.set_def])) ?_
  · have : (s.cpu c).id ≠ (s.cpu k).id := by
      rw [h.ids c, h.ids k]; exact fun e => hck (Fin.ext e)
    simp [Store.set_def, this]
  · obs; simp [Store.set_def]

theorem step_3 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 3) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq
  loc_k hp ck_3_4 rk_3_4 lk_3_4
  refine ⟨fun _ => ?_, trivial⟩
  simp only [upd_same, NPRIO, Concurrency.Lend.NPRIO]
  by_cases hv : v < 4 <;> simp [hv]

theorem step_580 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 580) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq
  loc_k hp ck_580_581 rk_580_581 lk_580_581
  refine ⟨fun _ => ?_, trivial⟩
  simp only [upd_same, NPRIO, Concurrency.Lend.NPRIO]
  by_cases hv : v < 4 <;> simp [hv]

theorem step_4 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 4) :
    Inv (step prog s k v) := by
  kf hp
  step_simp hp prog_eq
  refine h.wrK k _ _ ck_4_5 rk_4_5 lk_4_5 hp rfl (by frame_g) (by frame_l) rfl (by simp)
    (by simp)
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

theorem step_581 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 581) :
    Inv (step prog s k v) := by
  kf hp
  have hidk := h.ids k
  step_simp hp prog_eq
  refine h.wrK k _ _ ck_581_582 rk_581_582 lk_581_582 hp rfl (by frame_g) (by frame_l) rfl
    (by simp) (by simp)
    (fun c hck => (h.cpu c).frame' (fun y => by simp [Store.set_def])
      (fun y _ => by simp [Store.set_def]) (by simp [Store.set_def])
      (fun _ => by simp [Store.set_def]) ?_
      (fun τ => by simpa [Store.set_def] using (h.cpu c).onB τ)) ?_
  · have : (s.cpu c).id + 1 ≠ (s.cpu k).l "self" := by
      rw [f_selfOff, h.ids c, hidk]; exact fun e => hck (Fin.ext (by omega))
    simp [Store.set_def, this]
  · obs
    refine ⟨fun _ => ?_, trivial⟩
    simpa [Store.set_def, upd_apply, f_selfOff] using f_pChosen

theorem step_8 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 8) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq
  loc_k hp ck_8_9 rk_8_9 lk_8_9
  refine ⟨fun _ => ?_, trivial⟩
  simp only [upd_same, NLOCKS]
  by_cases hv : v < 3 <;> simp [hv]

theorem step_9 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 9) :
    Inv (step prog s k v) := by
  kf hp
  step_simp hp prog_eq
  loc_k hp ck_9_10 rk_9_10 lk_9_10
  refine ⟨fun _ => ?_, trivial⟩
  simp only [upd_same, NLOCKS] at f_lChosen ⊢
  omega

/-- The reference taken. -/
theorem step_10 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 10) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq
  refine h.wr k _ _ ck_10_11 rk_10_11 hp rfl (by frame_g) (by frame_l) rfl (by simp) (by simp)
    (fun c _ => (h.cpu c).frameGets _) trivial
    (h.life.get k _ _ (by simp [useL, inUse, hp]) ?_ (by simp [retP]))
  by_cases e : s.g "gets" ((s.cpu k).l "l") % 2 = 0 <;> simp [useL, inUse, upd_apply, e]

theorem step_11 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 11) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq
  split <;> rename_i hc
  · have hu : (s.cpu k).l "u" % 2 = 0 := by simpa using hc
    refine h.loc' k _ ck_11_12 rk_11_12 hp rfl (by frame_l) rfl ?_ (by simp [retP]) trivial
    simp [useL, inUse, hp, hu]
  · have hu : ¬ (s.cpu k).l "u" % 2 = 0 := by simpa using hc
    refine h.loc' k _ ck_11_265 rk_11_265 hp rfl (by frame_l) rfl ?_ (by simp [retP]) trivial
    simp [useL, inUse, hp, hu]

theorem step_12 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 12) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq
  loc_k hp ck_12_13 rk_12_13 lk_12_13
  simp [upd_apply]

theorem step_13 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 13) :
    Inv (step prog s k v) := by
  kf hp
  step_simp hp prog_eq
  loc_k hp ck_13_14 rk_13_14 lk_13_14
  simp [upd_apply, f_kcL]

theorem step_14 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 14) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq
  split <;> rename_i hc
  · loc_k hp ck_14_15 rk_14_15 lk_14_15
    exact ⟨fun _ => of_decide_eq_true hc, trivial⟩
  · loc_k hp ck_14_263 rk_14_263 lk_14_263

theorem step_15 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 15) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq
  loc_k hp ck_15_16 rk_15_16 lk_15_16
  simp [upd_apply]

theorem step_16 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 16) :
    Inv (step prog s k v) := by
  kf hp
  step_simp hp prog_eq
  loc_k hp ck_16_17 rk_16_17 lk_16_17
  simp [upd_apply, f_meId, f_cur]

theorem step_19 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 19) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq
  simp only [↓reduceIte]
  loc_k hp ck_19_20 rk_19_20 lk_19_20

set_option hygiene false in
/-- The owner word's compare-and-swap, at 254. Won: the word names
the thread, which no other CPU's clause reads as its own, and the
CPU's reference becomes the owner word's. Lost: nothing is written. -/
macro "cas_k " hp:ident ck:ident rk:ident : tactic => `(tactic| (
  kf $hp
  have hidk := h.ids k
  have htl : (s.cpu k).l "top" ≠ 0 → (s.cpu k).l "top" ≠ (s.cpu k).l "l" := fun ht e => by
    have a := f_tcK.2 ht; rw [e] at a; omega
  by_cases h0 : s.g "owner" ((s.cpu k).l "l") = 0
  · step_simp $hp prog_eq
    simp only [h0, ↓reduceIte]
    refine h.wr k _ _ $ck $rk $hp rfl (by frame_g) (by frame_l) rfl (by simp) (by simp)
      (fun c hck => (h.cpu c).frame (fun y => ?_) (fun y _ => by simp [Store.set_def])
        (by simp [Store.set_def]) (fun _ => by simp [Store.set_def])) ?_
      (h.life.owner k _ _ _ (Or.inl ⟨h0, by rw [f_selfId]; omega,
        by simp [useL, inUse, $hp:ident], by simp [useL, inUse, upd_apply]⟩) (by simp [retP]))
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
        fun _ y hy hyl => ?_, trivial⟩
      · have ht' : (s.cpu k).l "top" ≠ 0 := by simpa [upd_apply] using ht
        simpa [Store.set_def, upd_apply, htl ht'] using f_topOwned ht'
      · simp [Store.set_def, upd_apply, f_selfId]
      · by_cases e : y = (s.cpu k).l "l"
        · exact Or.inl (by simpa [upd_apply] using e)
        · refine Or.inr ?_
          have := f_ownsA y (by simpa [Store.set_def, e] using hy)
          simpa [Store.set_def, upd_apply] using this
      · exact absurd (by simp [upd_apply]) ho
      · have hyl' : y ≠ (s.cpu k).l "l" := by simpa [upd_apply] using hyl
        have hy' : s.g "owner" y = (s.cpu k).id + 1 := by simpa [Store.set_def, hyl'] using hy
        obtain ⟨a0, a, b⟩ := f_stackA y hy'
        refine ⟨by simpa [Store.set_def] using a0, fun hb => ?_, fun z hz hzl hzy => ?_⟩
        · have hb' : s.g "below" y ≠ 0 := by simpa [Store.set_def] using hb
          obtain ⟨a1, a2⟩ := a hb'
          have e2 : s.g "below" y ≠ (s.cpu k).l "l" := fun e => by rw [e, h0] at a1; omega
          simpa [Store.set_def, e2] using ⟨a1, a2⟩
        · have hzl' : z ≠ (s.cpu k).l "l" := by simpa [upd_apply] using hzl
          have := b z (by simpa [Store.set_def, hzl'] using hz) (by simpa [Store.set_def] using hzy)
          simpa [Store.set_def] using this
  · step_simp $hp prog_eq
    simp only [h0, ↓reduceIte]
    refine h.wr k _ _ $ck $rk $hp rfl (fun _ _ => rfl) (by frame_l) rfl (by simp) (by simp)
      (fun c _ => h.cpu c) ?_
      (h.life.same k _ _ rfl rfl rfl rfl
        (by simp [useL, inUse, $hp:ident, upd_apply, h0]) (by simp [retP]))
    obs
    refine ⟨fun _ ht => ?_, fun _ ho => ?_, fun _ y hy => ?_, fun _ _ y hy => ?_,
      fun _ y hy hyl => ?_, trivial⟩
    · simpa [upd_apply] using f_topOwned (by simpa [upd_apply] using ht)
    · exact absurd (by simpa [upd_apply] using ho) h0
    · exact Or.inr (by simpa [upd_apply] using f_ownsA y hy)
    · simpa [upd_apply] using f_ownsA y hy
    · obtain ⟨a0, a, b⟩ := f_stackA y hy
      exact ⟨a0, a, fun z hz _ hzy => b z hz hzy⟩))

theorem step_254 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 254) :
    Inv (step prog s k v) := by
  cas_k hp ck_254_255 rk_254_255

set_option hygiene false in
/-- The test of the compare-and-swap's answer, at 255. Won:
the lock is the thread's. Lost: what it owns is its stack, and the
lock asked for, of a class above the top's, is none of it. -/
macro "won_k " hp:ident ckw:ident rkw:ident ckl:ident rkl:ident : tactic => `(tactic| (
  kf $hp
  step_simp $hp prog_eq
  split <;> rename_i hc
  · have ho : (s.cpu k).l "old" = 0 := by simpa using hc
    refine h.loc' k _ $ckw $rkw $hp rfl (by frame_l) rfl
      (by simp [useL, inUse, $hp:ident, ho]) (by simp [retP]) ?_
    obs
    exact ⟨fun _ => f_wonB ho, trivial⟩
  · have ho : (s.cpu k).l "old" ≠ 0 := by simpa using hc
    refine h.loc' k _ $ckl $rkl $hp rfl (by frame_l) rfl
      (by simp [useL, inUse, $hp:ident, ho]) (by simp [retP]) ?_
    obs
    have hne : ∀ y, s.g "owner" y = (s.cpu k).id + 1 → y ≠ (s.cpu k).l "l" := fun y hy e => by
      obtain ⟨t0, a, _⟩ := f_ownsC ho y hy
      have := f_tcK.2 t0
      subst e; omega
    refine ⟨fun _ => f_ownsC ho, fun _ y hy => ?_, trivial⟩
    obtain ⟨a0, a, b⟩ := f_stackB y hy (hne y hy)
    exact ⟨a0, a, fun z hz hzy => b z hz (hne z hz) hzy⟩))

theorem step_255 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 255) :
    Inv (step prog s k v) := by
  won_k hp ck_255_256 rk_255_256 ck_255_258 rk_255_258

theorem step_34 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 34) :
    Inv (step prog s k v) := by
  kf hp
  step_simp hp prog_eq
  loc_k hp ck_34_35 rk_34_35 lk_34_35
  simp [upd_apply, f_cur]

theorem step_282 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 282) :
    Inv (step prog s k v) := by
  kf hp
  step_simp hp prog_eq
  loc_k hp ck_282_283 rk_282_283 lk_282_283
  simp [upd_apply, f_cur]

theorem step_36 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 36) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq
  loc_k hp ck_36_37 rk_36_37 lk_36_37
  simp [upd_apply]

theorem step_284 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 284) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq
  loc_k hp ck_284_285 rk_284_285 lk_284_285
  simp [upd_apply]

theorem step_186 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 186) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq
  loc_k hp ck_186_187 rk_186_187 lk_186_187
  simp [upd_apply]

theorem step_241 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 241) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq
  loc_k hp ck_241_242 rk_241_242 lk_241_242
  simp [upd_apply]

theorem step_38 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 38) :
    Inv (step prog s k v) := by
  kf hp
  step_simp hp prog_eq
  loc_k hp ck_38_39 rk_38_39 lk_38_39
  simp [upd_apply, f_kcL]

theorem step_286 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 286) :
    Inv (step prog s k v) := by
  kf hp
  step_simp hp prog_eq
  loc_k hp ck_286_287 rk_286_287 lk_286_287
  simp [upd_apply, f_kcL]

theorem step_39 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 39) :
    Inv (step prog s k v) := by
  kf hp
  step_simp hp prog_eq
  loc_k hp ck_39_40 rk_39_40 lk_39_40
  simp [upd_apply, f_kcL, f_ocK]

theorem step_287 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 287) :
    Inv (step prog s k v) := by
  kf hp
  step_simp hp prog_eq
  loc_k hp ck_287_288 rk_287_288 lk_287_288
  simp [upd_apply, f_kcL, f_ocK]

theorem step_187 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 187) :
    Inv (step prog s k v) := by
  kf hp
  step_simp hp prog_eq
  loc_k hp ck_187_188 rk_187_188 lk_187_188
  simp [upd_apply, f_kcL, f_ocK]

theorem step_242 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 242) :
    Inv (step prog s k v) := by
  kf hp
  step_simp hp prog_eq
  loc_k hp ck_242_243 rk_242_243 lk_242_243
  simp [upd_apply, f_kcL, f_ocK]

theorem step_55 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 55) :
    Inv (step prog s k v) := by
  kf hp
  step_simp hp prog_eq
  loc_k hp ck_55_56 rk_55_56 lk_55_56
  simp [upd_apply, f_cur]

theorem step_295 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 295) :
    Inv (step prog s k v) := by
  kf hp
  step_simp hp prog_eq
  loc_k hp ck_295_296 rk_295_296 lk_295_296
  simp [upd_apply, f_cur]

theorem step_566 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 566) :
    Inv (step prog s k v) := by
  kf hp
  step_simp hp prog_eq
  loc_k hp ck_566_567 rk_566_567 lk_566_567
  simp [upd_apply, f_cur]

theorem step_572 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 572) :
    Inv (step prog s k v) := by
  kf hp
  step_simp hp prog_eq
  loc_k hp ck_572_573 rk_572_573 lk_572_573
  simp [upd_apply, f_cur]

theorem step_112 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 112) :
    Inv (step prog s k v) :=
  ((h.cpu k).dead (Or.inl hp)).elim

theorem step_194 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 194) :
    Inv (step prog s k v) :=
  ((h.cpu k).dead (Or.inr (Or.inl hp))).elim

theorem step_208 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 208) :
    Inv (step prog s k v) :=
  ((h.cpu k).dead (Or.inr (Or.inr (Or.inl hp)))).elim

theorem step_107 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 107) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq
  split <;> rename_i hc
  · loc_k hp ck_107_108 rk_107_108 lk_107_108
    exact ⟨fun _ => by simpa using hc, trivial⟩
  · loc_k hp ck_107_111 rk_107_111 lk_107_111

theorem step_178 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 178) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq
  split <;> rename_i hc
  · loc_k hp ck_178_179 rk_178_179 lk_178_179
    exact ⟨fun _ => by simpa using hc, trivial⟩
  · loc_k hp ck_178_182 rk_178_182 lk_178_182

theorem step_267 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 267) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq
  split <;> rename_i hc
  · loc_k hp ck_267_268 rk_267_268 lk_267_268
  · loc_k hp ck_267_269 rk_267_269 lk_267_269
    exact ⟨fun _ => by simpa using hc, trivial⟩

theorem step_269 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 269) :
    Inv (step prog s k v) := by
  kf hp
  step_simp hp prog_eq
  loc_k hp ck_269_270 rk_269_270 lk_269_270
  simpa [upd_apply] using f_topPos

theorem step_270 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 270) :
    Inv (step prog s k v) := by
  kf hp
  step_simp hp prog_eq
  loc_k hp ck_270_271 rk_270_271 lk_270_271
  have hown := f_topOwned (by rw [← f_relL.1]; exact f_relL.2)
  rw [← f_relL.1] at hown
  obtain ⟨a, b, c⟩ := f_stackA _ hown
  refine ⟨fun _ => ?_, trivial⟩
  simp only [upd_apply]
  simpa using ⟨a, b, c⟩

/-! ### The flag's writes -/

theorem step_47 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 47) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq
  refine h.wrK k _ _ ck_47_48 rk_47_48 lk_47_48 hp rfl (by frame_g) (by frame_l) rfl (by simp)
    (by simp)
    (fun c hck => (h.cpu c).frame (fun y => by simp [Store.set_def])
      (fun y _ => by simp [Store.set_def]) (by simp [Store.set_def]) (fun hr => ?_)) ?_
  · have := (h.cpu c).flagOuter hr
    by_cases e : (s.cpu c).l "l" = (s.cpu k).l "l"
    · simp [Store.set_def, e, ← this]
    · simp [Store.set_def, e]
  · obs; simp [Store.set_def, upd_apply]

/-- The release's clear. No CPU in the block path of the same lock
reads it: that CPU and the releaser would hold one chain, the
lock's class's. -/
theorem step_553 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 553) :
    Inv (step prog s k v) := by
  have hrel : Holds (s.cpu k) ((s.cpu k).l "oc") := Or.inl ⟨Or.inr (by rw [hp]; decide), rfl⟩
  have hoc := (h.cpu k).ocK (Or.inr (by omega))
  step_simp hp prog_eq
  refine h.wrK k _ _ ck_553_554 rk_553_554 lk_553_554 hp rfl (by frame_g) (by frame_l) rfl
    (by simp) (by simp) (fun c hck => (h.cpu c).frame (fun y => by simp [Store.set_def])
      (fun y _ => by simp [Store.set_def]) (by simp [Store.set_def]) (fun hr => ?_)) trivial
  have e : (s.cpu c).l "l" ≠ (s.cpu k).l "l" := fun e => by
    have hoc' := (h.cpu c).ocK (Or.inl (by omega))
    rw [e, ← hoc] at hoc'
    exact hck (h.chains.one c k _ (Or.inl ⟨Or.inl (by unfold outerP; omega), hoc'.symm⟩) hrel)
  simp [Store.set_def, e]

/-- The retirer's clear of a dead lock's flag: no CPU in a block
path has the lock in hand, a reference out on it or its owner. -/
theorem step_592 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 592) :
    Inv (step prog s k v) := by
  have hd := ((h.cpu k).retB (by omega)).1
  obtain ⟨d1, d2, _⟩ := h.life.dead _ hd
  step_simp hp prog_eq
  refine h.wrK k _ _ ck_592_593 rk_592_593 lk_592_593 hp rfl (by frame_g) (by frame_l) rfl
    (by simp) (by simp) (fun c hck => (h.cpu c).frame (fun y => by simp [Store.set_def])
      (fun y _ => by simp [Store.set_def]) (by simp [Store.set_def]) (fun hr => ?_)) trivial
  have e : (s.cpu c).l "l" ≠ (s.cpu k).l "rl" := fun e => by
    by_cases hu : inUse (s.cpu c)
    · have := cpuSum_zero d1 c
      simp [useL, hu, e] at this
    · have hown : s.g "owner" ((s.cpu c).l "l") = (s.cpu c).id + 1 := by
        unfold inUse at hu
        exact absurd (Or.inr (Or.inl (by omega))) hu
      rw [e, d2] at hown; omega
  simp [Store.set_def, e]

/-! ### The stack's writes -/

theorem step_259 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 259) :
    Inv (step prog s k v) := by
  kf hp
  have hidk := h.ids k
  step_simp hp prog_eq
  refine h.wrK k _ _ ck_259_260 rk_259_260 lk_259_260 hp rfl (by frame_g) (by frame_l) rfl
    (by simp) (by simp) (fun c hck => (h.cpu c).frame (fun y => by simp [Store.set_def])
      (fun y hy => ?_) (by simp [Store.set_def])
      (fun _ => by simp [Store.set_def])) ?_
  · have e : y ≠ (s.cpu k).l "l" := by
      intro e; rw [e, f_wonA, h.ids c, hidk] at hy
      exact hck (Fin.ext (by omega))
    simp [Store.set_def, e]
  · obs
    refine ⟨fun _ => by simp [Store.set_def, upd_apply], fun _ y hy hyl => ?_, trivial⟩
    have hyl' : y ≠ (s.cpu k).l "l" := by simpa [upd_apply] using hyl
    have hy' : s.g "owner" y = (s.cpu k).id + 1 := by simpa [Store.set_def] using hy
    obtain ⟨a0, a, b⟩ := f_stackB y hy' hyl'
    refine ⟨by simpa [Store.set_def, hyl'] using a0, fun hb => ?_, fun z hz hzl hzy => ?_⟩
    · have hb' : s.g "below" y ≠ 0 := by simpa [Store.set_def, hyl'] using hb
      simpa [Store.set_def, hyl'] using a hb'
    · have hzl' : z ≠ (s.cpu k).l "l" := by simpa [upd_apply] using hzl
      have := b z (by simpa [Store.set_def] using hz) hzl' (by simpa [Store.set_def] using hzy)
      simpa [Store.set_def, hyl'] using this

theorem step_260 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 260) :
    Inv (step prog s k v) := by
  kf hp
  step_simp hp prog_eq
  loc_k hp ck_260_261 rk_260_261 lk_260_261
  have hl0 : (s.cpu k).l "l" ≠ 0 := by omega
  -- What is on the old stack is of a class under the new lock's.
  have hlow : ∀ y, s.g "owner" y = (s.cpu k).id + 1 → y ≠ (s.cpu k).l "l" →
      (s.cpu k).l "top" ≠ 0 ∧ s.g "cls" y ≤ s.g "cls" ((s.cpu k).l "top") ∧
      (s.g "cls" y = s.g "cls" ((s.cpu k).l "top") → y = (s.cpu k).l "top") ∧
      s.g "cls" y < s.g "cls" ((s.cpu k).l "l") := fun y hy hyl => by
    rcases f_ownsB y hy with a | ⟨a, b, c⟩
    · exact absurd a hyl
    · have := f_tcK.2 a
      exact ⟨a, b, c, by omega⟩
  refine ⟨fun _ => ?_, fun _ => ?_, fun _ _ => ?_, fun _ y hy => ?_, fun _ y hy => ?_, trivial⟩
  · simpa [upd_apply] using f_lRange.2
  · simp [upd_apply]
  · simpa [upd_apply] using f_wonA
  · simp only [upd_same]
    by_cases e : y = (s.cpu k).l "l"
    · subst e; exact ⟨hl0, Nat.le_refl _, fun _ => rfl⟩
    · obtain ⟨_, _, _, d⟩ := hlow y hy e
      exact ⟨hl0, by omega, fun e' => by omega⟩
  · by_cases e : y = (s.cpu k).l "l"
    · subst e
      rw [f_pushed]
      refine ⟨f_topB, fun ht => ⟨f_topOwned ht, by have := f_tcK.2 ht; omega⟩,
        fun z hz hzy => ?_⟩
      have hzl : z ≠ (s.cpu k).l "l" := fun e => by subst e; omega
      obtain ⟨a, b, c, _⟩ := hlow z hz hzl
      exact ⟨a, b, c⟩
    · obtain ⟨a0, a, b⟩ := f_stackB y hy e
      refine ⟨a0, a, fun z hz hzy => ?_⟩
      have hzl : z ≠ (s.cpu k).l "l" := fun e' => by
        subst e'; have := (hlow y hy e).2.2.2; omega
      exact b z hz hzl hzy

theorem step_261 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 261) :
    Inv (step prog s k v) := by
  kf hp
  step_simp hp prog_eq
  loc_k hp ck_261_262 rk_261_262 lk_261_262
  refine ⟨fun _ => ?_, trivial⟩
  have hl0 : (s.cpu k).l "l" ≠ 0 := by omega
  simp [upd_apply, f_topL, hl0, f_ncK]

/-- The reference given back, the lock not taken. -/
theorem step_263 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 263) :
    Inv (step prog s k v) := by
  have hu : inUse (s.cpu k) := by unfold inUse; omega
  have hal := h.life.useAlive k hu
  step_simp hp prog_eq
  refine h.wr k _ _ ck_263_264 rk_263_264 hp rfl (by frame_g) (by frame_l) rfl (by simp)
    (by simp) (fun c _ => (h.cpu c).framePuts _ (fun hr e => ?_)) trivial
    (h.life.put k _ _ (by simp [useL, hu]) (by simp [useL, inUse]) (by simp [retP]))
  have hd : s.g "gets" ((s.cpu c).l "rl") % 2 = 1 := by
    rcases hr with ⟨a, b⟩ | a
    · exact ((h.cpu c).retA a b).1
    · exact ((h.cpu c).retB a).1
  rw [e] at hd; omega

theorem step_271 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 271) :
    Inv (step prog s k v) := by
  kf hp
  have hidk := h.ids k
  have hown := f_topOwned (by rw [← f_relL.1]; exact f_relL.2)
  rw [← f_relL.1] at hown
  step_simp hp prog_eq
  refine h.wr k _ _ ck_271_272 rk_271_272 hp rfl (by frame_g) (by frame_l) rfl (by simp)
    (by simp) (fun c hck => (h.cpu c).frame (fun y => ?_)
      (fun y _ => by simp [Store.set_def]) (by simp [Store.set_def])
      (fun _ => by simp [Store.set_def])) ?_
    (h.life.owner k _ _ _ (Or.inr ⟨by rw [hown]; omega, rfl,
      by simp [useL, inUse, hp], by simp [useL, inUse]⟩) (by simp [retP]))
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
    obtain ⟨n0, n1, n2⟩ := f_nbOK
    refine ⟨fun _ => by simp [Store.set_def, upd_apply], fun _ y hy => ?_,
      fun _ y hy => ?_, fun _ => ⟨n0, fun hnb => ?_, fun z hz hzl => ?_⟩, trivial⟩
    · simpa [Store.set_def, upd_apply] using f_ownsA y (hno y hy).2
    · obtain ⟨e, hy'⟩ := hno y hy
      obtain ⟨a0, a, b⟩ := f_stackA y hy'
      obtain ⟨_, t1, _⟩ := f_ownsA y hy'
      refine ⟨by simpa [Store.set_def] using a0, fun hb => ?_, fun z hz hzy => ?_⟩
      · have hb' : s.g "below" y ≠ 0 := by simpa [Store.set_def] using hb
        obtain ⟨a1, a2⟩ := a hb'
        have e2 : s.g "below" y ≠ (s.cpu k).l "l" := fun e => by
          rw [e, f_relL.1] at a2; omega
        simpa [Store.set_def, e2] using ⟨a1, a2⟩
      · have := b z (hno z hz).2 (by simpa [Store.set_def] using hzy)
        simpa [Store.set_def] using this
    · have hnb' : (s.cpu k).l "nb" ≠ 0 := by simpa [upd_apply] using hnb
      obtain ⟨a1, a2⟩ := n1 hnb'
      have e2 : (s.cpu k).l "nb" ≠ (s.cpu k).l "l" := fun e => by rw [e] at a2; omega
      simpa [Store.set_def, upd_apply, e2] using ⟨a1, a2⟩
    · have := n2 z (hno z hz).2 (by simpa [Store.set_def, upd_apply] using hzl)
      simpa [Store.set_def, upd_apply] using this

/-- The reference given back after the release. What the thread
still owns is under the lock it read as lying below: said in no word
of the lock given up, which may now die. -/
theorem step_557 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 557) :
    Inv (step prog s k v) := by
  kf hp
  have hu : inUse (s.cpu k) := by unfold inUse; omega
  step_simp hp prog_eq
  refine h.wr k _ _ ck_557_558 rk_557_558 hp rfl (by frame_g) (by frame_l) rfl (by simp)
    (by simp) (fun c _ => (h.cpu c).framePuts _ (fun hr e => ?_)) ?_
    (h.life.put k _ _ (by simp [useL, hu]) (by simp [useL, inUse]) (by simp [retP]))
  · have hal := h.life.useAlive k hu
    have hd : s.g "gets" ((s.cpu c).l "rl") % 2 = 1 := by
      rcases hr with ⟨a, b⟩ | a
      · exact ((h.cpu c).retA a b).1
      · exact ((h.cpu c).retB a).1
    rw [e] at hd; omega
  · obs
    obtain ⟨n0, n1, n2⟩ := f_nbOK
    refine ⟨fun _ => ⟨n0, fun hnb => ?_, fun z hz => ?_⟩, trivial⟩
    · simpa [Store.set_def] using (n1 (by simpa using hnb)).1
    · have hz' : s.g "owner" z = (s.cpu k).id + 1 := by simpa [Store.set_def] using hz
      obtain ⟨_, t1, t2⟩ := f_ownsA z hz'
      have hzl : z ≠ (s.cpu k).l "l" := fun e => f_gave (e ▸ hz')
      have := n2 z hz' (by
        rw [← f_relL.1] at t1 t2
        rcases Nat.lt_or_ge (s.g "cls" z) (s.g "cls" ((s.cpu k).l "l")) with a | a
        · exact a
        · exact absurd (t2 (by omega)) hzl)
      simpa [Store.set_def] using this

theorem step_558 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 558) :
    Inv (step prog s k v) := by
  kf hp
  obtain ⟨n0, n1, n2⟩ := f_nbOwn
  step_simp hp prog_eq
  loc_k hp ck_558_559 rk_558_559 lk_558_559
  refine ⟨fun _ => ?_, fun _ y hy => ?_, fun _ => ?_, trivial⟩
  · simpa [upd_apply] using n0
  · simpa [upd_apply] using n2 y hy
  · simp [upd_apply]

theorem step_559 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 559) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq
  split <;> rename_i hc
  · loc_k hp ck_559_560 rk_559_560 lk_559_560
    exact ⟨fun _ => by simpa using hc, trivial⟩
  · loc_k hp ck_559_562 rk_559_562 lk_559_562
    exact ⟨fun _ => by simpa using hc, trivial⟩

theorem step_560 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 560) :
    Inv (step prog s k v) := by
  kf hp
  step_simp hp prog_eq
  loc_k hp ck_560_561 rk_560_561 lk_560_561
  refine ⟨fun _ => ?_, trivial⟩
  simp [upd_apply, f_nbTop, f_nbZero]

theorem step_561 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 561) :
    Inv (step prog s k v) := by
  kf hp
  step_simp hp prog_eq
  loc_k hp ck_561_564 rk_561_564 lk_561_564
  refine ⟨fun _ ht => ?_, trivial⟩
  rw [f_nbTop] at ht ⊢
  exact f_nbOwn.2.1 ht

theorem step_562 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 562) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq
  loc_k hp ck_562_563 rk_562_563 lk_562_563
  simp [upd_apply]

theorem step_563 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 563) :
    Inv (step prog s k v) := by
  kf hp
  step_simp hp prog_eq
  loc_k hp ck_563_564 rk_563_564 lk_563_564
  refine ⟨fun _ => ?_, fun _ ht => ?_, trivial⟩
  · simp [upd_apply, f_nbTop, f_nbPos, f_kcNb]
  · have ht' : (s.cpu k).l "top" ≠ 0 := by simpa [upd_apply] using ht
    rw [f_nbTop] at ht'
    simpa [upd_apply, f_nbTop] using f_nbOwn.2.1 ht'

/-! ### The levels, and where a thread sleeps -/

set_option hygiene false in
/-- An exchange on `on`: the value is a lock or none, which is all
any clause reads of the word. -/
macro "on_k " hp:ident ck:ident rk:ident lk:ident : tactic => `(tactic| (
  kf $hp
  step_simp $hp prog_eq
  refine h.wrK k _ _ $ck $rk $lk $hp rfl (by frame_g) (by frame_l) rfl (by simp) (by simp)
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

theorem step_56 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 56) :
    Inv (step prog s k v) := by
  on_k hp ck_56_57 rk_56_57 lk_56_57

theorem step_484 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 484) :
    Inv (step prog s k v) := by
  on_k hp ck_484_485 rk_484_485 lk_484_485

theorem step_68 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 68) :
    Inv (step prog s k v) := by
  kf hp
  step_simp hp prog_eq
  loc_k hp ck_68_69 rk_68_69 lk_68_69
  refine ⟨fun _ => ?_, trivial⟩
  simpa [upd_apply, f_selfId] using f_baseB

theorem step_70 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 70) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq
  split <;> rename_i hc
  · loc_k hp ck_70_71 rk_70_71 lk_70_71
    exact ⟨fun _ => of_decide_eq_true hc, trivial⟩
  · loc_k hp ck_70_79 rk_70_79 lk_70_79

theorem step_74 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 74) :
    Inv (step prog s k v) := by
  kf hp
  step_simp hp prog_eq
  loc_k hp ck_74_75 rk_74_75 lk_74_75
  refine ⟨fun _ => ?_, trivial⟩
  simp only [upd_same]; omega

theorem step_79 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 79) :
    Inv (step prog s k v) := by
  kf hp
  step_simp hp prog_eq
  loc_k hp ck_79_80 rk_79_80 lk_79_80
  refine ⟨fun _ => ?_, trivial⟩
  simpa [upd_apply] using f_bB

theorem step_80 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 80) :
    Inv (step prog s k v) := by
  kf hp
  step_simp hp prog_eq
  loc_k hp ck_80_81 rk_80_81 lk_80_81
  refine ⟨fun _ => ?_, trivial⟩
  simpa [upd_apply] using f_rB

theorem step_118 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 118) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq
  split <;> rename_i hc
  · loc_k hp ck_118_119 rk_118_119 lk_118_119
    exact ⟨fun _ => of_decide_eq_true hc, trivial⟩
  · loc_k hp ck_118_126 rk_118_126 lk_118_126

theorem step_121 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 121) :
    Inv (step prog s k v) := by
  kf hp
  step_simp hp prog_eq
  loc_k hp ck_121_122 rk_121_122 lk_121_122
  refine ⟨fun _ => ?_, trivial⟩
  simp only [upd_same]; omega

theorem step_177 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 177) :
    Inv (step prog s k v) := by
  kf hp
  step_simp hp prog_eq
  loc_k hp ck_177_178 rk_177_178 lk_177_178
  refine ⟨fun _ => ?_, trivial⟩
  simpa [upd_apply] using f_onB _

theorem step_182 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 182) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq
  split <;> rename_i hc
  · loc_k hp ck_182_183 rk_182_183 lk_182_183
  · loc_k hp ck_182_185 rk_182_185 lk_182_185
    exact ⟨fun _ => by simpa using hc, trivial⟩

/-! ### P3: the clamp -/

theorem step_188 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 188) :
    Inv (step prog s k v) := by
  kf hp
  step_simp hp prog_eq
  split <;> rename_i hc
  · loc_k hp ck_188_189 rk_188_189 lk_188_189
    refine ⟨fun _ => ?_, trivial⟩
    simp only [Bool.and_eq_true] at hc
    have c1' := of_decide_eq_true hc.1
    have c2' := of_decide_eq_true hc.2
    simp only [NCLASS]
    omega
  · loc_k hp ck_188_191 rk_188_191 lk_188_191

theorem step_189 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 189) :
    Inv (step prog s k v) := by
  kf hp
  step_simp hp prog_eq
  loc_k hp ck_189_190 rk_189_190 lk_189_190
  refine ⟨fun _ _ => ?_, fun _ _ => ?_, trivial⟩
  · simpa [upd_apply] using f_scAbove
  · simp [upd_apply]

theorem step_191 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 191) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq
  loc_k hp ck_191_192 rk_191_192 lk_191_192
  simp [upd_apply]

theorem step_192 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 192) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq
  split <;> rename_i hc
  · loc_k hp ck_192_193 rk_192_193 lk_192_193
  · loc_k hp ck_192_195 rk_192_195 lk_192_195
    exact ⟨fun _ => by simpa using hc, trivial⟩

/-! ### The walk's assignments of `x` and of `ch` -/

theorem step_99 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 99) :
    Inv (step prog s k v) := by
  kf hp
  step_simp hp prog_eq
  loc_k hp ck_99_100 rk_99_100 lk_99_100
  exact ⟨fun _ => by simpa [upd_apply] using f_lRange, trivial⟩

/-- No hop's chain yet: the walk holds its own lock's chain only. -/
theorem step_100 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 100) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq
  obtain ⟨u1, u2⟩ := lifeOK_sound (c := s.cpu k)
    (c' := { pc := 100 + 1, id := (s.cpu k).id, l := upd (s.cpu k).l "ch" 0 })
    (x := some "ch") (by frame_l) rfl (by rw [hp]; exact lk_100_101)
  refine h.mk' k _ _ rfl
    (CpuOK.carry ck_100_101 (h.cpu k) hp rfl (fun _ _ => rfl) (by frame_l) rfl
      (by obs; simp [upd_apply]))
    (fun c _ => h.cpu c)
    (h.chains.keep k _ _ (fun b => ⟨rfl, rfl⟩) (fun b hb => ?_) (by rp0) (by rp0))
    (h.life.same k _ _ rfl rfl rfl rfl u1 u2)
  simp [Holds, outerP, relP, hopNewP, hopOldP, upd_apply] at hb
  exact Or.inl ⟨Or.inl (by rw [hp]; decide), hb⟩

theorem step_239 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 239) :
    Inv (step prog s k v) := by
  kf hp
  step_simp hp prog_eq
  obtain ⟨u1, u2⟩ := lifeOK_sound (c := s.cpu k)
    (c' := { pc := 239 + 1, id := (s.cpu k).id, l := upd (s.cpu k).l "x" ((s.cpu k).l "l2") })
    (x := some "x") (by frame_l) rfl (by rw [hp]; exact lk_239_240)
  refine h.mk' k _ _ rfl
    (CpuOK.carry ck_239_240 (h.cpu k) hp rfl (fun _ _ => rfl) (by frame_l) rfl
      (by obs; exact ⟨fun _ => by simp only [upd_same]; omega, trivial⟩))
    (fun c _ => h.cpu c)
    (h.chains.keep k _ _ (fun b => ⟨rfl, rfl⟩) (fun b hb => ?_) (by rp0) (by rp0))
    (h.life.same k _ _ rfl rfl rfl rfl u1 u2)
  simp [Holds, outerP, relP, hopNewP, hopOldP, upd_apply] at hb
  rcases hb with hb | hb
  · exact Or.inl ⟨Or.inl (by rw [hp]; decide), hb⟩
  · exact Or.inr (Or.inl ⟨by rw [hp]; decide, hb.2⟩)

/-! ### The chain locks' steps -/

set_option hygiene false in
/-- The references across a step that writes a chain lock's word
only, of a CPU at a numeral pc. -/
macro "life_k " hp:ident : tactic => `(tactic|
  exact h.life.same k _ _ (by funext x; simp [Store.set_def]) (by funext x; simp [Store.set_def])
    (by funext x; simp [Store.set_def]) (by funext x; simp [Store.set_def])
    (by simp [useL, inUse, $hp:ident, upd_apply]) (by simp [retP]))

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
      (by simp [wch, hopP, waitP, freshP, upd_apply]) (by simp [upd_apply]))
    (by life_k $hp)))

theorem step_41 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 41) :
    Inv (step prog s k v) := by
  draw_k hp ck_41_42 "b"

theorem step_196 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 196) :
    Inv (step prog s k v) := by
  draw_k hp ck_196_197 "ch"

theorem step_289 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 289) :
    Inv (step prog s k v) := by
  draw_k hp ck_289_290 "b"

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
      (by simp [wch, hopP, waitP, freshP, upd_apply]))
    (h.life.same k _ _ rfl rfl rfl rfl (by simp [useL, inUse, $hp:ident, upd_apply])
      (by simp [retP]))))

theorem step_42 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 42) :
    Inv (step prog s k v) := by
  sv_k hp ck_42_43

theorem step_45 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 45) :
    Inv (step prog s k v) := by
  sv_k hp ck_45_46

theorem step_197 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 197) :
    Inv (step prog s k v) := by
  sv_k hp ck_197_198

theorem step_200 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 200) :
    Inv (step prog s k v) := by
  sv_k hp ck_200_201

theorem step_290 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 290) :
    Inv (step prog s k v) := by
  sv_k hp ck_290_291

theorem step_293 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 293) :
    Inv (step prog s k v) := by
  sv_k hp ck_293_294

set_option hygiene false in
/-- The test of the owner word read, in the lock's own two sections:
served, the CPU holds the chain P2 answered. -/
macro "enter_k " hp:ident ckn:ident rkn:ident lkn:ident cky:ident : tactic => `(tactic| (
  kf $hp
  step_simp $hp prog_eq
  split <;> rename_i hc
  · loc_k $hp $ckn $rkn $lkn
  · have hsv : (s.cpu k).l "sv" = (s.cpu k).l "tk" := by simpa using hc
    refine h.mk' k _ _ rfl
      (CpuOK.carry $cky (h.cpu k) $hp rfl (fun _ _ => rfl) (by frame_l) rfl trivial)
      (fun c _ => h.cpu c)
      (h.chains.enter k _ (by rp $hp) (by rp $hp) hsv (by rp0) (by rp0)
        (fun x hx => Or.inr ?_))
      (h.life.same k _ _ rfl rfl rfl rfl (by simp [useL, inUse, $hp:ident]) (by simp [retP]))
    simp [Holds, outerP, relP, hopNewP, hopOldP] at hx
    simp [wch, hopP, waitP, freshP, $hp:ident, hx, f_chB]))

theorem step_43 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 43) :
    Inv (step prog s k v) := by
  enter_k hp ck_43_44 rk_43_44 lk_43_44 ck_43_47

theorem step_291 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 291) :
    Inv (step prog s k v) := by
  enter_k hp ck_291_292 rk_291_292 lk_291_292 ck_291_295

/-- The hop's serve. The walker holds its own lock's chain and now
the hop's, the chain it asked for. -/
theorem step_198 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 198) :
    Inv (step prog s k v) := by
  have hwc : wch (s.cpu k) = (s.cpu k).l "ch" := by
    simp [wch, hopP, hp]
  have hout : Holds (s.cpu k) ((s.cpu k).l "oc") := Or.inl ⟨Or.inl (by rw [hp]; decide), rfl⟩
  step_simp hp prog_eq
  split <;> rename_i hc
  · loc_k hp ck_198_199 rk_198_199 lk_198_199
  · have hsv : (s.cpu k).l "sv" = (s.cpu k).l "tk" := by simpa using hc
    refine h.mk' k _ _ rfl
      (CpuOK.carry ck_198_202 (h.cpu k) hp rfl (fun _ _ => rfl) (by frame_l) rfl trivial)
      (fun c _ => h.cpu c)
      (h.chains.enter k _ (by rp hp) (by rp hp) hsv (by rp0) (by rp0)
        (fun x hx => ?_))
      (h.life.same k _ _ rfl rfl rfl rfl (by simp [useL, inUse, hp]) (by simp [retP]))
    simp [Holds, outerP, relP, hopNewP, hopOldP] at hx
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
      (fun x => by simp [Store.set_def]) ?_ (by rp0) (by rp0) ?_)
    (by life_k $hp)))

theorem step_50 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 50) :
    Inv (step prog s k v) := by
  kf hp
  serve_k hp ck_50_51 "b"
  · exact Or.inl ⟨Or.inl (by rw [hp]; decide), f_chB⟩
  · simp [Holds, outerP, relP, hopNewP, hopOldP]

theorem step_555 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 555) :
    Inv (step prog s k v) := by
  kf hp
  serve_k hp ck_555_556 "b"
  · exact Or.inl ⟨Or.inr (by rw [hp]; decide), f_chB⟩
  · simp [Holds, outerP, relP, hopNewP, hopOldP]

theorem step_245 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 245) :
    Inv (step prog s k v) := by
  kf hp
  serve_k hp ck_245_246 "ch"
  · exact Or.inl ⟨Or.inl (by rw [hp]; decide), f_chOwn⟩
  · simp [Holds, outerP, relP, hopNewP, hopOldP]

/-- The hop's chain let go at the drop: the walk had one (`ch` is not
0), and it is not the walker's own (the clamp). -/
theorem step_108 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 108) :
    Inv (step prog s k v) := by
  kf hp
  serve_k hp ck_108_109 "ch"
  · exact Or.inr (Or.inr ⟨by rw [hp]; decide, f_chNz, rfl⟩)
  · intro x hx
    simp [Holds, outerP, relP, hopNewP, hopOldP, upd_apply] at hx
    exact ⟨Or.inl ⟨Or.inl (by rw [hp]; decide), hx⟩, by
      rw [hx]; have := f_chAbove f_chNz; omega⟩

theorem step_179 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 179) :
    Inv (step prog s k v) := by
  kf hp
  serve_k hp ck_179_180 "ch"
  · exact Or.inr (Or.inr ⟨by rw [hp]; decide, f_chNz, rfl⟩)
  · intro x hx
    simp [Holds, outerP, relP, hopNewP, hopOldP, upd_apply] at hx
    exact ⟨Or.inl ⟨Or.inl (by rw [hp]; decide), hx⟩, by
      rw [hx]; have := f_chAbove f_chNz; omega⟩

theorem step_205 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 205) :
    Inv (step prog s k v) := by
  kf hp
  serve_k hp ck_205_206 "ch"
  · exact Or.inr (Or.inl ⟨by rw [hp]; decide, rfl⟩)
  · intro x hx
    simp [Holds, outerP, relP, hopNewP, hopOldP, upd_apply] at hx
    exact ⟨Or.inl ⟨Or.inl (by rw [hp]; decide), hx⟩, by
      rw [hx]; have := f_chAbove f_chPos; omega⟩

theorem step_212 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 212) :
    Inv (step prog s k v) := by
  kf hp
  serve_k hp ck_212_213 "ch"
  · exact Or.inr (Or.inl ⟨by rw [hp]; decide, rfl⟩)
  · intro x hx
    simp [Holds, outerP, relP, hopNewP, hopOldP, upd_apply] at hx
    exact ⟨Or.inl ⟨Or.inl (by rw [hp]; decide), hx⟩, by
      rw [hx]; have := f_chAbove f_chPos; omega⟩

/-! ### The retirer -/

theorem step_584 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 584) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq
  loc_k hp ck_584_585 rk_584_585 lk_584_585
  refine ⟨fun _ => ?_, trivial⟩
  simp only [upd_same, NLOCKS]
  by_cases hv : v < 3 <;> simp [hv]

theorem step_585 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 585) :
    Inv (step prog s k v) := by
  kf hp
  step_simp hp prog_eq
  loc_k hp ck_585_586 rk_585_586 lk_585_586
  refine ⟨fun _ => ?_, trivial⟩
  simp only [upd_same, NLOCKS] at f_rlChosen ⊢
  omega

theorem step_586 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 586) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq
  loc_k hp ck_586_587 rk_586_587 lk_586_587
  simp [upd_apply]

theorem step_593 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 593) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq
  loc_k hp ck_593_594 rk_593_594 lk_593_594
  refine ⟨fun _ => ?_, trivial⟩
  simp only [upd_same, NCLASS]
  by_cases hv : v < 3 <;> simp [hv]

/-- A retirer's lock is odd in `gets`. -/
theorem retP.odd (h : Inv s) {c : Fin n} (hr : retP (s.cpu c)) :
    s.g "gets" ((s.cpu c).l "rl") % 2 = 1 := by
  rcases hr with ⟨a, b⟩ | a
  · exact ((h.cpu c).retA a b).1
  · exact ((h.cpu c).retB a).1

/-- The retirer's compare-and-swap. Won: the lock had no reference
out and no owner, and is dead; no other retirer has it, theirs being
dead already. -/
theorem step_587 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 587) :
    Inv (step prog s k v) := by
  kf hp
  by_cases h0 : s.g "gets" ((s.cpu k).l "rl") = (s.cpu k).l "rp"
  · obtain ⟨l1, l2, l3, l4⟩ := h.life.last f_rpPuts h0
    have hpe := h.life.putsE ((s.cpu k).l "rl")
    have hoth : ∀ c : Fin n, retP (s.cpu c) → (s.cpu c).l "rl" ≠ (s.cpu k).l "rl" :=
      fun c hr e => by have := retP.odd h hr; rw [e] at this; omega
    step_simp hp prog_eq
    simp only [h0, ↓reduceIte]
    refine h.wr k _ _ ck_587_588 rk_587_588 hp rfl (by frame_g) (by frame_l) rfl (by simp)
      (by simp)
      (fun c hck => (h.cpu c).frameG (fun y => by simp [Store.set_def])
        (fun y _ => by simp [Store.set_def]) (by simp [Store.set_def])
        (fun _ => by simp [Store.set_def]) (by simp [Store.set_def])
        (fun τ => by simpa [Store.set_def] using (h.cpu c).onB τ)
        (fun y _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
        (fun _ => by simp [Store.set_def])
        (fun hp' e => by simp [Store.set_def, hoth c (Or.inl ⟨hp', e⟩)])
        (fun hp' => by simp [Store.set_def, hoth c (Or.inr hp')])
        (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
        (fun _ => by simp [Store.set_def])) ?_
      (h.life.retire k _ _ _ f_rpPuts h0 (by simp [useL, inUse, hp]) (by simp [upd_apply])
        (fun c _ hr => retP.odd h hr))
    obs
    refine ⟨fun _ _ => ?_, trivial⟩
    simp only [Store.set_def, upd_apply, and_self, ite_true, String.reduceEq, false_and,
      ite_false, reduceCtorEq]
    exact ⟨by omega, l2⟩
  · step_simp hp prog_eq
    simp only [h0, ↓reduceIte]
    refine h.wr k _ _ ck_587_588 rk_587_588 hp rfl (fun _ _ => rfl) (by frame_l) rfl (by simp)
      (by simp) (fun c _ => h.cpu c) ?_
      (h.life.same k _ _ rfl rfl rfl rfl (by simp [useL, inUse, hp])
        (by simp [retP, upd_apply, h0]))
    obs
    refine ⟨fun _ e => ?_, trivial⟩
    exact absurd (by simpa [upd_apply] using e) h0

theorem step_588 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 588) :
    Inv (step prog s k v) := by
  kf hp
  step_simp hp prog_eq
  split <;> rename_i hc
  · have he : (s.cpu k).l "rg" = (s.cpu k).l "rp" := by simpa using hc
    refine h.loc' k _ ck_588_589 rk_588_589 hp rfl (by frame_l) rfl
      (by simp [useL, inUse, hp]) (fun _ => ⟨Or.inl ⟨hp, he⟩, rfl⟩) ?_
    obs
    exact ⟨fun _ => f_retA he, trivial⟩
  · loc_k hp ck_588_597 rk_588_597 lk_588_597

/-- A dead lock's class word written: no CPU's clause reads it, the
lock being nobody's. -/
theorem cls_frame (h : Inv s) (k : Fin n) (hv : Nat) (hr : retP (s.cpu k))
    (hpc : (s.cpu k).pc ≠ 595) (c : Fin n) :
    CpuOK (s.g.set "cls" ((s.cpu k).l "rl") hv) (s.cpu c) := by
  obtain ⟨d1, d2, _⟩ := h.life.dead _ (retP.odd h hr)
  refine (h.cpu c).frameG (fun y => by simp [Store.set_def]) (fun y _ => by simp [Store.set_def])
    (by simp [Store.set_def]) (fun _ => by simp [Store.set_def]) (by simp [Store.set_def])
    (fun τ => by simpa [Store.set_def] using (h.cpu c).onB τ) (fun y hy => ?_) (fun hu => ?_)
    (fun _ => by simp [Store.set_def]) (fun _ _ => by simp [Store.set_def])
    (fun _ => by simp [Store.set_def]) (fun hp' => ?_) (fun _ => by simp [Store.set_def])
    (fun _ => by simp [Store.set_def])
  · have : y ≠ (s.cpu k).l "rl" := fun e => by rw [e, d2] at hy; omega
    simp [Store.set_def, this]
  · have : (s.cpu c).l "l" ≠ (s.cpu k).l "rl" := fun e => by
      have := cpuSum_zero d1 c
      simp [useL, hu, e] at this
    simp [Store.set_def, this]
  · have hck : c ≠ k := fun e => by subst e; exact hpc hp'
    have := h.life.one c k hck (Or.inr (by omega)) hr
    simp [Store.set_def, this]

set_option hygiene false in
/-- The retirer's two writes of the class word. -/
macro "cls_k " hp:ident ck:ident rk:ident lk:ident : tactic => `(tactic| (
  kf $hp
  have hr : retP (s.cpu k) := Or.inr (by rw [$hp:ident]; decide)
  have hd := retP.odd h hr
  have fr := fun hv => cls_frame h k hv hr (by rw [$hp:ident]; decide)
  obtain ⟨u1, u2⟩ := lifeOK_sound (c := s.cpu k)
    (c' := { pc := (s.cpu k).pc + 1, id := (s.cpu k).id,
             l := upd (s.cpu k).l "_" (s.g "cls" ((s.cpu k).l "rl")) })
    (x := some "_") (by frame_l) rfl (by rw [$hp:ident]; exact $lk)
  step_simp $hp prog_eq
  rw [$hp:ident] at u1 u2
  refine h.wr k _ _ $ck $rk $hp rfl (by frame_g) (by frame_l) rfl (by simp) (by simp)
    (fun c _ => fr _ c) ?_
    (h.life.keep k _ _ (by funext x; simp [Store.set_def]) (by funext x; simp [Store.set_def])
      (fun y => by simp [Store.set_def]) (fun y hy => ?_) u1 u2)
  · obs
    have a := fr ((s.cpu k).l "hv") k
    first
    | refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_, trivial⟩
    | refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, trivial⟩
    · simpa [upd_apply] using a.tcK (by omega)
    · simpa [upd_apply] using a.ownsA (by omega)
    · simpa [upd_apply] using a.stackA (by omega)
    all_goals (simpa [Store.set_def, upd_apply] using f_hvB)
  · have : y ≠ (s.cpu k).l "rl" := fun e => by rw [e] at hy; omega
    simp [Store.set_def, this]))

theorem step_590 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 590) :
    Inv (step prog s k v) := by
  cls_k hp ck_590_591 rk_590_591 lk_590_591

theorem step_594 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 594) :
    Inv (step prog s k v) := by
  cls_k hp ck_594_595 rk_594_595 lk_594_595

/-- The publication: the index is a live lock of the class chosen. -/
theorem step_595 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 595) :
    Inv (step prog s k v) := by
  kf hp
  have hr : retP (s.cpu k) := Or.inr (by rw [hp]; decide)
  obtain ⟨hd, hrp⟩ := f_retB
  have hoth : ∀ c : Fin n, c ≠ k → retP (s.cpu c) → (s.cpu c).l "rl" ≠ (s.cpu k).l "rl" :=
    fun c hck hrc => h.life.one c k hck hrc hr
  step_simp hp prog_eq
  refine h.wr k _ _ ck_595_596 rk_595_596 hp rfl (by frame_g) (by frame_l) rfl (by simp)
    (by simp)
    (fun c hck => (h.cpu c).frameG (fun y => by simp [Store.set_def])
      (fun y _ => by simp [Store.set_def]) (by simp [Store.set_def])
      (fun _ => by simp [Store.set_def]) (by simp [Store.set_def])
      (fun τ => by simpa [Store.set_def] using (h.cpu c).onB τ)
      (fun y _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
      (fun _ => by simp [Store.set_def])
      (fun hp' e => by simp [Store.set_def, hoth c hck (Or.inl ⟨hp', e⟩)])
      (fun hp' => by simp [Store.set_def, hoth c hck (Or.inr hp')])
      (fun _ => by simp [Store.set_def]) (fun _ => by simp [Store.set_def])
      (fun _ => by simp [Store.set_def])) trivial
    (h.life.publish k _ _ _ hd hrp f_retC (by simp [useL, inUse, hp]) (by simp [retP]))


/-! ### The count and the chain named in a thread's record -/

set_option hygiene false in
/-- A count of enrolments: another CPU's clause reads of it only
that it has not gone back. -/
macro "ep_k " hp:ident ck:ident rk:ident lk:ident : tactic => `(tactic| (
  step_simp $hp prog_eq
  exact h.wrK k _ _ $ck $rk $lk $hp rfl (by frame_g) (by frame_l) rfl (by simp) (by simp)
    (fun c _ => (h.cpu c).frameEp _) trivial))

theorem step_35 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 35) :
    Inv (step prog s k v) := by
  ep_k hp ck_35_36 rk_35_36 lk_35_36

theorem step_57 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 57) :
    Inv (step prog s k v) := by
  ep_k hp ck_57_58 rk_57_58 lk_57_58

theorem step_283 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 283) :
    Inv (step prog s k v) := by
  ep_k hp ck_283_284 rk_283_284 lk_283_284

/-- A thread's index is no other CPU's thread's. -/
theorem id_ne (h : Inv s) {c k : Fin n} (hck : c ≠ k) :
    (s.cpu k).id + 1 ≠ (s.cpu c).id + 1 := by
  rw [h.ids c, h.ids k]; exact fun e => hck (Fin.ext (by omega))

/-- P2's store: the chain of the thread's own lock, in its own
record. -/
theorem step_37 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 37) :
    Inv (step prog s k v) := by
  kf hp
  step_simp hp prog_eq
  refine h.wrK k _ _ ck_37_38 rk_37_38 lk_37_38 hp rfl (by frame_g) (by frame_l) rfl (by simp)
    (by simp) (fun c hck => (h.cpu c).frameTch _ _ (by rw [f_csId]; exact id_ne h hck)) ?_
  obs
  refine ⟨fun _ => ?_, trivial⟩
  simp [Store.set_def, f_csId, f_kcL]

theorem step_285 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 285) :
    Inv (step prog s k v) := by
  kf hp
  step_simp hp prog_eq
  exact h.wrK k _ _ ck_285_286 rk_285_286 lk_285_286 hp rfl (by frame_g) (by frame_l) rfl
    (by simp) (by simp)
    (fun c hck => (h.cpu c).frameTch _ _ (by rw [f_csId]; exact id_ne h hck)) trivial

/-- The recycle's reset of the record's `tchain`: the record is the
CPU's own thread's. -/
theorem step_573 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 573) :
    Inv (step prog s k v) := by
  kf hp
  step_simp hp prog_eq
  exact h.wrK k _ _ ck_573_574 rk_573_574 lk_573_574 hp rfl (by frame_g) (by frame_l) rfl
    (by simp) (by simp)
    (fun c hck => (h.cpu c).frameTch _ _ (by rw [f_selfOff]; exact id_ne h hck)) trivial

theorem step_176 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 176) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq
  loc_k hp ck_176_177 rk_176_177 lk_176_177
  simp [upd_apply]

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
  life := {
    putsE := fun y => by simp [init]
    cnt := fun y _ => by
      have h0 : cpuSum (init n).cpu (fun c => (useL c).count y) = 0 :=
        cpuSum_eq_zero (fun c => by simp [useL, inUse, init])
      rw [h0]; simp [init]
    dead := fun y hy => by simp [init] at hy
    one := fun c _ _ h => by simp [retP, init] at h
    clsB := fun y _ => by simp [init, NCLASS] }

/-! ### The losing release's walk: the walk's cases at its second copy -/

theorem step_318 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 318) :
    Inv (step prog s k v) := by
  kf hp
  step_simp hp prog_eq
  loc_k hp ck_318_319 rk_318_319 lk_318_319
  exact ⟨fun _ => by
    have a := f_relL; have b := f_topB; simp [upd_apply]; omega, trivial⟩

theorem step_319 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 319) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq
  obtain ⟨u1, u2⟩ := lifeOK_sound (c := s.cpu k)
    (c' := { pc := 319 + 1, id := (s.cpu k).id, l := upd (s.cpu k).l "ch" 0 })
    (x := some "ch") (by frame_l) rfl (by rw [hp]; exact lk_319_320)
  refine h.mk' k _ _ rfl
    (CpuOK.carry ck_319_320 (h.cpu k) hp rfl (fun _ _ => rfl) (by frame_l) rfl
      (by obs; simp [upd_apply]))
    (fun c _ => h.cpu c)
    (h.chains.keep k _ _ (fun b => ⟨rfl, rfl⟩) (fun b hb => ?_) (by rp0) (by rp0))
    (h.life.same k _ _ rfl rfl rfl rfl u1 u2)
  simp [Holds, outerP, relP, hopNewP, hopOldP, upd_apply] at hb
  exact Or.inl ⟨Or.inr (by rw [hp]; decide), hb⟩

theorem step_326 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 326) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq
  split <;> rename_i hc
  · loc_k hp ck_326_327 rk_326_327 lk_326_327
    exact ⟨fun _ => by simpa using hc, trivial⟩
  · loc_k hp ck_326_330 rk_326_330 lk_326_330

theorem step_327 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 327) :
    Inv (step prog s k v) := by
  kf hp
  serve_k hp ck_327_328 "ch"
  · exact Or.inr (Or.inr ⟨by rw [hp]; decide, f_chNz, rfl⟩)
  · intro x hx
    simp [Holds, outerP, relP, hopNewP, hopOldP, upd_apply] at hx
    exact ⟨Or.inl ⟨Or.inr (by rw [hp]; decide), hx⟩, by
      rw [hx]; have := f_chAbove f_chNz; omega⟩

theorem step_331 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 331) :
    Inv (step prog s k v) :=
  ((h.cpu k).dead (Or.inr (Or.inr (Or.inr (Or.inl hp))))).elim

theorem step_337 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 337) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq
  split <;> rename_i hc
  · loc_k hp ck_337_338 rk_337_338 lk_337_338
    exact ⟨fun _ => of_decide_eq_true hc, trivial⟩
  · loc_k hp ck_337_345 rk_337_345 lk_337_345

theorem step_395 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 395) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq
  loc_k hp ck_395_396 rk_395_396 lk_395_396
  simp [upd_apply]

theorem step_396 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 396) :
    Inv (step prog s k v) := by
  kf hp
  step_simp hp prog_eq
  loc_k hp ck_396_397 rk_396_397 lk_396_397
  refine ⟨fun _ => ?_, trivial⟩
  simpa [upd_apply] using f_onB _

theorem step_397 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 397) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq
  split <;> rename_i hc
  · loc_k hp ck_397_398 rk_397_398 lk_397_398
    exact ⟨fun _ => by simpa using hc, trivial⟩
  · loc_k hp ck_397_401 rk_397_401 lk_397_401

theorem step_398 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 398) :
    Inv (step prog s k v) := by
  kf hp
  serve_k hp ck_398_399 "ch"
  · exact Or.inr (Or.inr ⟨by rw [hp]; decide, f_chNz, rfl⟩)
  · intro x hx
    simp [Holds, outerP, relP, hopNewP, hopOldP, upd_apply] at hx
    exact ⟨Or.inl ⟨Or.inr (by rw [hp]; decide), hx⟩, by
      rw [hx]; have := f_chAbove f_chNz; omega⟩

theorem step_401 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 401) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq
  split <;> rename_i hc
  · loc_k hp ck_401_402 rk_401_402 lk_401_402
  · loc_k hp ck_401_404 rk_401_404 lk_401_404
    exact ⟨fun _ => by simpa using hc, trivial⟩

theorem step_405 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 405) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq
  loc_k hp ck_405_406 rk_405_406 lk_405_406
  simp [upd_apply]

theorem step_406 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 406) :
    Inv (step prog s k v) := by
  kf hp
  step_simp hp prog_eq
  loc_k hp ck_406_407 rk_406_407 lk_406_407
  simp [upd_apply, f_kcL, f_ocK]

theorem step_407 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 407) :
    Inv (step prog s k v) := by
  kf hp
  step_simp hp prog_eq
  split <;> rename_i hc
  · loc_k hp ck_407_408 rk_407_408 lk_407_408
    refine ⟨fun _ => ?_, trivial⟩
    simp only [Bool.and_eq_true] at hc
    have c1' := of_decide_eq_true hc.1
    have c2' := of_decide_eq_true hc.2
    simp only [NCLASS]
    omega
  · loc_k hp ck_407_410 rk_407_410 lk_407_410

theorem step_408 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 408) :
    Inv (step prog s k v) := by
  kf hp
  step_simp hp prog_eq
  loc_k hp ck_408_409 rk_408_409 lk_408_409
  refine ⟨fun _ _ => ?_, fun _ _ => ?_, trivial⟩
  · simpa [upd_apply] using f_scAbove
  · simp [upd_apply]

theorem step_410 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 410) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq
  loc_k hp ck_410_411 rk_410_411 lk_410_411
  simp [upd_apply]

theorem step_411 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 411) :
    Inv (step prog s k v) := by
  step_simp hp prog_eq
  split <;> rename_i hc
  · loc_k hp ck_411_412 rk_411_412 lk_411_412
  · loc_k hp ck_411_414 rk_411_414 lk_411_414
    exact ⟨fun _ => by simpa using hc, trivial⟩

theorem step_413 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 413) :
    Inv (step prog s k v) :=
  ((h.cpu k).dead (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))).elim

theorem step_415 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 415) :
    Inv (step prog s k v) := by
  draw_k hp ck_415_416 "ch"

theorem step_416 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 416) :
    Inv (step prog s k v) := by
  sv_k hp ck_416_417

theorem step_417 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 417) :
    Inv (step prog s k v) := by
  have hwc : wch (s.cpu k) = (s.cpu k).l "ch" := by
    simp [wch, hopP, hp]
  have hout : Holds (s.cpu k) ((s.cpu k).l "oc") := Or.inl ⟨Or.inr (by rw [hp]; decide), rfl⟩
  step_simp hp prog_eq
  split <;> rename_i hc
  · loc_k hp ck_417_418 rk_417_418 lk_417_418
  · have hsv : (s.cpu k).l "sv" = (s.cpu k).l "tk" := by simpa using hc
    refine h.mk' k _ _ rfl
      (CpuOK.carry ck_417_421 (h.cpu k) hp rfl (fun _ _ => rfl) (by frame_l) rfl trivial)
      (fun c _ => h.cpu c)
      (h.chains.enter k _ (by rp hp) (by rp hp) hsv (by rp0) (by rp0)
        (fun x hx => ?_))
      (h.life.same k _ _ rfl rfl rfl rfl (by simp [useL, inUse, hp]) (by simp [retP]))
    simp [Holds, outerP, relP, hopNewP, hopOldP] at hx
    rcases hx with hx | hx
    · exact Or.inl (hx ▸ hout)
    · exact Or.inr (hx.trans hwc.symm)

theorem step_419 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 419) :
    Inv (step prog s k v) := by
  sv_k hp ck_419_420

theorem step_424 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 424) :
    Inv (step prog s k v) := by
  kf hp
  serve_k hp ck_424_425 "ch"
  · exact Or.inr (Or.inl ⟨by rw [hp]; decide, rfl⟩)
  · intro x hx
    simp [Holds, outerP, relP, hopNewP, hopOldP, upd_apply] at hx
    exact ⟨Or.inl ⟨Or.inr (by rw [hp]; decide), hx⟩, by
      rw [hx]; have := f_chAbove f_chPos; omega⟩

theorem step_427 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 427) :
    Inv (step prog s k v) :=
  ((h.cpu k).dead (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp)))))).elim

theorem step_431 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 431) :
    Inv (step prog s k v) := by
  kf hp
  serve_k hp ck_431_432 "ch"
  · exact Or.inr (Or.inl ⟨by rw [hp]; decide, rfl⟩)
  · intro x hx
    simp [Holds, outerP, relP, hopNewP, hopOldP, upd_apply] at hx
    exact ⟨Or.inl ⟨Or.inr (by rw [hp]; decide), hx⟩, by
      rw [hx]; have := f_chAbove f_chPos; omega⟩

theorem step_458 (h : Inv s) (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 458) :
    Inv (step prog s k v) := by
  kf hp
  step_simp hp prog_eq
  obtain ⟨u1, u2⟩ := lifeOK_sound (c := s.cpu k)
    (c' := { pc := 458 + 1, id := (s.cpu k).id, l := upd (s.cpu k).l "x" ((s.cpu k).l "l2") })
    (x := some "x") (by frame_l) rfl (by rw [hp]; exact lk_458_459)
  refine h.mk' k _ _ rfl
    (CpuOK.carry ck_458_459 (h.cpu k) hp rfl (fun _ _ => rfl) (by frame_l) rfl
      (by obs; exact ⟨fun _ => by simp only [upd_same]; omega, trivial⟩))
    (fun c _ => h.cpu c)
    (h.chains.keep k _ _ (fun b => ⟨rfl, rfl⟩) (fun b hb => ?_) (by rp0) (by rp0))
    (h.life.same k _ _ rfl rfl rfl rfl u1 u2)
  simp [Holds, outerP, relP, hopNewP, hopOldP, upd_apply] at hb
  rcases hb with hb | hb
  · exact Or.inl ⟨Or.inr (by rw [hp]; decide), hb⟩
  · exact Or.inr (Or.inl ⟨by rw [hp]; decide, hb.2⟩)

theorem named_step (h : Inv s) (k : Fin n) (v : Nat)
    (hx : namedPcs.contains (s.cpu k).pc = true) : Inv (step prog s k v) := by
  simp only [namedPcs, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
    beq_iff_eq] at hx
  rcases hx with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
    hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
    hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
    hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
    hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
    hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
    hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
    hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
    hp | hp | hp | hp | hp | hp | hp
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
  · exact step_16 h k v hp
  · exact step_19 h k v hp
  · exact step_34 h k v hp
  · exact step_35 h k v hp
  · exact step_36 h k v hp
  · exact step_37 h k v hp
  · exact step_38 h k v hp
  · exact step_39 h k v hp
  · exact step_41 h k v hp
  · exact step_42 h k v hp
  · exact step_43 h k v hp
  · exact step_45 h k v hp
  · exact step_47 h k v hp
  · exact step_50 h k v hp
  · exact step_55 h k v hp
  · exact step_56 h k v hp
  · exact step_57 h k v hp
  · exact step_68 h k v hp
  · exact step_70 h k v hp
  · exact step_74 h k v hp
  · exact step_79 h k v hp
  · exact step_80 h k v hp
  · exact step_99 h k v hp
  · exact step_100 h k v hp
  · exact step_107 h k v hp
  · exact step_108 h k v hp
  · exact step_112 h k v hp
  · exact step_118 h k v hp
  · exact step_121 h k v hp
  · exact step_176 h k v hp
  · exact step_177 h k v hp
  · exact step_178 h k v hp
  · exact step_179 h k v hp
  · exact step_182 h k v hp
  · exact step_186 h k v hp
  · exact step_187 h k v hp
  · exact step_188 h k v hp
  · exact step_189 h k v hp
  · exact step_191 h k v hp
  · exact step_192 h k v hp
  · exact step_194 h k v hp
  · exact step_196 h k v hp
  · exact step_197 h k v hp
  · exact step_198 h k v hp
  · exact step_200 h k v hp
  · exact step_205 h k v hp
  · exact step_208 h k v hp
  · exact step_212 h k v hp
  · exact step_239 h k v hp
  · exact step_241 h k v hp
  · exact step_242 h k v hp
  · exact step_245 h k v hp
  · exact step_254 h k v hp
  · exact step_255 h k v hp
  · exact step_259 h k v hp
  · exact step_260 h k v hp
  · exact step_261 h k v hp
  · exact step_263 h k v hp
  · exact step_267 h k v hp
  · exact step_269 h k v hp
  · exact step_270 h k v hp
  · exact step_271 h k v hp
  · exact step_282 h k v hp
  · exact step_283 h k v hp
  · exact step_284 h k v hp
  · exact step_285 h k v hp
  · exact step_286 h k v hp
  · exact step_287 h k v hp
  · exact step_289 h k v hp
  · exact step_290 h k v hp
  · exact step_291 h k v hp
  · exact step_293 h k v hp
  · exact step_295 h k v hp
  · exact step_318 h k v hp
  · exact step_319 h k v hp
  · exact step_326 h k v hp
  · exact step_327 h k v hp
  · exact step_331 h k v hp
  · exact step_337 h k v hp
  · exact step_395 h k v hp
  · exact step_396 h k v hp
  · exact step_397 h k v hp
  · exact step_398 h k v hp
  · exact step_401 h k v hp
  · exact step_405 h k v hp
  · exact step_406 h k v hp
  · exact step_407 h k v hp
  · exact step_408 h k v hp
  · exact step_410 h k v hp
  · exact step_411 h k v hp
  · exact step_413 h k v hp
  · exact step_415 h k v hp
  · exact step_416 h k v hp
  · exact step_417 h k v hp
  · exact step_419 h k v hp
  · exact step_424 h k v hp
  · exact step_427 h k v hp
  · exact step_431 h k v hp
  · exact step_458 h k v hp
  · exact step_484 h k v hp
  · exact step_553 h k v hp
  · exact step_555 h k v hp
  · exact step_557 h k v hp
  · exact step_558 h k v hp
  · exact step_559 h k v hp
  · exact step_560 h k v hp
  · exact step_561 h k v hp
  · exact step_562 h k v hp
  · exact step_563 h k v hp
  · exact step_566 h k v hp
  · exact step_572 h k v hp
  · exact step_573 h k v hp
  · exact step_580 h k v hp
  · exact step_581 h k v hp
  · exact step_584 h k v hp
  · exact step_585 h k v hp
  · exact step_586 h k v hp
  · exact step_587 h k v hp
  · exact step_588 h k v hp
  · exact step_590 h k v hp
  · exact step_592 h k v hp
  · exact step_593 h k v hp
  · exact step_594 h k v hp
  · exact step_595 h k v hp

/-- **The invariant across a step.** -/
theorem inv_step (h : Inv s) (k : Fin n) (v : Nat) : Inv (step prog s k v) := by
  by_cases hN : (s.cpu k).pc < 598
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

/-- **Mutual exclusion**, of the lock among locks that die and
records recycled: no two threads have one lock in hand. -/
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

/-- **The owner word and the stack**, by class. -/
theorem owner_on_stack (h : Reach prog (init n) s) : OwnerOnStack s := by
  intro c y hy hne
  have hc := (inv_reach h).cpu c
  rw [← (inv_reach h).ids c] at hy ⊢
  refine ⟨?_, fun hnl hb => ?_⟩
  · by_cases hpu : pushP (s.cpu c).pc
    · rcases hc.ownsB hpu y hy with a | a
      · by_cases h23 : (s.cpu c).pc = 255
        · by_cases h0 : (s.cpu c).l "old" = 0
          · exact Or.inl ⟨Or.inl ⟨h23, h0⟩, a⟩
          · exact Or.inr (hc.ownsC h23 h0 y hy)
        · exact Or.inl ⟨Or.inr (by unfold pushP at hpu; omega), a⟩
      · exact Or.inr a
    · exact Or.inr (hc.ownsA (by unfold pushP at hpu; omega) y hy)
  · by_cases hpu : pushP (s.cpu c).pc
    · exact (hc.stackB hpu y hy (fun e => hnl ⟨hpu, e⟩)).2.1 hb
    · exact (hc.stackA (by unfold pushP at hpu; omega) y hy).2.1 hb

/-- **One holder to a chain.** -/
theorem chain_exclusive (h : Reach prog (init n) s) : ChainExclusive s :=
  (inv_reach h).chains.one

/-- A hop's chain held is above the walker's own. -/
theorem hop_above (h : Inv s) (c : Fin n)
    (hp : hopNewP (s.cpu c).pc ∨ (hopOldP (s.cpu c).pc ∧ (s.cpu c).l "ch" ≠ 0)) :
    (s.cpu c).l "oc" < (s.cpu c).l "ch" ∧ (s.cpu c).l "ch" ≤ NCLASS := by
  rcases hp with hp | ⟨hp, h0⟩
  · exact (h.cpu c).chAbove (by unfold hopNewP at hp; omega)
      ((h.cpu c).chPos (by unfold hopNewP at hp; omega))
  · exact (h.cpu c).chAbove (by unfold hopOldP at hp; omega) h0

/-- **Two chains at most**, one of them the CPU's own lock's and the
other above it. -/
theorem two_chains (h : Reach prog (init n) s) : TwoChains s := by
  intro c b b' hb hb' hne
  have hI := inv_reach h
  have key : ∀ {x y : Nat}, Holds (s.cpu c) x → Holds (s.cpu c) y → x ≠ y →
      (outerP (s.cpu c).pc ∨ (318 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 459)) ∧
      ((x = (s.cpu c).l "oc" ∧ y = (s.cpu c).l "ch") ∨
       (y = (s.cpu c).l "oc" ∧ x = (s.cpu c).l "ch")) ∧
      (s.cpu c).l "oc" < (s.cpu c).l "ch" := by
    intro x y hx hy hxy
    rcases hx with ⟨hp1, e1⟩ | ⟨hp1, e1⟩ | ⟨hp1, z1, e1⟩ <;>
      rcases hy with ⟨hp2, e2⟩ | ⟨hp2, e2⟩ | ⟨hp2, z2, e2⟩
    · exact absurd (e1.trans e2.symm) hxy
    · exact ⟨by unfold hopNewP at hp2; unfold outerP relP at *; omega, Or.inl ⟨e1, e2⟩,
        (hop_above hI c (Or.inl hp2)).1⟩
    · exact ⟨by unfold hopOldP at hp2; unfold outerP relP at *; omega, Or.inl ⟨e1, e2⟩,
        (hop_above hI c (Or.inr ⟨hp2, z2⟩)).1⟩
    · exact ⟨by unfold hopNewP at hp1; unfold outerP relP at *; omega, Or.inr ⟨e2, e1⟩,
        (hop_above hI c (Or.inl hp1)).1⟩
    · exact absurd (e1.trans e2.symm) hxy
    · exact absurd (e1.trans e2.symm) hxy
    · exact ⟨by unfold hopOldP at hp1; unfold outerP relP at *; omega, Or.inr ⟨e2, e1⟩,
        (hop_above hI c (Or.inr ⟨hp1, z1⟩)).1⟩
    · exact absurd (e1.trans e2.symm) hxy
    · exact absurd (e1.trans e2.symm) hxy
  obtain ⟨ho, hl, hlt⟩ := key hb hb' hne
  refine ⟨ho, ?_, fun b'' hb'' => ?_⟩
  · rcases hl with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · exact Or.inl ⟨a1, by omega⟩
    · exact Or.inr ⟨a1, by omega⟩
  · have e : b'' = (s.cpu c).l "oc" ∨ b'' = (s.cpu c).l "ch" := by
      rcases hb'' with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, _, e⟩
      · exact Or.inl e
      · exact Or.inr e
      · exact Or.inr e
    rcases hl with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases e with e | e
    · exact Or.inl (e.trans a1.symm)
    · exact Or.inr (e.trans a2.symm)
    · exact Or.inr (e.trans a1.symm)
    · exact Or.inl (e.trans a2.symm)

/-- **The flag under the chain.** -/
theorem flag_under_chain (h : Reach prog (init n) s) : FlagUnderChain s :=
  fun c hp => ((inv_reach h).cpu c).flagOuter hp

/-- **No CPU is served a chain it holds.** -/
theorem no_self_wait (h : Reach prog (init n) s) : NoSelfWait s :=
  fun c hw hh => (inv_reach h).chains.tkNot c c _ hh hw rfl

/-- **The lock order**, whatever a thread's record said: a ticket is
drawn and waited on only for a chain above every chain held. The
walk asks for a hop's chain holding its own lock's and no other
(the hop before is let go first), and P3 answers only above that. -/
theorem lock_order (h : Reach prog (init n) s) : LockOrder s := by
  intro c b ha hb
  have hI := inv_reach h
  have hc := hI.cpu c
  unfold askP waitP at ha
  rcases hb with ⟨hp, e⟩ | ⟨hp, e⟩ | ⟨hp, _, e⟩
  · have hp' : (196 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 201) ∨
        (415 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 420) := by
      unfold outerP relP at hp; omega
    have hw : wch (s.cpu c) = (s.cpu c).l "ch" := by
      have hh2 : hopP (s.cpu c).pc := by unfold hopP; omega
      simp [wch, hh2]
    rw [hw, e]
    exact (hc.chAbove (by omega) (hc.chPos (by omega))).1
  · exact absurd hp (by unfold hopNewP; omega)
  · exact absurd hp (by unfold hopOldP; omega)

/-- **A chain asked for is a chain**: the class's of a live lock, or
what P3 answered. -/
theorem chain_asked (h : Reach prog (init n) s) : ChainAsked s := by
  intro c ha
  have hI := inv_reach h
  have hc := hI.cpu c
  unfold askP waitP at ha
  by_cases hh : (196 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 201) ∨
      (415 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 420)
  · have hw : wch (s.cpu c) = (s.cpu c).l "ch" := by
      have hh2 : hopP (s.cpu c).pc := by unfold hopP; omega
      simp [wch, hh2]
    rw [hw]
    have a := hc.chPos (by omega)
    exact ⟨by omega, (hc.chAbove (by omega) a).2⟩
  · have hw : wch (s.cpu c) = (s.cpu c).l "b" := by
      have hh2 : ¬ hopP (s.cpu c).pc := by unfold hopP; omega
      simp [wch, hh2]
    have hu : inUse (s.cpu c) := by unfold inUse; omega
    have hal := hI.life.useAlive c hu
    have hk := hI.life.clsB _ hal
    rw [hw, hc.chB (by omega), hc.ocK (by omega)]
    exact ⟨by omega, by unfold NCLASS at hk ⊢; omega⟩

/-- **A lock in use is alive.** -/
theorem used_alive (h : Reach prog (init n) s) : UsedAlive s :=
  ⟨fun c hu => (inv_reach h).life.useAlive c hu, fun _ ho => (inv_reach h).life.ownAlive ho⟩

/-- **A release reads a live lock.** After it has cleared the owner
word a release reads the lock's flag and, on its slow path, its
class, its record and its turnstile, and writes the flag: the lock
is alive throughout, because the releaser holds the reference its
caller took before the acquire and gives back after the release
returns. That discipline of the callers is the test's, and is what
an audit of the kernel's callers has to discharge: every object
that embeds an adaptive lock is referenced by the thread from
before adaptive_acquire of the lock until adaptive_release of it
has returned. -/
theorem release_reads_alive (h : Reach prog (init n) s) (c : Fin n)
    (hp : 272 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 557) :
    s.g "gets" ((s.cpu c).l "l") % 2 = 0 :=
  (inv_reach h).life.useAlive c (by unfold inUse; omega)

/-- **A retirer's lock is nobody's.** -/
theorem retired_unused (h : Reach prog (init n) s) : RetiredUnused s := by
  intro c hr
  have hI := inv_reach h
  obtain ⟨d1, d2, _⟩ := hI.life.dead _ (retP.odd hI hr)
  refine ⟨d2, fun c' ⟨hu, e⟩ => ?_⟩
  have := cpuSum_zero d1 c'
  simp [useL, hu, e] at this

/-- **The class word is read of a live lock** where it is read by
the lock's name: the garbage a retirer leaves in a dead lock's class
is not read there. -/
theorem class_read_alive (h : Reach prog (init n) s) : ClassReadAlive s := by
  intro c
  have hI := inv_reach h
  refine ⟨fun hp => hI.life.useAlive c (by unfold inUse; omega), fun hp => ?_⟩
  have hc := hI.cpu c
  have ho := (hc.nbOwn (by omega)).2.1 (hc.nbPos (Or.inl hp))
  exact hI.life.ownAlive (by rw [ho]; omega)

/-- **A thread's record names its lock's chain** from P2's store to
the end of its sleep. -/
theorem own_chain_named (h : Reach prog (init n) s) : OwnChainNamed s := by
  intro c hp
  rw [← (inv_reach h).ids c]
  exact ((inv_reach h).cpu c).tchK hp

/-- **The count a walker read has not gone back.** -/
theorem count_not_back (h : Reach prog (init n) s) : CountNotBack s :=
  fun c hp => ((inv_reach h).cpu c).e0le hp

set_option maxRecDepth 100000 in
/-- Every instruction but P2's count (35, 283) and the block's (57)
leaves every `ep` word alone. -/
theorem epTbl : allPcs progL.1 598 (fun p => p == 35 || p == 57 || p == 283)
    (fun _ ins => ins.keepsW "ep") = true := by
  decide +kernel

/-- **The enrolment count is kept**: no step of any CPU lowers any
thread's count, from any state. A recycle writes no `ep` word, so a
record's count goes on across its lives, and a walker's two equal
readings of it have no enrolment of the record between them, by the
thread it first read or by a later one. (The simulator's `zero` is
the recycle that zeroes it; this is the theorem it breaks.) -/
theorem count_kept (s : Sys n) (k : Fin n) (v t : Nat) :
    s.g "ep" t ≤ (step prog s k v).g "ep" t := by
  by_cases hN : (s.cpu k).pc < 598
  · cases hx : ((s.cpu k).pc == 35 || (s.cpu k).pc == 57 || (s.cpu k).pc == 283) with
    | false =>
      obtain ⟨ins, hi, ho⟩ := allPcs_get epTbl hN hx
      rw [← progL.2] at hi
      rw [step_keepsW (w := "ep") (fun ins' hi' => by rw [hi] at hi'; cases hi'; exact ho) t]
      exact Nat.le_refl _
    | true =>
      have hx' : (s.cpu k).pc = 35 ∨ (s.cpu k).pc = 57 ∨ (s.cpu k).pc = 283 := by
        simpa [Bool.or_eq_true, beq_iff_eq, or_assoc] using hx
      rcases hx' with hp | hp | hp
      · step_simp hp prog_eq
        simp only [Store.set_def]
        split
        · rename_i e; rw [e.2]; omega
        · exact Nat.le_refl _
      · step_simp hp prog_eq
        simp only [Store.set_def]
        split
        · rename_i e; rw [e.2]; omega
        · exact Nat.le_refl _
      · step_simp hp prog_eq
        simp only [Store.set_def]
        split
        · rename_i e; rw [e.2]; omega
        · exact Nat.le_refl _
  · rw [step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)]
    exact Nat.le_refl _

/-! The words the invariant reads are written by read-modify-writes
alone, `tchain` apart (P2's store, by a thread that holds no chain,
between two locked adds): `owner`, `below`, `current`, `lk_owner`,
`lk_next`, `cls`, `gets`, `puts` and `ep` are not among
gatelock2.lean's `plainWords`. The theorems are of the SC semantics; x86-TSO for this program is owed
with the queue's (PLAN.md, "G8t"). -/

/-- info: 'Concurrency.GateLock2.mutual_exclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mutual_exclusion

/-- info: 'Concurrency.GateLock2.chain_exclusive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms chain_exclusive

/-- info: 'Concurrency.GateLock2.two_chains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms two_chains

/-- info: 'Concurrency.GateLock2.lock_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lock_order

/-- info: 'Concurrency.GateLock2.owner_on_stack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms owner_on_stack

/-- info: 'Concurrency.GateLock2.flag_under_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms flag_under_chain

/-- info: 'Concurrency.GateLock2.retired_unused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms retired_unused

/-- info: 'Concurrency.GateLock2.class_read_alive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms class_read_alive

/-- info: 'Concurrency.GateLock2.count_kept' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms count_kept

/-- info: 'Concurrency.GateLock2.own_chain_named' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms own_chain_named

end Concurrency.GateLock2
