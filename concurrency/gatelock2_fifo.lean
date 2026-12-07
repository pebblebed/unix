-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.gatelock2_sleep
import concurrency.lendlock_place

/-!
# concurrency/gatelock2_fifo.lean

The order of the queue by level, of concurrency/gatelock2.lean's
listing, on every state and trace reached on at most
`MAX_CPUS = 8` CPUs under SC. This is concurrency/gatelock_fifo.lean
at this listing's pcs. What differs: a thread is unlinked and
linked by either walk's mover (`unlinkM`, `linkM`), the enroller's
or the losing release's, and gatelock_fifo.lean's `arrives` is
`linksAt` here, the name `arrives` being gatelock2_ws.lean's, which
leaves out a walk's link of the very thread whose place is counted.

* `pop_first`: the wake's head store takes the first waiter.
* `place_step`: what one step does to a sleeper's place
  (`Turnstile2.Verdict`).
* `wake_order`: while on level `q`, pops of lock `l` are at most
  `p + better + 1 + a`.
* `wake_order_level`: pops of level `q` alone are at most `p + 1`.
* `leaves_by`: a thread leaves level `q` only by a pop finding it
  first or by its own move.
* `enrol_last`, `move_last`: links append at the tail.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Concurrency.GateLock2
open Model
open Concurrency.LendLock2 (NLOCKS NPRIO NCLASS BLOCKED RUNNING RUNNABLE)
open Concurrency.Turnstile2 (level waiters Placed better Verdict)

variable {n : Nat} {s : Sys n} {s2 : Sys (n + n)}

/-! ## The lists are the memory's -/

open Classical in
theorem level_congr {m m' : Nat} {t : Sys m} {t' : Sys m'} (h1 : t'.g "head" = t.g "head")
    (h2 : t'.g "tnext" = t.g "tnext") (i : Nat) : level t' i = level t i := by
  have e : Concurrency.Turnstile2.Nxt t'.g = Concurrency.Turnstile2.Nxt t.g := by
    funext a b; simp only [Concurrency.Turnstile2.Nxt, h2]
  have key : ∀ (R R' : Nat → Nat → Prop) (a a' : Nat), R' = R → a' = a →
      (if h : ∃ L, Chain R' a' L then h.choose else []) =
        (if h : ∃ L, Chain R a L then h.choose else []) := by
    intro R R' a a' e1 e2; subst e1; subst e2; rfl
  exact key _ _ _ _ e (congrFun h1 i)

theorem placed_congr {m m' : Nat} {t : Sys m} {t' : Sys m'} (h1 : t'.g "head" = t.g "head")
    (h2 : t'.g "tnext" = t.g "tnext") (h3 : t'.g "lts" = t.g "lts") (l q τ p : Nat) :
    Placed t' l q τ p ↔ Placed t l q τ p := by
  unfold Placed
  rw [level_congr h1 h2, h3]

theorem better_congr {m m' : Nat} {t : Sys m} {t' : Sys m'} (h1 : t'.g "head" = t.g "head")
    (h2 : t'.g "tnext" = t.g "tnext") (h3 : t'.g "lts" = t.g "lts") (l q : Nat) :
    better t' l q = better t l q := by
  unfold better
  congr 1
  apply List.map_congr_left
  intro j _
  simp only [level_congr h1 h2, h3]

theorem waiters_congr {m m' : Nat} {t : Sys m} {t' : Sys m'} (h1 : t'.g "head" = t.g "head")
    (h2 : t'.g "tnext" = t.g "tnext") (h3 : t'.g "lts" = t.g "lts") (l : Nat) :
    waiters t' l = waiters t l := by
  unfold waiters
  congr 1
  apply List.map_congr_left
  intro j _
  simp only [level_congr h1 h2, h3]

theorem Rel.head (hR : Rel s s2) : s2.g "head" = s.g "head" := funext (hR.mem.lw "head" (by decide))
theorem Rel.tnext (hR : Rel s s2) : s2.g "tnext" = s.g "tnext" :=
  funext (hR.mem.lw "tnext" (by decide))
theorem Rel.lts (hR : Rel s s2) : s2.g "lts" = s.g "lts" := funext (hR.mem.lw "lts" (by decide))

/-! ## The steps that change a list -/

/-- CPU `k`'s next step is a pop of lock `l`: the wake's head store (pc 477). -/
def popsOf (l : Nat) (s : Sys n) (k : Fin n) : Prop :=
  (s.cpu k).pc = 477 ∧ (s.cpu k).l "l" = l

/-- CPU `k`'s next step is a pop of level `q` of lock `l`. -/
def popsAt (l q : Nat) (s : Sys n) (k : Fin n) : Prop :=
  (s.cpu k).pc = 477 ∧ (s.cpu k).l "l" = l ∧ (s.cpu k).l "q" = q

/-- A walk's link of the thread it moves: `234`, `236`, and in the
losing release's walk `453`, `455`. -/
abbrev linkM (p : Nat) : Prop := p = 234 ∨ p = 236 ∨ p = 453 ∨ p = 455

/-- A walk's unlink of the thread it moves: `223`, `225`, and in the
losing release's walk `442`, `444`. -/
abbrev unlinkM (p : Nat) : Prop := p = 223 ∨ p = 225 ∨ p = 442 ∨ p = 444

/-- CPU `k`'s next step links a thread into a level of lock `l`
better than `q`: block's link (`91`, `93`) or a walk's (`linkM`).
The thread a walk links may be the one whose place is counted;
`arrives` of concurrency/gatelock2_ws.lean leaves that one out. -/
def linksAt (l q : Nat) (s : Sys n) (k : Fin n) : Prop :=
  ((((s.cpu k).pc = 91 ∨ (s.cpu k).pc = 93) ∧ (s.cpu k).l "l" = l) ∨
    (linkM (s.cpu k).pc ∧ (s.cpu k).l "l2" = l)) ∧ (s.cpu k).l "p" < q

/-- CPU `k`'s next step unlinks thread `τ` from level `q` of lock
`l`: a walk's move (`unlinkM`). -/
def movesOf (l q τ : Nat) (s : Sys n) (k : Fin n) : Prop :=
  unlinkM (s.cpu k).pc ∧ (s.cpu k).l "l2" = l ∧ (s.cpu k).l "q" = q ∧
    (s.cpu k).l "o" = τ

/-- An instruction that writes no word a list is read from. -/
def qOK (_ : Nat) (ins : Instr) : Bool :=
  execOK ins && ins.keepsW "head" && ins.keepsW "tnext" && ins.keepsW "lts"

set_option maxRecDepth 100000 in
/-- Every instruction outside `aPcs ∪ mPcs` writes no `head`, `tnext`, or `lts` word. -/
theorem tblQ : allPcs progL.1 598 (fun p => aPcs.contains p || mPcs.contains p) qOK = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem aPcs_phi1 : ∀ p, p < 598 → aPcs.contains p = true →
    (phiA p = 63 ↔ p = 477) ∧ (phiA p = 30 ↔ p = 91) ∧ (phiA p = 32 ↔ p = 93) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem aPcs_phi2 : ∀ p, p < 598 → aPcs.contains p = true →
    phiA p ≠ 117 ∧ phiA p ≠ 119 ∧ phiA p ≠ 106 ∧ phiA p ≠ 108 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem aPcs_phi3 : ∀ p, p < 598 → aPcs.contains p = true →
    p ≠ 234 ∧ p ≠ 236 ∧ p ≠ 223 ∧ p ≠ 225 ∧ p ≠ 453 ∧ p ≠ 455 ∧ p ≠ 442 ∧ p ≠ 444 := by
  decide +kernel

theorem aPcs_phi (p : Nat) (hp : p < 598) (ha : aPcs.contains p = true) :
    (phiA p = 63 ↔ p = 477) ∧ (phiA p = 30 ↔ p = 91) ∧ (phiA p = 32 ↔ p = 93) ∧
    phiA p ≠ 117 ∧ phiA p ≠ 119 ∧ phiA p ≠ 106 ∧ phiA p ≠ 108 ∧
    p ≠ 234 ∧ p ≠ 236 ∧ p ≠ 223 ∧ p ≠ 225 ∧ p ≠ 453 ∧ p ≠ 455 ∧ p ≠ 442 ∧ p ≠ 444 := by
  obtain ⟨a1, a2, a3⟩ := aPcs_phi1 p hp ha
  obtain ⟨b1, b2, b3, b4⟩ := aPcs_phi2 p hp ha
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := aPcs_phi3 p hp ha
  exact ⟨a1, a2, a3, b1, b2, b3, b4, c1, c2, c3, c4, c5, c6, c7, c8⟩

set_option maxRecDepth 100000 in
theorem mPcs_phi1 : ∀ p, p < 598 → mPcs.contains p = true →
    (phiM p = 117 ↔ p = 234 ∨ p = 453) ∧ (phiM p = 119 ↔ p = 236 ∨ p = 455) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem mPcs_phi2 : ∀ p, p < 598 → mPcs.contains p = true →
    (phiM p = 106 ↔ p = 223 ∨ p = 442) ∧ (phiM p = 108 ↔ p = 225 ∨ p = 444) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem mPcs_phi3 : ∀ p, p < 598 → mPcs.contains p = true →
    phiM p ≠ 63 ∧ phiM p ≠ 30 ∧ phiM p ≠ 32 ∧ p ≠ 477 ∧ p ≠ 91 ∧ p ≠ 93 := by
  decide +kernel

theorem mPcs_phi (p : Nat) (hp : p < 598) (hm : mPcs.contains p = true) :
    (phiM p = 117 ↔ p = 234 ∨ p = 453) ∧ (phiM p = 119 ↔ p = 236 ∨ p = 455) ∧
    (phiM p = 106 ↔ p = 223 ∨ p = 442) ∧ (phiM p = 108 ↔ p = 225 ∨ p = 444) ∧
    phiM p ≠ 63 ∧ phiM p ≠ 30 ∧ phiM p ≠ 32 ∧ p ≠ 477 ∧ p ≠ 91 ∧ p ≠ 93 := by
  obtain ⟨a1, a2⟩ := mPcs_phi1 p hp hm
  obtain ⟨b1, b2⟩ := mPcs_phi2 p hp hm
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := mPcs_phi3 p hp hm
  exact ⟨a1, a2, b1, b2, c1, c2, c3, c4, c5, c6⟩

theorem plain_of_ops {tr : List Ent} {p : Nat} {cpu : Bool} {ins : Instr}
    (h : opsOK tr p cpu ins = true) : ins.plain = true := by
  cases ins <;> first | rfl | (simp [opsOK] at h)

/-! ## A sleeper's place across a step of the listing -/

theorem place_stepA (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2) (k : Fin n) (v : Nat)
    (hN : (s.cpu k).pc < 598) (ha : aPcs.contains (s.cpu k).pc = true) {l q τ p : Nat}
    (hq : Placed s l q τ p) :
    Verdict (better s l q) (better (step prog s k v) l q) p q (popsOf l s k) (linksAt l q s k)
      (movesOf l q τ s k) ((s.cpu k).l "q") ((s.cpu k).l "t") τ
      (Placed (step prog s k v) l q τ) := by
  obtain ⟨ins, hi, ho⟩ := allPcs_get tblA hN (by simp only [ha]; rfl)
  rw [← progL.2] at hi
  have hpl : ins.plain = true := by
    simp only [aTab, aOK, Bool.and_eq_true] at ho; exact plain_of_ops ho.1.1.1
  have hR' : Rel (step prog s k v) (step Concurrency.Turnstile2.prog s2 (aI k) v) :=
    hR.matchA hi hpl ho
  have hC := hR.cpu k
  obtain ⟨f63, f30, f32, f117, f119, f106, f108, g225, g227, g214, g216, g453, g455, g442,
    g444⟩ := aPcs_phi _ hN ha
  have hv := Concurrency.Turnstile2.place_step hT (aI k) v
    ((placed_congr hR.head hR.tnext hR.lts l q τ p).2 hq)
  have el : lA (s.cpu k).pc = true → (s2.cpu (aI k)).l "l" = (s.cpu k).l "l" := l_of hR k
  refine hv.congr (better_congr hR.head hR.tnext hR.lts l q)
    (better_congr hR'.head hR'.tnext hR'.lts l q) ?_ ?_ ?_ ?_ ?_
    (fun p' => placed_congr hR'.head hR'.tnext hR'.lts l q τ p')
  · unfold popsOf Concurrency.Turnstile2.popsLock
    rw [hC.apc]
    constructor
    · rintro ⟨hp, hl⟩
      exact ⟨f63.2 hp, by rw [el (by rw [hp]; decide)]; exact hl⟩
    · rintro ⟨hp, hl⟩
      have hp' := f63.1 hp
      exact ⟨hp', by rw [← el (by rw [hp']; decide)]; exact hl⟩
  · unfold linksAt Concurrency.Turnstile2.linksOf
    rw [hC.apc]
    constructor
    · rintro ⟨⟨hp, hl⟩ | ⟨hp, -⟩, hlt⟩
      · have hp' : (s.cpu k).pc = 91 ∨ (s.cpu k).pc = 93 := hp
        have hpp : (s2.cpu (aI k)).l "p" = (s.cpu k).l "p" := by
          simpa [ρa] using hC.la "p" (by rcases hp' with e | e <;> rw [e] <;> decide)
        refine ⟨?_, ?_, by rw [hpp]; exact hlt⟩
        · rcases hp' with e | e
          · exact Or.inl (f30.2 e)
          · exact Or.inr (Or.inl (f32.2 e))
        · rw [el (by rcases hp' with e | e <;> rw [e] <;> decide)]; exact hl
      · omega
    · rintro ⟨hp, hl, hlt⟩
      have hp' : (s.cpu k).pc = 91 ∨ (s.cpu k).pc = 93 := by
        rcases hp with e | e | e | e
        · exact Or.inl (f30.1 e)
        · exact Or.inr (f32.1 e)
        · exact absurd e f117
        · exact absurd e f119
      have hpp : (s2.cpu (aI k)).l "p" = (s.cpu k).l "p" := by
        simpa [ρa] using hC.la "p" (by rcases hp' with e | e <;> rw [e] <;> decide)
      exact ⟨Or.inl ⟨hp', by rw [← el (by rcases hp' with e | e <;> rw [e] <;> decide)]; exact hl⟩,
        by rw [← hpp]; exact hlt⟩
  · rintro ⟨hp, -⟩
    rw [hC.apc] at hp
    omega
  · rintro ⟨hp, -⟩
    rw [hC.apc] at hp
    have hp' := f63.1 hp
    simpa [ρa] using hC.la "q" (by rw [hp']; decide)
  · rintro ⟨hp, -⟩
    rw [hC.apc] at hp
    have hp' := f63.1 hp
    simpa [ρa] using hC.la "t" (by rw [hp']; decide)

theorem place_stepM (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2) (k : Fin n) (v : Nat)
    (hN : (s.cpu k).pc < 598) (hm : mPcs.contains (s.cpu k).pc = true) {l q τ p : Nat}
    (hq : Placed s l q τ p) :
    Verdict (better s l q) (better (step prog s k v) l q) p q (popsOf l s k) (linksAt l q s k)
      (movesOf l q τ s k) ((s.cpu k).l "q") ((s.cpu k).l "t") τ
      (Placed (step prog s k v) l q τ) := by
  obtain ⟨ins, hi, ho⟩ := allPcs_get tblM hN (by simp only [hm]; rfl)
  rw [← progL.2] at hi
  have hpl : ins.plain = true := by
    simp only [mTab, mOK, Bool.and_eq_true] at ho; exact plain_of_ops ho.1.1.1
  have hR' : Rel (step prog s k v) (step Concurrency.Turnstile2.prog s2 (mI k) v) :=
    hR.matchM hi hpl ho
  have hC := hR.cpu k
  obtain ⟨f117, f119, f106, f108, f63, f30, f32, g298, g82, g84⟩ := mPcs_phi _ hN hm
  have hv := Concurrency.Turnstile2.place_step hT (mI k) v
    ((placed_congr hR.head hR.tnext hR.lts l q τ p).2 hq)
  have el : bM (s.cpu k).pc = true → (s2.cpu (mI k)).l "l" = (s.cpu k).l "l2" := fun hh => by
    simpa [ρm] using hC.lm "l2" (by simp [tracked, trM, hh])
  refine hv.congr (better_congr hR.head hR.tnext hR.lts l q)
    (better_congr hR'.head hR'.tnext hR'.lts l q) ?_ ?_ ?_ ?_ ?_
    (fun p' => placed_congr hR'.head hR'.tnext hR'.lts l q τ p')
  · unfold popsOf Concurrency.Turnstile2.popsLock
    rw [hC.mpc]
    constructor
    · rintro ⟨hp, -⟩; exact absurd hp g298
    · rintro ⟨hp, -⟩; exact absurd hp f63
  · unfold linksAt Concurrency.Turnstile2.linksOf
    rw [hC.mpc]
    constructor
    · rintro ⟨⟨hp, -⟩ | ⟨hp, hl⟩, hlt⟩
      · omega
      · have hp' : linkM (s.cpu k).pc := hp
        have hpp : (s2.cpu (mI k)).l "p" = (s.cpu k).l "p" := by
          simpa [ρm] using hC.lm "p" (by rcases hp' with e | e | e | e <;> rw [e] <;> decide)
        refine ⟨?_, ?_, by rw [hpp]; exact hlt⟩
        · rcases hp' with e | e | e | e
          · exact Or.inr (Or.inr (Or.inl (f117.2 (Or.inl e))))
          · exact Or.inr (Or.inr (Or.inr (f119.2 (Or.inl e))))
          · exact Or.inr (Or.inr (Or.inl (f117.2 (Or.inr e))))
          · exact Or.inr (Or.inr (Or.inr (f119.2 (Or.inr e))))
        · rw [el (by rcases hp' with e | e | e | e <;> rw [e] <;> decide)]; exact hl
    · rintro ⟨hp, hl, hlt⟩
      have hp' : linkM (s.cpu k).pc := by
        rcases hp with e | e | e | e
        · exact absurd e f30
        · exact absurd e f32
        · have := f117.1 e; unfold linkM; omega
        · have := f119.1 e; unfold linkM; omega
      have hpp : (s2.cpu (mI k)).l "p" = (s.cpu k).l "p" := by
        simpa [ρm] using hC.lm "p" (by rcases hp' with e | e | e | e <;> rw [e] <;> decide)
      exact ⟨Or.inr ⟨hp', by rw [← el (by rcases hp' with e | e | e | e <;> rw [e] <;> decide)]; exact hl⟩,
        by rw [← hpp]; exact hlt⟩
  · unfold movesOf Concurrency.Turnstile2.movesOf
    rw [hC.mpc]
    rintro ⟨hp, hl, hqq, ht⟩
    have hp' : unlinkM (s.cpu k).pc := by
      rcases hp with e | e
      · have := f106.1 e; unfold unlinkM; omega
      · have := f108.1 e; unfold unlinkM; omega
    have e1 : (s2.cpu (mI k)).l "q" = (s.cpu k).l "q" := by
      simpa [ρm] using hC.lm "q" (by rcases hp' with e | e | e | e <;> rw [e] <;> decide)
    have e2 : (s2.cpu (mI k)).l "t" = (s.cpu k).l "o" := by
      simpa [ρm] using hC.lm "o" (by rcases hp' with e | e | e | e <;> rw [e] <;> decide)
    exact ⟨hp', by rw [← el (by rcases hp' with e | e | e | e <;> rw [e] <;> decide)]; exact hl,
      by rw [← e1]; exact hqq, by rw [← e2]; exact ht⟩
  · rintro ⟨hp, -⟩; rw [hC.mpc] at hp; exact absurd hp f63
  · rintro ⟨hp, -⟩; rw [hC.mpc] at hp; exact absurd hp f63

theorem place_stepQ (k : Fin n) (v : Nat) (hN : (s.cpu k).pc < 598)
    (ha : aPcs.contains (s.cpu k).pc = false) (hm : mPcs.contains (s.cpu k).pc = false)
    {l q τ p : Nat} (hq : Placed s l q τ p) :
    Verdict (better s l q) (better (step prog s k v) l q) p q (popsOf l s k) (linksAt l q s k)
      (movesOf l q τ s k) ((s.cpu k).l "q") ((s.cpu k).l "t") τ
      (Placed (step prog s k v) l q τ) := by
  obtain ⟨ins, hi, ho⟩ := allPcs_get tblQ hN (by rw [ha, hm]; rfl)
  rw [← progL.2] at hi
  simp only [qOK, Bool.and_eq_true] at ho
  obtain ⟨⟨⟨he, k1⟩, k2⟩, k3⟩ := ho
  have e1 : (step prog s k v).g "head" = s.g "head" := by
    rw [step_execOK hi he]; exact exec_keepsW k1 _ _ _
  have e2 : (step prog s k v).g "tnext" = s.g "tnext" := by
    rw [step_execOK hi he]; exact exec_keepsW k2 _ _ _
  have e3 : (step prog s k v).g "lts" = s.g "lts" := by
    rw [step_execOK hi he]; exact exec_keepsW k3 _ _ _
  have hnp : ¬ popsOf l s k := fun hx => by
    rw [hx.1] at ha; exact absurd ha (by decide)
  have hna : ¬ linksAt l q s k := fun hx => by
    rcases hx.1 with ⟨e | e, -⟩ | ⟨e | e | e | e, -⟩
    · rw [e] at ha; exact absurd ha (by decide)
    · rw [e] at ha; exact absurd ha (by decide)
    · rw [e] at hm; exact absurd hm (by decide)
    · rw [e] at hm; exact absurd hm (by decide)
    · rw [e] at hm; exact absurd hm (by decide)
    · rw [e] at hm; exact absurd hm (by decide)
  refine Or.inr (Or.inr ⟨p, (placed_congr e1 e2 e3 l q τ p).2 hq, Nat.le_refl _,
    fun hx => absurd hx hnp, fun hx => absurd hx hna, fun _ => ?_⟩)
  rw [better_congr e1 e2 e3]
  exact Nat.le_refl _

/-- **What a step of the listing does to a sleeper's place.** -/
theorem place_step (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s)
    (k : Fin n) (v : Nat) {l q τ p : Nat} (hq : Placed s l q τ p) :
    Verdict (better s l q) (better (step prog s k v) l q) p q (popsOf l s k) (linksAt l q s k)
      (movesOf l q τ s k) ((s.cpu k).l "q") ((s.cpu k).l "t") τ
      (Placed (step prog s k v) l q τ) := by
  obtain ⟨s2, hR, hT, -⟩ := view_inv hn hr
  by_cases hN' : 598 ≤ (s.cpu k).pc
  · have e : step prog s k v = s :=
      step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)
    rw [e]
    exact Or.inr (Or.inr ⟨p, hq, Nat.le_refl _, fun hx => by unfold popsOf at hx; omega,
      fun hx => by unfold linksAt at hx; omega, fun _ => Nat.le_refl _⟩)
  have hN : (s.cpu k).pc < 598 := by omega
  cases ha : aPcs.contains (s.cpu k).pc with
  | true => exact place_stepA hT hR k v hN ha hq
  | false =>
    cases hm : mPcs.contains (s.cpu k).pc with
    | true => exact place_stepM hT hR k v hN hm hq
    | false => exact place_stepQ k v hN ha hm hq

/-! ## The pop takes the first waiter -/

theorem pop_first (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s)
    (k : Fin n) (hp : (s.cpu k).pc = 477) :
    ∃ rest, waiters s ((s.cpu k).l "l") = (s.cpu k).l "t" :: rest := by
  obtain ⟨s2, hR, -, hr2⟩ := view_inv hn hr
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 63 := by rw [hC.apc, hp]; rfl
  have el : (s2.cpu (aI k)).l "l" = (s.cpu k).l "l" := by
    simpa [ρa] using hC.la "l" (by rw [hp]; decide)
  have et : (s2.cpu (aI k)).l "t" = (s.cpu k).l "t" := by
    simpa [ρa] using hC.la "t" (by rw [hp]; decide)
  obtain ⟨rest, e⟩ := Concurrency.Turnstile2.pop_first (agents_le hn) hr2 (aI k) hp2
  rw [el, et, waiters_congr hR.head hR.tnext hR.lts] at e
  exact ⟨rest, e⟩

theorem pop_better_empty (hn : n ≤ MAX_CPUS)
    (hr : Reach prog (init n) s) (k : Fin n) (hp : (s.cpu k).pc = 477) :
    ∀ j, j < (s.cpu k).l "q" →
      s.g "head" (s.g "lts" ((s.cpu k).l "l") * Concurrency.Turnstile2.NPRIO + j) = 0 := by
  obtain ⟨s2, hR, -, hr2⟩ := view_inv hn hr
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 63 := by rw [hC.apc, hp]; rfl
  have el : (s2.cpu (aI k)).l "l" = (s.cpu k).l "l" := by
    simpa [ρa] using hC.la "l" (by rw [hp]; decide)
  have eq : (s2.cpu (aI k)).l "q" = (s.cpu k).l "q" := by
    simpa [ρa] using hC.la "q" (by rw [hp]; decide)
  intro j hj
  have := Concurrency.Turnstile2.pop_better_empty (agents_le hn) hr2 (l := (s.cpu k).l "l")
    (p := (s.cpu k).l "q") (k := aI k) ⟨hp2, el, eq⟩ j hj
  rw [hR.head, hR.lts] at this
  exact this

/-! ## The order, of traces -/

def OnLevel (l q τ : Nat) (s : Sys n) : Prop := ∃ p, Placed s l q τ p

theorem awaited_cons_inv {P0 : List Instr} {P : Sys n → Prop} {Aw : Sys n → Fin n → Prop}
    {k : Fin n} {v : Nat} {σ : Trace n} {c : Nat}
    (h : Awaited P0 P Aw s ((k, v) :: σ) c) :
    P s ∧ ∃ c', Awaited P0 P Aw (step P0 s k v) σ c' ∧
      ((Aw s k ∧ c = c' + 1) ∨ (¬ Aw s k ∧ c = c')) := by
  cases h with
  | hit h1 h2 h3 => exact ⟨h1, _, h3, Or.inl ⟨h2, rfl⟩⟩
  | miss h1 h2 h3 => exact ⟨h1, _, h3, Or.inr ⟨h2, rfl⟩⟩

theorem awaited_nil_inv {P0 : List Instr} {P : Sys n → Prop}
    {Aw : Sys n → Fin n → Prop} {c : Nat} (h : Awaited P0 P Aw s [] c) : c = 0 := by
  cases h; rfl

theorem wake_order (hn : n ≤ MAX_CPUS) (l q τ : Nat) :
    ∀ (σ : Trace n) (s : Sys n) (p c a : Nat), Reach prog (init n) s → Placed s l q τ p →
      Awaited prog (OnLevel l q τ) (popsOf l) s σ c →
      Awaited prog (OnLevel l q τ) (linksAt l q) s σ a → c ≤ p + better s l q + 1 + a
  | [], _, _, _, _, _, _, hc, _ => by have := awaited_nil_inv hc; omega
  | (k, v) :: σ, s, p, c, a, hr, hq, hc, ha => by
    obtain ⟨-, c', hc', hcc⟩ := awaited_cons_inv hc
    obtain ⟨-, a', ha', haa⟩ := awaited_cons_inv ha
    by_cases hP' : OnLevel l q τ (step prog s k v)
    · rcases place_step hn hr k v hq with ⟨-, -, -, -, -, hno⟩ | ⟨-, hno⟩ | ⟨p', hq', hle, h1, h2, h3⟩
      · obtain ⟨p', hp'⟩ := hP'; exact absurd hp' (hno p')
      · obtain ⟨p', hp'⟩ := hP'; exact absurd hp' (hno p')
      · have ih := wake_order hn l q τ σ _ _ _ _ (hr.next k v) hq' hc' ha'
        rcases hcc with ⟨hpop, rfl⟩ | ⟨-, rfl⟩
        · have hna : ¬ linksAt l q s k := fun hx => by
            unfold popsOf at hpop; unfold linksAt at hx; omega
          have := h3 hna
          rcases haa with ⟨hx, -⟩ | ⟨-, rfl⟩
          · exact absurd hx hna
          · rcases h1 hpop with ⟨-, e⟩ | ⟨-, e1, e2, e3⟩ <;> omega
        · rcases haa with ⟨hx, rfl⟩ | ⟨hx, rfl⟩
          · have := h2 hx; omega
          · have := h3 hx; omega
    · have e1 := hc'.zero_of_done hP'
      have e2 := ha'.zero_of_done hP'
      rcases hcc with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> omega

theorem wake_order_level (hn : n ≤ MAX_CPUS) (l q τ : Nat) :
    ∀ (σ : Trace n) (s : Sys n) (p c : Nat), Reach prog (init n) s → Placed s l q τ p →
      Awaited prog (OnLevel l q τ) (popsAt l q) s σ c → c ≤ p + 1
  | [], _, _, _, _, _, hc => by have := awaited_nil_inv hc; omega
  | (k, v) :: σ, s, p, c, hr, hq, hc => by
    obtain ⟨-, c', hc', hcc⟩ := awaited_cons_inv hc
    by_cases hP' : OnLevel l q τ (step prog s k v)
    · rcases place_step hn hr k v hq with ⟨-, -, -, -, -, hno⟩ | ⟨-, hno⟩ | ⟨p', hq', hle, h1, -, -⟩
      · obtain ⟨p', hp'⟩ := hP'; exact absurd hp' (hno p')
      · obtain ⟨p', hp'⟩ := hP'; exact absurd hp' (hno p')
      · have ih := wake_order_level hn l q τ σ _ _ _ (hr.next k v) hq' hc'
        rcases hcc with ⟨hpop, rfl⟩ | ⟨-, rfl⟩
        · rcases h1 ⟨hpop.1, hpop.2.1⟩ with ⟨hlt, -⟩ | ⟨-, -, -, e3⟩
          · have := hpop.2.2; omega
          · omega
        · omega
    · have e1 := hc'.zero_of_done hP'
      rcases hcc with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> omega

theorem leaves_by (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s)
    (k : Fin n) (v : Nat) {l q τ p : Nat} (hq : Placed s l q τ p)
    (hno : ¬ OnLevel l q τ (step prog s k v)) :
    (popsOf l s k ∧ (s.cpu k).l "q" = q ∧ (s.cpu k).l "t" = τ ∧ p = 0 ∧ better s l q = 0) ∨
    movesOf l q τ s k := by
  rcases place_step hn hr k v hq with ⟨h1, h2, h3, h4, h5, -⟩ | ⟨hmv, -⟩ | ⟨p', hq', -⟩
  · exact Or.inl ⟨h1, h4, h5, h2, h3⟩
  · exact Or.inr hmv
  · exact absurd ⟨p', hq'⟩ hno

/-! ## A link is at the back -/

theorem enrol_last (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s)
    (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 91 ∨ (s.cpu k).pc = 93) :
    Placed (step prog s k v) ((s.cpu k).l "l") ((s.cpu k).l "p") (k.val + 1)
      (level s (s.g "lts" ((s.cpu k).l "l") * Concurrency.Turnstile2.NPRIO + (s.cpu k).l "p")).length := by
  obtain ⟨s2, hR, hT, -⟩ := view_inv hn hr
  have hN : (s.cpu k).pc < 598 := by omega
  have ha : aPcs.contains (s.cpu k).pc = true := by rcases hp with e | e <;> rw [e] <;> decide
  obtain ⟨ins, hi, ho⟩ := allPcs_get tblA hN (by simp only [ha]; rfl)
  rw [← progL.2] at hi
  have hpl : ins.plain = true := by
    simp only [aTab, aOK, Bool.and_eq_true] at ho; exact plain_of_ops ho.1.1.1
  have hR' : Rel (step prog s k v) (step Concurrency.Turnstile2.prog s2 (aI k) v) :=
    hR.matchA hi hpl ho
  have hC := hR.cpu k
  obtain ⟨W, hL, hC2⟩ := hT.lists
  have hp2 : (s2.cpu (aI k)).pc = 30 ∨ (s2.cpu (aI k)).pc = 32 := by
    rw [hC.apc]; rcases hp with e | e <;> rw [e] <;> decide
  have el : (s2.cpu (aI k)).l "l" = (s.cpu k).l "l" := by
    simpa [ρa] using hC.la "l" (by rcases hp with e | e <;> rw [e] <;> decide)
  have ep : (s2.cpu (aI k)).l "p" = (s.cpu k).l "p" := by
    simpa [ρa] using hC.la "p" (by rcases hp with e | e <;> rw [e] <;> decide)
  obtain ⟨hts, -⟩ := (hC2 (aI k)).tsActive (by omega)
  have hq := Concurrency.Turnstile2.enrol_last hT hL hC2 (aI k) v hp2
  obtain ⟨W', hL', -⟩ := (Concurrency.Turnstile2.inv_step s2 (aI k) v hT).lists
  have hq' := (Concurrency.Turnstile2.placed_iff_queued hL').2 hq
  rw [el, ep] at hq'
  have hlen : (W (Concurrency.Turnstile2.iP (s2.cpu (aI k)))).length =
      (level s (s.g "lts" ((s.cpu k).l "l") * Concurrency.Turnstile2.NPRIO +
        (s.cpu k).l "p")).length := by
    rw [← hL.level_eq, level_congr hR.head hR.tnext]
    unfold Concurrency.Turnstile2.iP
    rw [← hts, el, ep, hR.lts]
  rw [hlen] at hq'
  exact (placed_congr hR'.head hR'.tnext hR'.lts _ _ _ _).1 hq'

theorem move_last (hn : n ≤ MAX_CPUS) (hr : Reach prog (init n) s)
    (k : Fin n) (v : Nat) (hp : linkM (s.cpu k).pc) :
    Placed (step prog s k v) ((s.cpu k).l "l2") ((s.cpu k).l "p") ((s.cpu k).l "o")
      (level s (s.g "lts" ((s.cpu k).l "l2") * Concurrency.Turnstile2.NPRIO + (s.cpu k).l "p")).length := by
  obtain ⟨s2, hR, hT, -⟩ := view_inv hn hr
  have hN : (s.cpu k).pc < 598 := by unfold linkM at hp; omega
  have hm : mPcs.contains (s.cpu k).pc = true := by rcases hp with e | e | e | e <;> rw [e] <;> decide
  obtain ⟨ins, hi, ho⟩ := allPcs_get tblM hN (by simp only [hm]; rfl)
  rw [← progL.2] at hi
  have hpl : ins.plain = true := by
    simp only [mTab, mOK, Bool.and_eq_true] at ho; exact plain_of_ops ho.1.1.1
  have hR' : Rel (step prog s k v) (step Concurrency.Turnstile2.prog s2 (mI k) v) :=
    hR.matchM hi hpl ho
  have hC := hR.cpu k
  obtain ⟨W, hL, hC2⟩ := hT.lists
  have hp2 : (s2.cpu (mI k)).pc = 117 ∨ (s2.cpu (mI k)).pc = 119 := by
    rw [hC.mpc]; rcases hp with e | e | e | e <;> rw [e] <;> decide
  have el : (s2.cpu (mI k)).l "l" = (s.cpu k).l "l2" := by
    simpa [ρm] using hC.lm "l2" (by rcases hp with e | e | e | e <;> rw [e] <;> decide)
  have ep : (s2.cpu (mI k)).l "p" = (s.cpu k).l "p" := by
    simpa [ρm] using hC.lm "p" (by rcases hp with e | e | e | e <;> rw [e] <;> decide)
  have et : (s2.cpu (mI k)).l "t" = (s.cpu k).l "o" := by
    simpa [ρm] using hC.lm "o" (by rcases hp with e | e | e | e <;> rw [e] <;> decide)
  obtain ⟨hts, -⟩ := (hC2 (mI k)).tsActive (by omega)
  have hq := Concurrency.Turnstile2.move_last hT hL hC2 (mI k) v hp2
  obtain ⟨W', hL', -⟩ := (Concurrency.Turnstile2.inv_step s2 (mI k) v hT).lists
  have hq' := (Concurrency.Turnstile2.placed_iff_queued hL').2 hq
  rw [el, ep, et] at hq'
  have hlen : (W (Concurrency.Turnstile2.iP (s2.cpu (mI k)))).length =
      (level s (s.g "lts" ((s.cpu k).l "l2") * Concurrency.Turnstile2.NPRIO +
        (s.cpu k).l "p")).length := by
    rw [← hL.level_eq, level_congr hR.head hR.tnext]
    unfold Concurrency.Turnstile2.iP
    rw [← hts, el, ep, hR.lts]
  rw [hlen] at hq'
  exact (placed_congr hR'.head hR'.tnext hR'.lts _ _ _ _).1 hq'

/-- info: 'Concurrency.GateLock2.place_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms place_step
/-- info: 'Concurrency.GateLock2.pop_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pop_first
/-- info: 'Concurrency.GateLock2.wake_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wake_order
/-- info: 'Concurrency.GateLock2.leaves_by' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms leaves_by
/-- info: 'Concurrency.GateLock2.enrol_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms enrol_last
/-- info: 'Concurrency.GateLock2.move_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms move_last

end Concurrency.GateLock2
