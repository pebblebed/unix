-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lendlock_quiet
import concurrency.lendlock_place

/-!
# concurrency/lendlock_fifo.lean

The order of the queue by level, of concurrency/lendlock.lean's
listing (PLAN.md, "G8i"; "G8a", (iv)): which sleeper a release
pops, and how long a sleeper waits in pops of its lock. Proof-only;
the listing is unchanged. Of every state and trace the listing
reaches on at most four CPUs (`n + n ≤ 8`, the view's bound), under
SC.

A lock's waiters are its levels' lists, each by `tnext` from its
head, read best level first (concurrency/turnstile2_fifo.lean's
`level` and `waiters`, functions of the memory, here of the
listing's). A sleeper at place `p` of level `q` of lock `l`
(`Placed`) has `p` threads ahead of it on its level and
`better s l q` on the lock's better levels.

* `pop_first`: the wake's head store (272) takes the first waiter:
  every better level is empty and the thread heads its own.
* `place_step`: what one step of the listing does to a sleeper's
  place (concurrency/lendlock_place.lean's `Verdict`). A pop of the
  lock takes it if it is first; else takes a thread of a better
  level, if there is one, and only otherwise the head of its own.
  A link into a better level of the lock, a block's (73, 75) or a
  move's (208, 210), puts one more thread before it (`arrives`). No
  other step puts any thread before it, and none puts a thread
  ahead of it on its own level: first in first out within a level,
  the best level first across them.
* `wake_order`: so while the sleeper is on level `q`, the pops of
  its lock number at most `p + better + 1` and one more for each
  arrival at a better level meanwhile. `wake_order_level`: and the
  pops of its own level at most `p + 1`, whatever arrives
  (turnstile2_fifo.lean's form).
* `leaves_by`: it leaves level `q` only taken by a pop that found
  it first, or unlinked by its own move (197, 199).
* `enrol_last`, `move_last`: a block's link and a move's put their
  thread behind every thread of the level.

What is promised, then, to a sleeper at level `q` with `p` ahead on
its level and `r` on better levels: it is the `(p + r + 1)`-th
thread the lock's releases pop, counting from now, unless threads
arrive at better levels; each arrival costs it one pop more, and
nothing bounds the arrivals. That is the priority order and not a
defect of the queue: a sleeper at a worse level can be overtaken for
ever by blockers at better ones, as a RUNNABLE thread can by threads
of better priority. Lending does not bound it either: it raises the
level of a lock's owner, never that of a sleeper against the
arrivals at its own lock. (What lending does to a sleeper is move it,
when it owns a lock a better thread blocks on, to the back of a
better level: `leaves_by`'s second way, after which it is placed
anew by `move_last`.)

How it is proved. Not by a trace of concurrency/turnstile2.lean's
program beside the listing's: the lists are a function of the
memory, the view (concurrency/lendlock_view_step.lean) relates the
memories, and a step of the listing is either an instruction the
tables `tblA` and `tblM` match with one step of an agent
(`Rel.matchA`, `Rel.matchM`), where lendlock_place.lean's
`place_step` is read across, or writes no `head`, `tnext` or `lts`
word (`tblQ`), and then changes no list. The agents' steps as a
list, for the reader who wants a run of that program beside a run of
this one, are concurrency/lendlock_trace.lean's.

No sorry, no axiom beyond the three standard ones.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Concurrency.LendLock
open Model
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

/-- CPU `k`'s next step is a pop of lock `l`: the wake's head store. -/
def popsOf (l : Nat) (s : Sys n) (k : Fin n) : Prop :=
  (s.cpu k).pc = 272 ∧ (s.cpu k).l "l" = l

/-- CPU `k`'s next step is a pop of level `q` of lock `l`. -/
def popsAt (l q : Nat) (s : Sys n) (k : Fin n) : Prop :=
  (s.cpu k).pc = 272 ∧ (s.cpu k).l "l" = l ∧ (s.cpu k).l "q" = q

/-- CPU `k`'s next step links a thread into a level of lock `l`
better than `q`: its own, blocking (73, 75), or a sleeper of `l` its
walk moves (208, 210). -/
def arrives (l q : Nat) (s : Sys n) (k : Fin n) : Prop :=
  ((((s.cpu k).pc = 73 ∨ (s.cpu k).pc = 75) ∧ (s.cpu k).l "l" = l) ∨
    (((s.cpu k).pc = 208 ∨ (s.cpu k).pc = 210) ∧ (s.cpu k).l "l2" = l)) ∧ (s.cpu k).l "p" < q

/-- CPU `k`'s next step unlinks thread `τ` from level `q` of lock
`l`: the walk's move of it. -/
def movesOf (l q τ : Nat) (s : Sys n) (k : Fin n) : Prop :=
  ((s.cpu k).pc = 197 ∨ (s.cpu k).pc = 199) ∧ (s.cpu k).l "l2" = l ∧ (s.cpu k).l "q" = q ∧
    (s.cpu k).l "o" = τ

/-- An instruction that writes no word a list is read from. -/
def qOK (_ : Nat) (ins : Instr) : Bool :=
  ins.plain && ins.keepsW "head" && ins.keepsW "tnext" && ins.keepsW "lts"

set_option maxRecDepth 100000 in
/-- Every instruction the agents do not make their own writes no
`head`, `tnext` or `lts` word. -/
theorem tblQ : allPcs progL.1 351 (fun p => aPcs.contains p || mPcs.contains p) qOK = true := by
  decide +kernel

/-- Where the thread's agent is, at the instructions it makes its
own: at turnstile2.lean's pop only from 272, at a block's link only
from 73 and 75, at no move. (In pieces: one `decide` of the whole
conjunction does not find its instance.) -/
theorem aPcs_phi1 : ∀ p, p < 351 → aPcs.contains p = true →
    (phiA p = 63 ↔ p = 272) ∧ (phiA p = 30 ↔ p = 73) ∧ (phiA p = 32 ↔ p = 75) := by
  decide +kernel

theorem aPcs_phi2 : ∀ p, p < 351 → aPcs.contains p = true →
    phiA p ≠ 117 ∧ phiA p ≠ 119 ∧ phiA p ≠ 106 ∧ phiA p ≠ 108 := by
  decide +kernel

theorem aPcs_phi3 : ∀ p, p < 351 → aPcs.contains p = true →
    p ≠ 208 ∧ p ≠ 210 ∧ p ≠ 197 ∧ p ≠ 199 := by
  decide +kernel

theorem aPcs_phi (p : Nat) (hp : p < 351) (ha : aPcs.contains p = true) :
    (phiA p = 63 ↔ p = 272) ∧ (phiA p = 30 ↔ p = 73) ∧ (phiA p = 32 ↔ p = 75) ∧
    phiA p ≠ 117 ∧ phiA p ≠ 119 ∧ phiA p ≠ 106 ∧ phiA p ≠ 108 ∧
    p ≠ 208 ∧ p ≠ 210 ∧ p ≠ 197 ∧ p ≠ 199 := by
  obtain ⟨a1, a2, a3⟩ := aPcs_phi1 p hp ha
  obtain ⟨b1, b2, b3, b4⟩ := aPcs_phi2 p hp ha
  obtain ⟨c1, c2, c3, c4⟩ := aPcs_phi3 p hp ha
  exact ⟨a1, a2, a3, b1, b2, b3, b4, c1, c2, c3, c4⟩

/-- The second agent's: at a move's link only from 208 and 210, at
its unlink only from 197 and 199, at no pop and no block. -/
theorem mPcs_phi1 : ∀ p, p < 351 → mPcs.contains p = true →
    hopOldB p = false ∧ (phiM0 p = 117 ↔ p = 208) ∧ (phiM0 p = 119 ↔ p = 210) := by
  decide +kernel

theorem mPcs_phi2 : ∀ p, p < 351 → mPcs.contains p = true →
    (phiM0 p = 106 ↔ p = 197) ∧ (phiM0 p = 108 ↔ p = 199) := by
  decide +kernel

theorem mPcs_phi3 : ∀ p, p < 351 → mPcs.contains p = true →
    phiM0 p ≠ 63 ∧ phiM0 p ≠ 30 ∧ phiM0 p ≠ 32 ∧ p ≠ 272 ∧ p ≠ 73 ∧ p ≠ 75 := by
  decide +kernel

theorem mPcs_phi (p : Nat) (hp : p < 351) (hm : mPcs.contains p = true) :
    hopOldB p = false ∧ (phiM0 p = 117 ↔ p = 208) ∧ (phiM0 p = 119 ↔ p = 210) ∧
    (phiM0 p = 106 ↔ p = 197) ∧ (phiM0 p = 108 ↔ p = 199) ∧
    phiM0 p ≠ 63 ∧ phiM0 p ≠ 30 ∧ phiM0 p ≠ 32 ∧ p ≠ 272 ∧ p ≠ 73 ∧ p ≠ 75 := by
  obtain ⟨a1, a2, a3⟩ := mPcs_phi1 p hp hm
  obtain ⟨b1, b2⟩ := mPcs_phi2 p hp hm
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := mPcs_phi3 p hp hm
  exact ⟨a1, a2, a3, b1, b2, c1, c2, c3, c4, c5, c6⟩

/-! ## A sleeper's place across a step of the listing -/

/-- A step of the thread's agent: the verdict of turnstile2.lean's
step, in the listing's words. -/
theorem place_stepA (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2) (k : Fin n) (v : Nat)
    (hN : (s.cpu k).pc < 351) (ha : aPcs.contains (s.cpu k).pc = true) {l q τ p : Nat}
    (hq : Placed s l q τ p) :
    Verdict (better s l q) (better (step prog s k v) l q) p q (popsOf l s k) (arrives l q s k)
      (movesOf l q τ s k) ((s.cpu k).l "q") ((s.cpu k).l "t") τ
      (Placed (step prog s k v) l q τ) := by
  obtain ⟨ins, hi, ho⟩ := allPcs_get tblA hN (by rw [ha]; rfl)
  rw [← progL.2] at hi
  have hpl : ins.plain = true := by
    simp only [aTab, aOK, Bool.and_eq_true] at ho; exact plain_of_ops ho.1.1.1
  have hR' : Rel (step prog s k v) (step Concurrency.Turnstile2.prog s2 (aI k) v) :=
    hR.matchA hi hpl ho
  have hC := hR.cpu k
  obtain ⟨f63, f30, f32, f117, f119, f106, f108, g208, g210, g197, g199⟩ :=
    aPcs_phi _ hN ha
  have hv := Concurrency.Turnstile2.place_step hT (aI k) v
    ((placed_congr hR.head hR.tnext hR.lts l q τ p).2 hq)
  have el : lA (s.cpu k).pc = true → (s2.cpu (aI k)).l "l" = (s.cpu k).l "l" := l_of hR k
  refine hv.congr (better_congr hR.head hR.tnext hR.lts l q)
    (better_congr hR'.head hR'.tnext hR'.lts l q) ?_ ?_ ?_ ?_ ?_
    (fun p' => placed_congr hR'.head hR'.tnext hR'.lts l q τ p')
  · -- the pop
    unfold popsOf Concurrency.Turnstile2.popsLock
    rw [hC.apc]
    constructor
    · rintro ⟨hp, hl⟩
      exact ⟨f63.2 hp, by rw [el (by rw [hp]; decide)]; exact hl⟩
    · rintro ⟨hp, hl⟩
      have hp' := f63.1 hp
      exact ⟨hp', by rw [← el (by rw [hp']; decide)]; exact hl⟩
  · -- the link
    unfold arrives Concurrency.Turnstile2.linksOf
    rw [hC.apc]
    constructor
    · rintro ⟨⟨hp, hl⟩ | ⟨hp, -⟩, hlt⟩
      · have hp' : (s.cpu k).pc = 73 ∨ (s.cpu k).pc = 75 := hp
        have hpp : (s2.cpu (aI k)).l "p" = (s.cpu k).l "p" := by
          simpa [ρa] using hC.la "p" (by rcases hp' with e | e <;> rw [e] <;> decide)
        refine ⟨?_, ?_, by rw [hpp]; exact hlt⟩
        · rcases hp' with e | e
          · exact Or.inl (f30.2 e)
          · exact Or.inr (Or.inl (f32.2 e))
        · rw [el (by rcases hp' with e | e <;> rw [e] <;> decide)]; exact hl
      · omega
    · rintro ⟨hp, hl, hlt⟩
      have hp' : (s.cpu k).pc = 73 ∨ (s.cpu k).pc = 75 := by
        rcases hp with e | e | e | e
        · exact Or.inl (f30.1 e)
        · exact Or.inr (f32.1 e)
        · exact absurd e f117
        · exact absurd e f119
      have hpp : (s2.cpu (aI k)).l "p" = (s.cpu k).l "p" := by
        simpa [ρa] using hC.la "p" (by rcases hp' with e | e <;> rw [e] <;> decide)
      exact ⟨Or.inl ⟨hp', by rw [← el (by rcases hp' with e | e <;> rw [e] <;> decide)]; exact hl⟩,
        by rw [← hpp]; exact hlt⟩
  · -- no move is the thread's agent's
    rintro ⟨hp, -⟩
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

/-- A step of the second agent: the same. -/
theorem place_stepM (hT : Concurrency.Turnstile2.Inv s2) (hR : Rel s s2) (k : Fin n) (v : Nat)
    (hN : (s.cpu k).pc < 351) (hm : mPcs.contains (s.cpu k).pc = true) {l q τ p : Nat}
    (hq : Placed s l q τ p) :
    Verdict (better s l q) (better (step prog s k v) l q) p q (popsOf l s k) (arrives l q s k)
      (movesOf l q τ s k) ((s.cpu k).l "q") ((s.cpu k).l "t") τ
      (Placed (step prog s k v) l q τ) := by
  obtain ⟨ins, hi, ho⟩ := allPcs_get tblM hN (by rw [hm]; rfl)
  rw [← progL.2] at hi
  have hpl : ins.plain = true := by
    simp only [mTab, mOK, Bool.and_eq_true] at ho; exact plain_of_ops ho.1.1.1.1
  have hR' : Rel (step prog s k v) (step Concurrency.Turnstile2.prog s2 (mI k) v) :=
    hR.matchM hi hpl ho
  have hC := hR.cpu k
  obtain ⟨hno, f117, f119, f106, f108, f63, f30, f32, g272, g73, g75⟩ := mPcs_phi _ hN hm
  have hmpc : (s2.cpu (mI k)).pc = phiM0 (s.cpu k).pc := by
    rw [hC.mpc, phiM_eq (fun e => by rw [hopOldB_true.2 e] at hno; exact absurd hno (by simp))]
  have hv := Concurrency.Turnstile2.place_step hT (mI k) v
    ((placed_congr hR.head hR.tnext hR.lts l q τ p).2 hq)
  have el : bM (s.cpu k).pc = true → (s2.cpu (mI k)).l "l" = (s.cpu k).l "l2" := fun hh => by
    simpa [ρm] using hC.lm "l2" (by simp [tracked, trM, hh])
  refine hv.congr (better_congr hR.head hR.tnext hR.lts l q)
    (better_congr hR'.head hR'.tnext hR'.lts l q) ?_ ?_ ?_ ?_ ?_
    (fun p' => placed_congr hR'.head hR'.tnext hR'.lts l q τ p')
  · unfold popsOf Concurrency.Turnstile2.popsLock
    rw [hmpc]
    constructor
    · rintro ⟨hp, -⟩; exact absurd hp g272
    · rintro ⟨hp, -⟩; exact absurd hp f63
  · unfold arrives Concurrency.Turnstile2.linksOf
    rw [hmpc]
    constructor
    · rintro ⟨⟨hp, -⟩ | ⟨hp, hl⟩, hlt⟩
      · omega
      · have hp' : (s.cpu k).pc = 208 ∨ (s.cpu k).pc = 210 := hp
        have hpp : (s2.cpu (mI k)).l "p" = (s.cpu k).l "p" := by
          simpa [ρm] using hC.lm "p" (by rcases hp' with e | e <;> rw [e] <;> decide)
        refine ⟨?_, ?_, by rw [hpp]; exact hlt⟩
        · rcases hp' with e | e
          · exact Or.inr (Or.inr (Or.inl (f117.2 e)))
          · exact Or.inr (Or.inr (Or.inr (f119.2 e)))
        · rw [el (by rcases hp' with e | e <;> rw [e] <;> decide)]; exact hl
    · rintro ⟨hp, hl, hlt⟩
      have hp' : (s.cpu k).pc = 208 ∨ (s.cpu k).pc = 210 := by
        rcases hp with e | e | e | e
        · exact absurd e f30
        · exact absurd e f32
        · exact Or.inl (f117.1 e)
        · exact Or.inr (f119.1 e)
      have hpp : (s2.cpu (mI k)).l "p" = (s.cpu k).l "p" := by
        simpa [ρm] using hC.lm "p" (by rcases hp' with e | e <;> rw [e] <;> decide)
      exact ⟨Or.inr ⟨hp', by rw [← el (by rcases hp' with e | e <;> rw [e] <;> decide)]; exact hl⟩,
        by rw [← hpp]; exact hlt⟩
  · -- the move's unlink
    unfold movesOf Concurrency.Turnstile2.movesOf
    rw [hmpc]
    rintro ⟨hp, hl, hqq, ht⟩
    have hp' : (s.cpu k).pc = 197 ∨ (s.cpu k).pc = 199 := by
      rcases hp with e | e
      · exact Or.inl (f106.1 e)
      · exact Or.inr (f108.1 e)
    have e1 : (s2.cpu (mI k)).l "q" = (s.cpu k).l "q" := by
      simpa [ρm] using hC.lm "q" (by rcases hp' with e | e <;> rw [e] <;> decide)
    have e2 : (s2.cpu (mI k)).l "t" = (s.cpu k).l "o" := by
      simpa [ρm] using hC.lm "o" (by rcases hp' with e | e <;> rw [e] <;> decide)
    exact ⟨hp', by rw [← el (by rcases hp' with e | e <;> rw [e] <;> decide)]; exact hl,
      by rw [← e1]; exact hqq, by rw [← e2]; exact ht⟩
  · rintro ⟨hp, -⟩; rw [hmpc] at hp; exact absurd hp f63
  · rintro ⟨hp, -⟩; rw [hmpc] at hp; exact absurd hp f63

/-- A step that writes no word a list is read from: every place and
every count as they were, and the step of none of the three kinds. -/
theorem place_stepQ (k : Fin n) (v : Nat) (hN : (s.cpu k).pc < 351)
    (ha : aPcs.contains (s.cpu k).pc = false) (hm : mPcs.contains (s.cpu k).pc = false)
    {l q τ p : Nat} (hq : Placed s l q τ p) :
    Verdict (better s l q) (better (step prog s k v) l q) p q (popsOf l s k) (arrives l q s k)
      (movesOf l q τ s k) ((s.cpu k).l "q") ((s.cpu k).l "t") τ
      (Placed (step prog s k v) l q τ) := by
  obtain ⟨ins, hi, ho⟩ := allPcs_get tblQ hN (by rw [ha, hm]; rfl)
  rw [← progL.2] at hi
  simp only [qOK, Bool.and_eq_true] at ho
  obtain ⟨⟨⟨hpl, k1⟩, k2⟩, k3⟩ := ho
  have e1 : (step prog s k v).g "head" = s.g "head" := by
    rw [step_plain hi hpl]; exact exec_keepsW k1 _ _ _
  have e2 : (step prog s k v).g "tnext" = s.g "tnext" := by
    rw [step_plain hi hpl]; exact exec_keepsW k2 _ _ _
  have e3 : (step prog s k v).g "lts" = s.g "lts" := by
    rw [step_plain hi hpl]; exact exec_keepsW k3 _ _ _
  have hnp : ¬ popsOf l s k := fun hx => by
    rw [hx.1] at ha; exact absurd ha (by decide)
  have hna : ¬ arrives l q s k := fun hx => by
    rcases hx.1 with ⟨e | e, -⟩ | ⟨e | e, -⟩
    · rw [e] at ha; exact absurd ha (by decide)
    · rw [e] at ha; exact absurd ha (by decide)
    · rw [e] at hm; exact absurd hm (by decide)
    · rw [e] at hm; exact absurd hm (by decide)
  refine Or.inr (Or.inr ⟨p, (placed_congr e1 e2 e3 l q τ p).2 hq, Nat.le_refl _,
    fun hx => absurd hx hnp, fun hx => absurd hx hna, fun _ => ?_⟩)
  rw [better_congr e1 e2 e3]
  exact Nat.le_refl _

/-- **What a step of the listing does to a sleeper's place.** Thread
`τ` at place `p` of level `q` of lock `l`, with `better s l q`
threads on the lock's better levels: lendlock_place.lean's `Verdict`
of the step, a pop being the wake's head store (272) for lock `l`, a
link the block's or the move's into a better level (`arrives`), and
the sleeper's own move its unlink by the walk (`movesOf`). -/
theorem place_step (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (hr : Reach prog (init n) s)
    (k : Fin n) (v : Nat) {l q τ p : Nat} (hq : Placed s l q τ p) :
    Verdict (better s l q) (better (step prog s k v) l q) p q (popsOf l s k) (arrives l q s k)
      (movesOf l q τ s k) ((s.cpu k).l "q") ((s.cpu k).l "t") τ
      (Placed (step prog s k v) l q τ) := by
  obtain ⟨s2, hR, hT, -⟩ := view_inv hn hr
  by_cases hN' : 351 ≤ (s.cpu k).pc
  · have e : step prog s k v = s :=
      step_none (by rw [List.getElem?_eq_none_iff, prog_length]; omega)
    rw [e]
    exact Or.inr (Or.inr ⟨p, hq, Nat.le_refl _, fun hx => by unfold popsOf at hx; omega,
      fun hx => by unfold arrives at hx; omega, fun _ => Nat.le_refl _⟩)
  have hN : (s.cpu k).pc < 351 := by omega
  cases ha : aPcs.contains (s.cpu k).pc with
  | true => exact place_stepA hT hR k v hN ha hq
  | false =>
    cases hm : mPcs.contains (s.cpu k).pc with
    | true => exact place_stepM hT hR k v hN hm hq
    | false => exact place_stepQ k v hN ha hm hq

/-! ## The pop takes the first waiter -/

/-- **The pop takes the first waiter.** At the wake's head store the
thread in hand is the first of the lock's waiters, read best level
first and in order within a level. -/
theorem pop_first (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (hr : Reach prog (init n) s)
    (k : Fin n) (hp : (s.cpu k).pc = 272) :
    ∃ rest, waiters s ((s.cpu k).l "l") = (s.cpu k).l "t" :: rest := by
  obtain ⟨s2, hR, -, hr2⟩ := view_inv hn hr
  have hC := hR.cpu k
  have hp2 : (s2.cpu (aI k)).pc = 63 := by rw [hC.apc, hp]; rfl
  have el : (s2.cpu (aI k)).l "l" = (s.cpu k).l "l" := by
    simpa [ρa] using hC.la "l" (by rw [hp]; decide)
  have et : (s2.cpu (aI k)).l "t" = (s.cpu k).l "t" := by
    simpa [ρa] using hC.la "t" (by rw [hp]; decide)
  obtain ⟨rest, e⟩ := Concurrency.Turnstile2.pop_first hn hr2 (aI k) hp2
  rw [el, et, waiters_congr hR.head hR.tnext hR.lts] at e
  exact ⟨rest, e⟩

/-- Each pop finds the better levels of its lock empty. -/
theorem pop_better_empty (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS)
    (hr : Reach prog (init n) s) (k : Fin n) (hp : (s.cpu k).pc = 272) :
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
  have := Concurrency.Turnstile2.pop_better_empty hn hr2 (l := (s.cpu k).l "l")
    (p := (s.cpu k).l "q") (k := aI k) ⟨hp2, el, eq⟩ j hj
  rw [hR.head, hR.lts] at this
  exact this

/-! ## The order, of traces -/

/-- Thread `τ` is on level `q` of lock `l`. -/
def OnLevel (l q τ : Nat) (s : Sys n) : Prop := ∃ p, Placed s l q τ p

theorem _root_.Model.Awaited.cons_inv {P0 : List Instr} {P : Sys n → Prop} {Aw : Sys n → Fin n → Prop} {k : Fin n} {v : Nat}
    {σ : Trace n} {c : Nat} (h : Awaited P0 P Aw s ((k, v) :: σ) c) :
    P s ∧ ∃ c', Awaited P0 P Aw (step P0 s k v) σ c' ∧
      ((Aw s k ∧ c = c' + 1) ∨ (¬ Aw s k ∧ c = c')) := by
  cases h with
  | hit h1 h2 h3 => exact ⟨h1, _, h3, Or.inl ⟨h2, rfl⟩⟩
  | miss h1 h2 h3 => exact ⟨h1, _, h3, Or.inr ⟨h2, rfl⟩⟩

theorem _root_.Model.Awaited.nil_inv {P0 : List Instr} {P : Sys n → Prop}
    {Aw : Sys n → Fin n → Prop} {c : Nat} (h : Awaited P0 P Aw s [] c) : c = 0 := by
  cases h; rfl

/-- **A sleeper at place `p` of level `q`, with `r` threads on better
levels, is taken within `p + r + 1` pops of its lock, and one more
for each arrival at a better level.** While thread `τ` is on level
`q` of lock `l`: the pops of `l` made (`c`) are at most its place,
the threads on better levels and one, and the links made meanwhile
into levels of `l` better than `q` (`a`). With no such arrival it is
the `(p + r + 1)`-th thread popped at the latest. Nothing bounds the
arrivals: a sleeper at a worse level is overtaken by every blocker
at a better one. -/
theorem wake_order (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (l q τ : Nat) :
    ∀ (σ : Trace n) (s : Sys n) (p c a : Nat), Reach prog (init n) s → Placed s l q τ p →
      Awaited prog (OnLevel l q τ) (popsOf l) s σ c →
      Awaited prog (OnLevel l q τ) (arrives l q) s σ a → c ≤ p + better s l q + 1 + a
  | [], _, _, _, _, _, _, hc, _ => by have := hc.nil_inv; omega
  | (k, v) :: σ, s, p, c, a, hr, hq, hc, ha => by
    obtain ⟨-, c', hc', hcc⟩ := hc.cons_inv
    obtain ⟨-, a', ha', haa⟩ := ha.cons_inv
    by_cases hP' : OnLevel l q τ (step prog s k v)
    · rcases place_step hn hr k v hq with ⟨-, -, -, -, -, hno⟩ | ⟨-, hno⟩ | ⟨p', hq', hle, h1, h2, h3⟩
      · obtain ⟨p', hp'⟩ := hP'; exact absurd hp' (hno p')
      · obtain ⟨p', hp'⟩ := hP'; exact absurd hp' (hno p')
      · have ih := wake_order hn l q τ σ _ _ _ _ (hr.next k v) hq' hc' ha'
        rcases hcc with ⟨hpop, rfl⟩ | ⟨-, rfl⟩
        · have hna : ¬ arrives l q s k := fun hx => by
            unfold popsOf at hpop; unfold arrives at hx; omega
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

/-- **First in first out within a level.** While thread `τ` is on
level `q` of lock `l`, at most `p + 1` pops of that level are made,
`p` its place: one for each thread ahead of it and its own, whatever
arrives meanwhile, at this level or any other. Each such pop finds
the better levels empty (`pop_better_empty`). -/
theorem wake_order_level (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (l q τ : Nat) :
    ∀ (σ : Trace n) (s : Sys n) (p c : Nat), Reach prog (init n) s → Placed s l q τ p →
      Awaited prog (OnLevel l q τ) (popsAt l q) s σ c → c ≤ p + 1
  | [], _, _, _, _, _, hc => by have := hc.nil_inv; omega
  | (k, v) :: σ, s, p, c, hr, hq, hc => by
    obtain ⟨-, c', hc', hcc⟩ := hc.cons_inv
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

/-- **A sleeper leaves its level taken by a pop that found it first,
or by its own move.** A thread on level `q` of lock `l` is off it
after a step only if the step was a pop of `l` and the thread was the
first of the lock's waiters (place 0, nothing on a better level; the
popper then holds it to the compare-and-swap, which finds it
BLOCKED: concurrency/lendlock_lists.lean, `wake_finds_blocked`), or
the walk's unlink of that thread, which is followed by its link at
the back of the mover's level (`move_last`). -/
theorem leaves_by (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (hr : Reach prog (init n) s)
    (k : Fin n) (v : Nat) {l q τ p : Nat} (hq : Placed s l q τ p)
    (hno : ¬ OnLevel l q τ (step prog s k v)) :
    (popsOf l s k ∧ (s.cpu k).l "q" = q ∧ (s.cpu k).l "t" = τ ∧ p = 0 ∧ better s l q = 0) ∨
    movesOf l q τ s k := by
  rcases place_step hn hr k v hq with ⟨h1, h2, h3, h4, h5, -⟩ | ⟨hmv, -⟩ | ⟨p', hq', -⟩
  · exact Or.inl ⟨h1, h4, h5, h2, h3⟩
  · exact Or.inr hmv
  · exact absurd ⟨p', hq'⟩ hno

/-! ## A link is at the back -/

/-- **A blocker joins at the tail**: after the block's link (73, 75)
its thread is behind every thread that was on its level. -/
theorem enrol_last (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (hr : Reach prog (init n) s)
    (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 73 ∨ (s.cpu k).pc = 75) :
    Placed (step prog s k v) ((s.cpu k).l "l") ((s.cpu k).l "p") (k.val + 1)
      (level s (s.g "lts" ((s.cpu k).l "l") * Concurrency.Turnstile2.NPRIO + (s.cpu k).l "p")).length := by
  obtain ⟨s2, hR, hT, -⟩ := view_inv hn hr
  have hN : (s.cpu k).pc < 351 := by omega
  have ha : aPcs.contains (s.cpu k).pc = true := by rcases hp with e | e <;> rw [e] <;> decide
  obtain ⟨ins, hi, ho⟩ := allPcs_get tblA hN (by rw [ha]; rfl)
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

/-- **A move joins its new level at the tail**: after the move's
link (208, 210) the thread moved is behind every thread that was on
the level. -/
theorem move_last (hn : n + n ≤ Concurrency.Turnstile2.NTHREADS) (hr : Reach prog (init n) s)
    (k : Fin n) (v : Nat) (hp : (s.cpu k).pc = 208 ∨ (s.cpu k).pc = 210) :
    Placed (step prog s k v) ((s.cpu k).l "l2") ((s.cpu k).l "p") ((s.cpu k).l "o")
      (level s (s.g "lts" ((s.cpu k).l "l2") * Concurrency.Turnstile2.NPRIO + (s.cpu k).l "p")).length := by
  obtain ⟨s2, hR, hT, -⟩ := view_inv hn hr
  have hN : (s.cpu k).pc < 351 := by omega
  have hm : mPcs.contains (s.cpu k).pc = true := by rcases hp with e | e <;> rw [e] <;> decide
  obtain ⟨ins, hi, ho⟩ := allPcs_get tblM hN (by rw [hm]; rfl)
  rw [← progL.2] at hi
  have hpl : ins.plain = true := by
    simp only [mTab, mOK, Bool.and_eq_true] at ho; exact plain_of_ops ho.1.1.1.1
  have hR' : Rel (step prog s k v) (step Concurrency.Turnstile2.prog s2 (mI k) v) :=
    hR.matchM hi hpl ho
  have hC := hR.cpu k
  obtain ⟨W, hL, hC2⟩ := hT.lists
  have hp2 : (s2.cpu (mI k)).pc = 117 ∨ (s2.cpu (mI k)).pc = 119 := by
    rw [hC.mpc]
    rcases hp with e | e
    · exact Or.inl ((phiM_at e (by decide)).trans (by decide))
    · exact Or.inr ((phiM_at e (by decide)).trans (by decide))
  have el : (s2.cpu (mI k)).l "l" = (s.cpu k).l "l2" := by
    simpa [ρm] using hC.lm "l2" (by rcases hp with e | e <;> rw [e] <;> decide)
  have ep : (s2.cpu (mI k)).l "p" = (s.cpu k).l "p" := by
    simpa [ρm] using hC.lm "p" (by rcases hp with e | e <;> rw [e] <;> decide)
  have et : (s2.cpu (mI k)).l "t" = (s.cpu k).l "o" := by
    simpa [ρm] using hC.lm "o" (by rcases hp with e | e <;> rw [e] <;> decide)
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

/-! No `sorry` beneath the theorems. -/

/-- info: 'Concurrency.LendLock.place_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms place_step
/-- info: 'Concurrency.LendLock.pop_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pop_first
/-- info: 'Concurrency.LendLock.pop_better_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pop_better_empty
/-- info: 'Concurrency.LendLock.wake_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wake_order
/-- info: 'Concurrency.LendLock.wake_order_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wake_order_level
/-- info: 'Concurrency.LendLock.leaves_by' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms leaves_by
/-- info: 'Concurrency.LendLock.enrol_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms enrol_last
/-- info: 'Concurrency.LendLock.move_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms move_last

end Concurrency.LendLock
