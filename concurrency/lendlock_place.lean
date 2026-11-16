-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.turnstile2_fifo

/-!
# concurrency/lendlock_place.lean

A sleeper's place in a queue by level, across one step of
concurrency/turnstile2.lean's program (PLAN.md, "G8i"). Proof-only,
over concurrency/turnstile2_fifo.lean; concurrency/lendlock_fifo.lean
reads it across the view as a theorem of concurrency/lendlock.lean's
listing.

turnstile2_fifo.lean's `queued_step` says what a step does to a
sleeper's place in its own level. A queue by level is read best level
first, so a sleeper at place `p` of level `q` also waits for the
threads on the levels better than `q`: `better s l q`, their number.
`place_step` is `queued_step` with that number beside it (`Verdict`).
A step

* that is a pop of the lock (the wake's head store, 63) takes the
  sleeper when `p = 0` and nothing is better; else takes a thread of
  a better level, when there is one (`better` one less, the place
  kept or improved), and only otherwise the head of the sleeper's own
  level (`p` one less): the best level first, and first in first out
  within it;
* that links a thread into a better level of the lock (a block's
  link, 30 and 32, or a move's, 117 and 119: `linksOf`) makes
  `better` one more: the sleeper is overtaken;
* of any other kind raises neither number.

And the sleeper leaves its level in no way but those `queued_step`
names: taken by a pop, or its own move's unlink.

The two definitions read a state's memory and nothing else (`level`
is the `tnext` chain from a head), so they are of any system's
states, and lendlock_fifo.lean states them of the listing's.

No sorry, no axiom beyond the three standard ones.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Concurrency.Turnstile2
open Model

variable {n : Nat} {s : Sys n}

/-! ## Places -/

/-- Thread `τ` is at place `p` of level `q` of lock `l`, the head at
0: the level's list, by `tnext` from its head, has `p` threads before
it. A function of the memory. -/
def Placed (s : Sys n) (l q τ p : Nat) : Prop :=
  q < NPRIO ∧ ∃ pre post, level s (s.g "lts" l * NPRIO + q) = pre ++ τ :: post ∧ pre.length = p

/-- The number of threads on the levels of lock `l` better than `q`:
those a pop of the lock takes before any thread of level `q`. -/
noncomputable def better (s : Sys n) (l q : Nat) : Nat :=
  ((List.range q).map fun j => (level s (s.g "lts" l * NPRIO + j)).length).sum

/-- CPU `k`'s next step is a pop of lock `l`: the wake's head store. -/
def popsLock (l : Nat) (s : Sys n) (k : Fin n) : Prop :=
  (s.cpu k).pc = 63 ∧ (s.cpu k).l "l" = l

/-- CPU `k`'s next step links a thread into a level of lock `l`
better than `q`: a block's link or a move's. -/
def linksOf (l q : Nat) (s : Sys n) (k : Fin n) : Prop :=
  ((s.cpu k).pc = 30 ∨ (s.cpu k).pc = 32 ∨ (s.cpu k).pc = 117 ∨ (s.cpu k).pc = 119) ∧
    (s.cpu k).l "l" = l ∧ (s.cpu k).l "p" < q

theorem placed_iff_queued {W : Nat → List Nat} (hL : ListsOK s W) {l q τ p : Nat} :
    Placed s l q τ p ↔ Queued s l q τ p := by
  constructor
  · rintro ⟨hq, pre, post, e, hlen⟩
    exact ⟨hq, W, hL, pre, post, by rw [← hL.level_eq, e], hlen⟩
  · rintro ⟨hq, W', hL', pre, post, e, hlen⟩
    exact ⟨hq, pre, post, by rw [hL'.level_eq, e], hlen⟩

theorem better_eq {W : Nat → List Nat} (hL : ListsOK s W) (l q : Nat) :
    better s l q = ((List.range q).map fun j => (W (s.g "lts" l * NPRIO + j)).length).sum := by
  unfold better
  congr 1
  apply List.map_congr_left
  intro j _
  simp only [hL.level_eq]

/-! ## Sums over the better levels -/

theorem sum_range_congr {f f' : Nat → Nat} : ∀ q, (∀ j, j < q → f' j = f j) →
    ((List.range q).map f').sum = ((List.range q).map f).sum
  | 0, _ => rfl
  | q + 1, h => by
    rw [List.range_succ, List.map_append, List.map_append, List.sum_append, List.sum_append,
      sum_range_congr q (fun j hj => h j (by omega))]
    simp [h q (by omega)]

/-- One term changed. -/
theorem sum_range_one {f f' : Nat → Nat} {j0 : Nat} : ∀ q, j0 < q →
    (∀ j, j < q → j ≠ j0 → f' j = f j) →
    ((List.range q).map f').sum + f j0 = ((List.range q).map f).sum + f' j0
  | 0, h, _ => by omega
  | q + 1, hj, h => by
    rw [List.range_succ, List.map_append, List.map_append, List.sum_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    by_cases e : j0 = q
    · subst e
      have := sum_range_congr (f := f) (f' := f') j0 (fun j hj' => h j (by omega) (by omega))
      omega
    · have := sum_range_one (f := f) (f' := f') (j0 := j0) q (by omega)
        (fun j hj' hne => h j (by omega) hne)
      have := h q (by omega) (fun e' => e e'.symm)
      omega

theorem sum_range_le {f f' : Nat → Nat} : ∀ q, (∀ j, j < q → f' j ≤ f j) →
    ((List.range q).map f').sum ≤ ((List.range q).map f).sum
  | 0, _ => Nat.le_refl _
  | q + 1, h => by
    rw [List.range_succ, List.map_append, List.map_append, List.sum_append, List.sum_append]
    have := sum_range_le (f := f) (f' := f') q (fun j hj => h j (by omega))
    have := h q (by omega)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    omega

theorem sum_range_zero {f : Nat → Nat} : ∀ q, (∀ j, j < q → f j = 0) →
    ((List.range q).map f).sum = 0
  | 0, _ => rfl
  | q + 1, h => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_range_zero q (fun j hj => h j (by omega))]
    simp [h q (by omega)]

/-! ## Which lock and level an index is -/

/-- An index of a turnstile a lock names, read as a level of lock
`l`'s: the lock is `l` and the level the same (`ltsInj`). -/
theorem idx_lock {W : Nat → List Nat} (hL : ListsOK s W) {lk u x l j : Nat}
    (hts : s.g "lts" lk = u) (hu : u ≠ 0) (hx : x < NPRIO) (hj : j < NPRIO)
    (hi : u * NPRIO + x = s.g "lts" l * NPRIO + j) : lk = l ∧ x = j := by
  simp only [NPRIO] at hx hj hi
  have e1 : u = s.g "lts" l := by omega
  exact ⟨hL.ltsInj _ _ (by rw [hts]; exact hu) (by rw [hts, e1]), by omega⟩

/-! ## The better levels across a step -/

/-- What a step does to the number of threads on the levels of lock
`l` better than `q`, while level `q` holds a thread. -/
theorem better_step (h : Inv s) {W W' : Nat → List Nat} (hL : ListsOK s W)
    (hC : ∀ c, CpuOK s.g W (s.cpu c)) (k : Fin n) (v : Nat)
    (hL' : ListsOK (step prog s k v) W') {l q τ : Nat} (hq : q < NPRIO)
    (hm : τ ∈ W (s.g "lts" l * NPRIO + q)) :
    (popsLock l s k →
      ((s.cpu k).l "q" < q ∧ better (step prog s k v) l q + 1 = better s l q) ∨
      ((s.cpu k).l "q" = q ∧ better s l q = 0 ∧ better (step prog s k v) l q = 0)) ∧
    (linksOf l q s k → better (step prog s k v) l q = better s l q + 1) ∧
    (¬ linksOf l q s k → better (step prog s k v) l q ≤ better s l q) := by
  have hI : (step prog s k v).g "lts" l = s.g "lts" l := lts_keep_level hL hC k v hq hm
  have eB : better s l q =
      ((List.range q).map fun j => (W (s.g "lts" l * NPRIO + j)).length).sum := better_eq hL l q
  have eB' : better (step prog s k v) l q =
      ((List.range q).map fun j => (fifoAfter s k W (s.g "lts" l * NPRIO + j)).length).sum := by
    rw [better_eq hL' l q, hI]
    congr 1
    apply List.map_congr_left
    intro j _
    simp only [fifo_step h hL hC k v hL']
  rw [eB, eB']
  -- the kinds of step, by pc
  by_cases hlk : (s.cpu k).pc = 30 ∨ (s.cpu k).pc = 32 ∨ (s.cpu k).pc = 117 ∨ (s.cpu k).pc = 119
  · -- a link at `iP`
    obtain ⟨hts, hts0⟩ := (hC k).tsActive (by omega)
    have hpr := (hC k).pRange (by omega)
    have hlen : ∀ i, (fifoAfter s k W i).length =
        (W i).length + if iP (s.cpu k) = i then 1 else 0 := by
      intro i
      unfold fifoAfter
      by_cases e : iP (s.cpu k) = i
      · rcases (by omega : ((s.cpu k).pc = 30 ∨ (s.cpu k).pc = 32) ∨
            ((s.cpu k).pc = 117 ∨ (s.cpu k).pc = 119)) with h1 | h1
        · simp [e, h1]
        · have h2 : ¬ ((s.cpu k).pc = 30 ∨ (s.cpu k).pc = 32) := by omega
          simp [e, h1, h2]
      · have h3 : ¬ ((s.cpu k).pc = 63 ∨ (s.cpu k).pc = 106 ∨ (s.cpu k).pc = 108) := by omega
        simp [e, h3]
    refine ⟨fun hpop => by unfold popsLock at hpop; omega, fun hlo => ?_, fun hno => ?_⟩
    · obtain ⟨-, hll, hpl⟩ := hlo
      have hidx : iP (s.cpu k) = s.g "lts" l * NPRIO + (s.cpu k).l "p" := by
        unfold iP; rw [← hll, hts]
      have := sum_range_one (f := fun j => (W (s.g "lts" l * NPRIO + j)).length)
        (f' := fun j => (fifoAfter s k W (s.g "lts" l * NPRIO + j)).length) q hpl
        (fun j _ hne => by
          simp only [hlen]
          have : ¬ iP (s.cpu k) = s.g "lts" l * NPRIO + j := by rw [hidx]; omega
          simp [this])
      have e1 : (fifoAfter s k W (s.g "lts" l * NPRIO + (s.cpu k).l "p")).length =
          (W (s.g "lts" l * NPRIO + (s.cpu k).l "p")).length + 1 := by
        rw [hlen, hidx]; simp
      omega
    · apply Nat.le_of_eq
      apply sum_range_congr
      intro j hj
      simp only [hlen]
      have : ¬ iP (s.cpu k) = s.g "lts" l * NPRIO + j := fun e => by
        obtain ⟨e1, e2⟩ := idx_lock hL hts hts0 hpr (by omega) e
        exact hno ⟨hlk, e1, by omega⟩
      simp [this]
  have hnl : ¬ linksOf l q s k := fun hx => hlk hx.1
  have hn1 : ¬ ((s.cpu k).pc = 30 ∨ (s.cpu k).pc = 32) := by omega
  have hn2 : ¬ ((s.cpu k).pc = 117 ∨ (s.cpu k).pc = 119) := by omega
  by_cases hcut : (s.cpu k).pc = 63 ∨ (s.cpu k).pc = 106 ∨ (s.cpu k).pc = 108
  · -- an unlink at `iQ`
    obtain ⟨hts, -⟩ := (hC k).tsActive (by omega)
    have hfa : ∀ i, fifoAfter s k W i =
        if iQ (s.cpu k) = i then (W i).erase ((s.cpu k).l "t") else W i := by
      intro i
      unfold fifoAfter
      simp [hn1, hn2, hcut]
    have hle : ∀ j, (fifoAfter s k W (s.g "lts" l * NPRIO + j)).length ≤
        (W (s.g "lts" l * NPRIO + j)).length := by
      intro j
      rw [hfa]
      split
      · exact List.length_erase_le
      · exact Nat.le_refl _
    refine ⟨fun hpop => ?_, fun hlo => absurd hlo hnl, fun _ => sum_range_le q (fun j _ => hle j)⟩
    obtain ⟨h63, hll⟩ := hpop
    obtain ⟨ht0, -, hhd⟩ := (hC k).found (by omega)
    have hbelow := (hC k).below (by omega)
    have hidx : iQ (s.cpu k) = s.g "lts" l * NPRIO + (s.cpu k).l "q" := by
      unfold iQ; rw [← hll, hts]
    have hempty : ∀ j, j < (s.cpu k).l "q" → W (s.g "lts" l * NPRIO + j) = [] := by
      intro j hj
      have hch := hL.chain (s.g "lts" l * NPRIO + j)
      have e0 := hbelow j hj
      rw [hts.symm, hll] at e0
      rw [e0] at hch
      exact hch.zero
    have hqle : (s.cpu k).l "q" ≤ q := by
      rcases Nat.lt_or_ge q ((s.cpu k).l "q") with hlt | hge
      · rw [hempty q hlt] at hm; simp at hm
      · exact hge
    rcases Nat.lt_or_ge ((s.cpu k).l "q") q with hlt | hge
    · left
      refine ⟨hlt, ?_⟩
      have htm : (s.cpu k).l "t" ∈ W (s.g "lts" l * NPRIO + (s.cpu k).l "q") := by
        have hch := hL.chain (iQ (s.cpu k))
        rw [hhd, hidx] at hch
        exact hch.head_mem ht0
      have := sum_range_one (f := fun j => (W (s.g "lts" l * NPRIO + j)).length)
        (f' := fun j => (fifoAfter s k W (s.g "lts" l * NPRIO + j)).length) q hlt
        (fun j _ hne => by
          simp only [hfa]
          have : ¬ iQ (s.cpu k) = s.g "lts" l * NPRIO + j := by rw [hidx]; omega
          simp [this])
      have e1 : (fifoAfter s k W (s.g "lts" l * NPRIO + (s.cpu k).l "q")).length + 1 =
          (W (s.g "lts" l * NPRIO + (s.cpu k).l "q")).length := by
        have := List.length_pos_of_mem htm
        rw [hfa, hidx]
        simp [List.length_erase_of_mem htm] <;> omega
      omega
    · right
      have hqq : (s.cpu k).l "q" = q := by omega
      refine ⟨hqq, sum_range_zero q (fun j hj => by
        simp only [hempty j (by omega), List.length_nil]), ?_⟩
      apply sum_range_zero
      intro j hj
      have := hle j
      rw [hempty j (by omega)] at this
      simpa using this
  · -- no list changes
    have hsame : ∀ i, fifoAfter s k W i = W i := fun i => fifoAfter_same (by omega)
    refine ⟨fun hpop => by unfold popsLock at hpop; omega, fun hlo => absurd hlo hnl, fun _ => ?_⟩
    apply Nat.le_of_eq
    apply sum_range_congr
    intro j _
    simp only [hsame]

/-! ## A sleeper's place across a step -/

/-- **What a step leaves of a place**, the step's kind given: `pop`,
a pop of the lock, from level `kq`, of thread `kt`; `link`, a link
into a better level of the lock; `mov`, the sleeper's own move's
unlink. `B` and `B'` are the threads on better levels before and
after, `p` the place before, `pl'` the places after. Either the
sleeper is off its level, taken by a pop that found it first or
unlinked by its own move; or it is on it at a place no worse, a pop
having taken a thread of a better level if there was one and else the
head of its own, a link having made `B` one more, and any other step
having raised neither number. -/
def Verdict (B B' p q : Nat) (pop link mov : Prop) (kq kt τ : Nat) (pl' : Nat → Prop) : Prop :=
  (pop ∧ p = 0 ∧ B = 0 ∧ kq = q ∧ kt = τ ∧ ∀ p', ¬ pl' p') ∨
  (mov ∧ ∀ p', ¬ pl' p') ∨
  (∃ p', pl' p' ∧ p' ≤ p ∧
    (pop → (kq < q ∧ B' + 1 = B) ∨ (kq = q ∧ B = 0 ∧ B' = 0 ∧ p' + 1 = p)) ∧
    (link → B' = B + 1) ∧ (¬ link → B' ≤ B))

/-- The verdict in other words: the numbers equal, the kinds
equivalent, the popper's locals equal at a pop. -/
theorem Verdict.congr {B B' B1 B1' p q : Nat} {pop link mov pop1 link1 mov1 : Prop}
    {kq kt kq1 kt1 τ : Nat} {pl' pl1 : Nat → Prop}
    (hv : Verdict B B' p q pop link mov kq kt τ pl') (eB : B = B1) (eB' : B' = B1')
    (hpop : pop1 ↔ pop) (hlink : link1 ↔ link) (hmov : mov → mov1)
    (hkq : pop → kq = kq1) (hkt : pop → kt = kt1) (hpl : ∀ p', pl' p' ↔ pl1 p') :
    Verdict B1 B1' p q pop1 link1 mov1 kq1 kt1 τ pl1 := by
  subst eB; subst eB'
  rcases hv with ⟨a, b, c, d, e, f⟩ | ⟨a, f⟩ | ⟨p', a, b, c, d, e⟩
  · exact Or.inl ⟨hpop.2 a, b, c, by rw [← hkq a]; exact d, by rw [← hkt a]; exact e,
      fun p' hp' => f p' ((hpl p').2 hp')⟩
  · exact Or.inr (Or.inl ⟨hmov a, fun p' hp' => f p' ((hpl p').2 hp')⟩)
  · refine Or.inr (Or.inr ⟨p', (hpl p').1 a, b, fun hp1 => ?_, fun hl1 => d (hlink.1 hl1),
      fun hl1 => e (fun hl => hl1 (hlink.2 hl))⟩)
    have hp := hpop.1 hp1
    rw [← hkq hp]; exact c hp

/-- **What a step does to a sleeper's place in a queue by level.**
Thread `τ` at place `p` of level `q` of lock `l`, with `better s l q`
threads on the lock's better levels: the step's `Verdict`. -/
theorem place_step (h : Inv s) (k : Fin n) (v : Nat) {l q τ p : Nat} (hq : Placed s l q τ p) :
    Verdict (better s l q) (better (step prog s k v) l q) p q (popsLock l s k) (linksOf l q s k)
      (movesOf l q τ s k) ((s.cpu k).l "q") ((s.cpu k).l "t") τ
      (Placed (step prog s k v) l q τ) := by
  obtain ⟨W, hL, hC⟩ := h.lists
  obtain ⟨W', hL', -⟩ := (inv_step s k v h).lists
  have hQ : Queued s l q τ p := (placed_iff_queued hL).1 hq
  have hm : τ ∈ W (s.g "lts" l * NPRIO + q) := by
    obtain ⟨-, pre, post, e, -⟩ := hq
    rw [← hL.level_eq, e]; simp
  obtain ⟨b1, b2, b3⟩ := better_step h hL hC k v hL' hq.1 hm
  have back : ∀ p', Queued (step prog s k v) l q τ p' → Placed (step prog s k v) l q τ p' :=
    fun p' hp' => (placed_iff_queued hL').2 hp'
  have gone : (∀ m', ¬ Queued (step prog s k v) l q τ m') →
      ∀ p', ¬ Placed (step prog s k v) l q τ p' :=
    fun hno p' hp' => hno p' ((placed_iff_queued hL').1 hp')
  rcases queued_step h k v hQ with ⟨hnp, ⟨m', hle, hq'⟩ | ⟨hmv, hno⟩⟩ | ⟨hpop, hp0, hq'⟩ |
    ⟨hpop, hp0, ht, hno⟩
  · refine Or.inr (Or.inr ⟨m', back _ hq', hle, fun hpl => ?_, b2, b3⟩)
    rcases b1 hpl with hb | ⟨e, -, -⟩
    · exact Or.inl hb
    · exact absurd ⟨hpl.1, hpl.2, e⟩ hnp
  · exact Or.inr (Or.inl ⟨hmv, gone hno⟩)
  · refine Or.inr (Or.inr ⟨p - 1, back _ hq', by omega, fun hpl => ?_, b2, b3⟩)
    rcases b1 hpl with ⟨hlt, -⟩ | ⟨e, z1, z2⟩
    · have := hpop.2.2; omega
    · exact Or.inr ⟨e, z1, z2, by omega⟩
  · have hpl : popsLock l s k := ⟨hpop.1, hpop.2.1⟩
    rcases b1 hpl with ⟨hlt, -⟩ | ⟨e, z1, -⟩
    · have := hpop.2.2; omega
    · exact Or.inl ⟨hpl, hp0, z1, e, ht, gone hno⟩

/-- info: 'Concurrency.Turnstile2.place_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms place_step

end Concurrency.Turnstile2
