-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Sem
import model.Chain

/-!
# vm/kva_region_list.lean

The region allocator's two structures with no program in sight: the
extent list as a chain of records, and the list of intervals the
records stand for. vm/kva_region_inv.lean runs the program's sections
to an explicit memory and closes each with one lemma from each half.

Chains. `Seg R h A m` is a path from `h` through the nodes `A` that
arrives at `m`; a chain over `A ++ B` is a segment over `A` and a
chain over `B` (`Chain.split`, `Seg.chain`). `Struct g L P` is the
free list and the pool as chains of `g` with no record on both or
twice. One lemma per shape the program writes: a record unlinked at
the head or in the middle and pushed on the pool (`unlink_head`,
`unlink_mid`), a record popped from the pool and linked at the head
or in the middle (`link_head`, `link_mid`), a record pushed on the
pool (`donate`), and the stores to a record's base and size, which
change no chain (`set_data`).

Intervals. A record stands for `(base, pages)`. `Ivs I` says of the
list in address order: each is a run of the area, and each ends
strictly below the next, so no two are adjacent. `AbsOK I V` adds the
CPUs' views: each held run is a run of the area, meets no interval of
`I` and no other held run. One lemma per thing an allocation or a
free does to the intervals: `take_low` and `take_all` (first fit's
two outcomes), `join_both`, `join_below`, `join_above` and
`insert` (the four outcomes of a free), and `drop` (the pool-empty
path: the run is neither free nor held).
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
-- omega over a page's 4096 bytes runs deeper than the default
set_option maxRecDepth 20000

namespace VM.KvaRegion
open Model

/-! ## Segments -/

/-- Following `R` from `h` visits exactly `A` and arrives at `m`. -/
inductive Seg (R : Nat → Nat → Prop) : Nat → List Nat → Nat → Prop
  | nil {m : Nat} : Seg R m [] m
  | cons {h h' m : Nat} {L : List Nat} : h ≠ 0 → R h h' → Seg R h' L m → Seg R h (h :: L) m

theorem Seg.chain {R : Nat → Nat → Prop} {h m : Nat} {A B : List Nat}
    (hs : Seg R h A m) (hc : Chain R m B) : Chain R h (A ++ B) := by
  induction hs with
  | nil => simpa using hc
  | cons h0 hr _ ih => exact .cons h0 hr (ih hc)

theorem _root_.Model.Chain.split {R : Nat → Nat → Prop} {A : List Nat} {h : Nat} {B : List Nat}
    (hc : Chain R h (A ++ B)) : ∃ m, Seg R h A m ∧ Chain R m B := by
  induction A generalizing h with
  | nil => exact ⟨h, .nil, by simpa using hc⟩
  | cons a A ih =>
    rw [List.cons_append] at hc
    cases hc with
    | cons h0 hr hc' =>
      obtain ⟨m, hs, hb⟩ := ih hc'
      exact ⟨m, .cons h0 hr hs, hb⟩

/-- A chain over `a :: L` starts at `a`. -/
theorem _root_.Model.Chain.cons_inv {R : Nat → Nat → Prop} {h a : Nat} {L : List Nat}
    (hc : Chain R h (a :: L)) : h = a ∧ a ≠ 0 ∧ ∃ h', R a h' ∧ Chain R h' L := by
  generalize hl : a :: L = M at hc
  cases hc with
  | nil => cases hl
  | cons h0 hr hc' =>
    cases hl
    exact ⟨rfl, h0, _, hr, hc'⟩

/-- A chain over no nodes starts at 0. -/
theorem _root_.Model.Chain.nil_inv {R : Nat → Nat → Prop} {h : Nat} (hc : Chain R h []) : h = 0 := by
  generalize hl : ([] : List Nat) = M at hc
  cases hc with
  | nil => rfl
  | cons _ _ _ => cases hl

theorem Seg.snoc {R : Nat → Nat → Prop} {h p m : Nat} {A : List Nat}
    (hs : Seg R h A p) (hp : p ≠ 0) (hr : R p m) : Seg R h (A ++ [p]) m := by
  induction hs with
  | nil => exact .cons hp hr .nil
  | cons h0 hr' _ ih => exact .cons h0 hr' (ih hp hr)

theorem Seg.unsnoc {R : Nat → Nat → Prop} : ∀ {A : List Nat} {h p m : Nat},
    Seg R h (A ++ [p]) m → Seg R h A p ∧ p ≠ 0 ∧ R p m
  | [], h, p, m, hs => by
      cases hs with
      | cons h0 hr hs' => cases hs'; exact ⟨.nil, h0, hr⟩
  | a :: A, h, p, m, hs => by
      rw [List.cons_append] at hs
      cases hs with
      | cons h0 hr hs' =>
        obtain ⟨h1, h2, h3⟩ := Seg.unsnoc hs'
        exact ⟨.cons h0 hr h1, h2, h3⟩

theorem Seg.congr_on {R R' : Nat → Nat → Prop} {h m : Nat} {A : List Nat}
    (hs : Seg R h A m) (he : ∀ a, a ∈ A → ∀ b, R a b ↔ R' a b) : Seg R' h A m := by
  induction hs with
  | nil => exact .nil
  | cons h0 hr _ ih =>
    exact .cons h0 ((he _ (List.mem_cons.2 (Or.inl rfl)) _).1 hr)
      (ih fun a ha b => he a (List.mem_cons.2 (Or.inr ha)) b)

/-! ## The link word -/

/-- The successor of a record: its link word. -/
def Nxt (g : Store) (a b : Nat) : Prop := g "next" a = b

/-- A chain survives a change of memory that leaves its nodes' links
alone. -/
theorem _root_.Model.Chain.frame {g g' : Store} {h : Nat} {L : List Nat} (hc : Chain (Nxt g) h L)
    (he : ∀ a, a ∈ L → g' "next" a = g "next" a) : Chain (Nxt g') h L :=
  hc.congr_on fun a ha b => by simp [Nxt, he a ha]

theorem Seg.frame {g g' : Store} {h m : Nat} {A : List Nat} (hs : Seg (Nxt g) h A m)
    (he : ∀ a, a ∈ A → g' "next" a = g "next" a) : Seg (Nxt g') h A m :=
  hs.congr_on fun a ha b => by simp [Nxt, he a ha]

/-! ## The two lists -/

/-- The free extents `L` from `head` and the unused records `P` from
`pool`, as chains through `next`, no record on both or twice. -/
structure Struct (g : Store) (L P : List Nat) : Prop where
  chL : Chain (Nxt g) (g "head" 0) L
  chP : Chain (Nxt g) (g "pool" 0) P
  nd  : (L ++ P).Nodup

/-- Memory that agrees on the three words the lists are made of. -/
theorem Struct.congr {g g' : Store} {L P : List Nat} (h : Struct g L P)
    (hn : ∀ a, g' "next" a = g "next" a) (hh : g' "head" 0 = g "head" 0)
    (hp : g' "pool" 0 = g "pool" 0) : Struct g' L P :=
  ⟨hh ▸ h.chL.frame fun a _ => hn a, hp ▸ h.chP.frame fun a _ => hn a, h.nd⟩

/-- A store to a record's base or size, or to the count, changes no
list. -/
theorem Struct.set_data {g : Store} {L P : List Nat} (h : Struct g L P) (x : String) (i v : Nat)
    (hx : x = "base" ∨ x = "np" ∨ x = "nfree") : Struct (g.set x i v) L P := by
  apply h.congr <;> rcases hx with rfl | rfl | rfl <;> simp [Store.set_def]

/-- The record at the head of the free list is unlinked and pushed on
the pool. -/
theorem Struct.unlink_head {g : Store} {hit : Nat} {post P : List Nat}
    (h : Struct g (hit :: post) P) {nxv pf : Nat} (hnx : nxv = g "next" hit)
    (hpf : pf = g "pool" 0) :
    Struct (((g.set "head" 0 nxv).set "next" hit pf).set "pool" 0 hit) post (hit :: P) := by
  obtain ⟨hL, hP, nd⟩ := h
  simp only [List.cons_append, List.nodup_cons, List.mem_append, not_or] at nd
  obtain ⟨⟨hnp, hnP⟩, nd2⟩ := nd
  obtain ⟨hh, h0, h', hr, hc⟩ := hL.cons_inv
  have hr' : g "next" hit = h' := hr
  refine ⟨?_, ?_, ?_⟩
  · have e : (((g.set "head" 0 nxv).set "next" hit pf).set "pool" 0 hit) "head" 0 = h' := by
      simp [Store.set_def, hnx, hr']
    rw [e]
    refine hc.frame fun a ha => ?_
    have : a ≠ hit := fun e => hnp (e ▸ ha)
    simp [Store.set_def, this]
  · have e : (((g.set "head" 0 nxv).set "next" hit pf).set "pool" 0 hit) "pool" 0 = hit := by
      simp [Store.set_def]
    rw [e]
    refine .cons h0 (by simp [Nxt, Store.set_def] <;> rfl) ?_
    rw [hpf]
    refine hP.frame fun a ha => ?_
    have : a ≠ hit := fun e => hnP (e ▸ ha)
    simp [Store.set_def, this]
  · simp only [List.nodup_append, List.nodup_cons, List.mem_cons] at nd2 ⊢
    refine ⟨nd2.1, ⟨hnP, nd2.2.1⟩, ?_⟩
    intro a ha b hb
    rcases hb with rfl | hb
    · exact fun e => hnp (e ▸ ha)
    · exact nd2.2.2 a ha b hb

/-- A list with `x` in the middle has no repeats iff `x` is in neither
part and the parts together have none. -/
theorem nd_mid {A B : List Nat} {x : Nat} :
    (A ++ x :: B).Nodup ↔ x ∉ A ∧ x ∉ B ∧ (A ++ B).Nodup := by
  rw [List.perm_middle.nodup_iff, List.nodup_cons, List.mem_append, not_or, and_assoc]

/-- The record after `prev` is unlinked and pushed on the pool. -/
theorem Struct.unlink_mid {g : Store} {prev hit : Nat} {A post P : List Nat}
    (h : Struct g (A ++ prev :: hit :: post) P) {nxv pf : Nat} (hnx : nxv = g "next" hit)
    (hpf : pf = g "pool" 0) :
    Struct (((g.set "next" prev nxv).set "next" hit pf).set "pool" 0 hit)
      (A ++ prev :: post) (hit :: P) := by
  obtain ⟨hL, hP, nd⟩ := h
  have e1 : (A ++ prev :: hit :: post) ++ P = (A ++ [prev]) ++ hit :: (post ++ P) := by simp
  rw [e1, nd_mid] at nd
  obtain ⟨hh1, hh2, nd1⟩ := nd
  have e2 : (A ++ [prev]) ++ (post ++ P) = A ++ prev :: (post ++ P) := by simp
  have nd2 := nd1
  rw [e2, nd_mid] at nd2
  obtain ⟨hp1, hp2, -⟩ := nd2
  simp only [List.mem_append, List.mem_singleton, not_or] at hh1 hh2 hp2
  obtain ⟨m, hs, hb⟩ := hL.split
  obtain ⟨rfl, hp0, h1, hr1, hb1⟩ := hb.cons_inv
  obtain ⟨rfl, hh0, h2, hr2, hb2⟩ := hb1.cons_inv
  have hr2' : g "next" h1 = h2 := hr2
  have hne : m ≠ h1 := fun e => hh1.2 e.symm
  refine ⟨?_, ?_, ?_⟩
  · have e : (((g.set "next" m nxv).set "next" h1 pf).set "pool" 0 h1) "head" 0 = g "head" 0 := by
      simp [Store.set_def]
    rw [e]
    refine (hs.frame fun a ha => ?_).chain (.cons hp0 ?_ (hb2.frame fun a ha => ?_))
    · have h1' : a ≠ m := fun e => hp1 (e ▸ ha)
      have h2' : a ≠ h1 := fun e => hh1.1 (e ▸ ha)
      simp [Store.set_def, h1', h2']
    · simp [Nxt, Store.set_def, hne, hnx, hr2']
    · have h1' : a ≠ m := fun e => hp2.1 (e ▸ ha)
      have h2' : a ≠ h1 := fun e => hh2.1 (e ▸ ha)
      simp [Store.set_def, h1', h2']
  · have e : (((g.set "next" m nxv).set "next" h1 pf).set "pool" 0 h1) "pool" 0 = h1 := by
      simp [Store.set_def]
    rw [e]
    refine .cons hh0 (by simp [Nxt, Store.set_def] <;> rfl) ?_
    rw [hpf]
    refine hP.frame fun a ha => ?_
    have h1' : a ≠ m := fun e => hp2.2 (e ▸ ha)
    have h2' : a ≠ h1 := fun e => hh2.2 (e ▸ ha)
    simp [Store.set_def, h1', h2']
  · rw [nd_mid]
    refine ⟨?_, hh2.2, by simpa using nd1⟩
    simp only [List.mem_append, List.mem_cons, not_or]
    exact ⟨hh1.1, fun e => hne e.symm, hh2.1⟩

/-- The pool's first record becomes the first free extent. -/
theorem Struct.link_head {g : Store} {e : Nat} {L P : List Nat}
    (h : Struct g L (e :: P)) {pf nx : Nat} (hpf : pf = g "next" e) (hnx : nx = g "head" 0)
    (va n : Nat) :
    Struct (((((g.set "pool" 0 pf).set "base" e va).set "np" e n).set "next" e nx).set "head" 0 e)
      (e :: L) P := by
  obtain ⟨hL, hP, nd⟩ := h
  rw [nd_mid] at nd
  obtain ⟨heL, heP, nd1⟩ := nd
  obtain ⟨he, he0, h1, hr1, hb1⟩ := hP.cons_inv
  have hr1' : g "next" e = h1 := hr1
  refine ⟨?_, ?_, ?_⟩
  · have e1 : (((((g.set "pool" 0 pf).set "base" e va).set "np" e n).set "next" e nx).set "head" 0 e)
        "head" 0 = e := by simp [Store.set_def]
    rw [e1]
    refine .cons he0 (by simp [Nxt, Store.set_def] <;> rfl) ?_
    rw [hnx]
    refine hL.frame fun a ha => ?_
    have h1' : a ≠ e := fun e' => heL (e' ▸ ha)
    simp [Store.set_def, h1']
  · have e1 : (((((g.set "pool" 0 pf).set "base" e va).set "np" e n).set "next" e nx).set "head" 0 e)
        "pool" 0 = h1 := by simp [Store.set_def, hpf, hr1']
    rw [e1]
    refine hb1.frame fun a ha => ?_
    have h1' : a ≠ e := fun e' => heP (e' ▸ ha)
    simp [Store.set_def, h1']
  · simpa [List.nodup_cons, heL, heP] using nd1

/-- The pool's first record becomes the free extent after `prev`. -/
theorem Struct.link_mid {g : Store} {prev e : Nat} {A B P : List Nat}
    (h : Struct g (A ++ prev :: B) (e :: P)) {pf nx : Nat} (hpf : pf = g "next" e)
    (hnx : nx = g "next" prev) (va n : Nat) :
    Struct (((((g.set "pool" 0 pf).set "base" e va).set "np" e n).set "next" e nx).set "next" prev e)
      (A ++ prev :: e :: B) P := by
  obtain ⟨hL, hP, nd⟩ := h
  have nd0 := nd
  rw [nd_mid] at nd
  obtain ⟨heL, heP, nd1⟩ := nd
  have e2 : (A ++ prev :: B) ++ P = A ++ prev :: (B ++ P) := by simp
  have nd2 := nd1
  rw [e2, nd_mid] at nd2
  obtain ⟨hp1, hp2, -⟩ := nd2
  simp only [List.mem_append, List.mem_cons, not_or] at heL hp2
  obtain ⟨he, he0, h1, hr1, hb1⟩ := hP.cons_inv
  have hr1' : g "next" e = h1 := hr1
  obtain ⟨m, hs, hb⟩ := hL.split
  obtain ⟨rfl, hp0, h2, hr2, hb2⟩ := hb.cons_inv
  have hr2' : g "next" m = h2 := hr2
  have hne : e ≠ m := heL.2.1
  refine ⟨?_, ?_, ?_⟩
  · have e1 : (((((g.set "pool" 0 pf).set "base" e va).set "np" e n).set "next" e nx).set "next" m e)
        "head" 0 = g "head" 0 := by simp [Store.set_def]
    rw [e1]
    refine (hs.frame fun a ha => ?_).chain
      (.cons hp0 (by simp [Nxt, Store.set_def] <;> rfl) (.cons he0 ?_ (hb2.frame fun a ha => ?_)))
    · have h1' : a ≠ m := fun e' => hp1 (e' ▸ ha)
      have h2' : a ≠ e := fun e' => heL.1 (e' ▸ ha)
      simp [Store.set_def, h1', h2']
    · simp [Nxt, Store.set_def, hne, hnx, hr2']
    · have h1' : a ≠ m := fun e' => hp2.1 (e' ▸ ha)
      have h2' : a ≠ e := fun e' => heL.2.2 (e' ▸ ha)
      simp [Store.set_def, h1', h2']
  · have e1 : (((((g.set "pool" 0 pf).set "base" e va).set "np" e n).set "next" e nx).set "next" m e)
        "pool" 0 = h1 := by simp [Store.set_def, hpf, hr1']
    rw [e1]
    refine hb1.frame fun a ha => ?_
    have h1' : a ≠ m := fun e' => hp2.2 (e' ▸ ha)
    have h2' : a ≠ e := fun e' => heP (e' ▸ ha)
    simp [Store.set_def, h1', h2']
  · have e3 : (A ++ m :: e :: B) ++ P = (A ++ [m]) ++ e :: (B ++ P) := by simp
    rw [e3, nd_mid]
    refine ⟨?_, ?_, by simpa using nd1⟩
    · simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨heL.1, heL.2.1⟩
    · simp only [List.mem_append, not_or]; exact ⟨heL.2.2, heP⟩

/-- A record on neither list is pushed on the pool. -/
theorem Struct.donate {g : Store} {e : Nat} {L P : List Nat} (h : Struct g L P)
    (he0 : e ≠ 0) (heL : e ∉ L) (heP : e ∉ P) {pf : Nat} (hpf : pf = g "pool" 0) :
    Struct ((g.set "next" e pf).set "pool" 0 e) L (e :: P) := by
  obtain ⟨hL, hP, nd⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · have e1 : ((g.set "next" e pf).set "pool" 0 e) "head" 0 = g "head" 0 := by simp [Store.set_def]
    rw [e1]
    refine hL.frame fun a ha => ?_
    have h1' : a ≠ e := fun e' => heL (e' ▸ ha)
    simp [Store.set_def, h1']
  · have e1 : ((g.set "next" e pf).set "pool" 0 e) "pool" 0 = e := by simp [Store.set_def]
    rw [e1]
    refine .cons he0 (by simp [Nxt, Store.set_def] <;> rfl) ?_
    rw [hpf]
    refine hP.frame fun a ha => ?_
    have h1' : a ≠ e := fun e' => heP (e' ▸ ha)
    simp [Store.set_def, h1']
  · rw [nd_mid]; exact ⟨heL, heP, nd⟩

/-! ## Intervals -/

/-- The area's first address and the one past its last
(arch/x86_64/boot/layout.h: KVA_BASE, KVA_BASE + KVA_SIZE). -/
scoped notation "KBASE" => (0xffff808000000000 : Nat)
scoped notation "KEND" => (0xffff810000000000 : Nat)

/-- `(va, pages)` is a run of the area: not empty, inside it, page
aligned. -/
def RunOK (r : Nat × Nat) : Prop :=
  1 ≤ r.2 ∧ KBASE ≤ r.1 ∧ r.1 + r.2 * 4096 ≤ KEND ∧ r.1 % 4096 = 0
/-- Two runs share no page. -/
def Dj (a b : Nat × Nat) : Prop := a.1 + a.2 * 4096 ≤ b.1 ∨ b.1 + b.2 * 4096 ≤ a.1
/-- `a` ends strictly below `b`: neither overlapping nor adjacent. -/
def Below (a b : Nat × Nat) : Prop := a.1 + a.2 * 4096 < b.1

theorem Dj.symm {a b : Nat × Nat} (h : Dj a b) : Dj b a := Or.symm h

/-- The free intervals in address order: runs of the area, each
strictly below the next. -/
structure Ivs (I : List (Nat × Nat)) : Prop where
  ok : ∀ i, i ∈ I → RunOK i
  sorted : I.Pairwise Below

theorem pw_replace {α : Type} {R : α → α → Prop} {A B : List α} {x x' : α}
    (h : (A ++ x :: B).Pairwise R) (ha : ∀ a, a ∈ A → R a x → R a x')
    (hb : ∀ b, b ∈ B → R x b → R x' b) : (A ++ x' :: B).Pairwise R := by
  simp only [List.pairwise_append, List.pairwise_cons, List.mem_cons] at h ⊢
  obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := h
  refine ⟨h1, ⟨fun b hb' => hb b hb' (h2 b hb'), h3⟩, fun a ha' b hb' => ?_⟩
  rcases hb' with rfl | hb'
  · exact ha a ha' (h4 a ha' _ (Or.inl rfl))
  · exact h4 a ha' b (Or.inr hb')

theorem pw_remove {α : Type} {R : α → α → Prop} {A B : List α} {x : α}
    (h : (A ++ x :: B).Pairwise R) : (A ++ B).Pairwise R := by
  simp only [List.pairwise_append, List.pairwise_cons, List.mem_cons] at h ⊢
  obtain ⟨h1, ⟨-, h3⟩, h4⟩ := h
  exact ⟨h1, h3, fun a ha b hb => h4 a ha b (Or.inr hb)⟩

theorem pw_insert {α : Type} {R : α → α → Prop} {A B : List α} {x : α}
    (h : (A ++ B).Pairwise R) (ha : ∀ a, a ∈ A → R a x) (hb : ∀ b, b ∈ B → R x b) :
    (A ++ x :: B).Pairwise R := by
  simp only [List.pairwise_append, List.pairwise_cons, List.mem_cons] at h ⊢
  obtain ⟨h1, h3, h4⟩ := h
  refine ⟨h1, ⟨hb, h3⟩, fun a ha' b hb' => ?_⟩
  rcases hb' with rfl | hb'
  · exact ha a ha'
  · exact h4 a ha' b hb'

theorem pw_merge {α : Type} {R : α → α → Prop} {A B : List α} {p q x : α}
    (h : (A ++ p :: q :: B).Pairwise R) (ha : ∀ a, a ∈ A → R a p → R a x)
    (hb : ∀ b, b ∈ B → R q b → R x b) : (A ++ x :: B).Pairwise R := by
  simp only [List.pairwise_append, List.pairwise_cons, List.mem_cons] at h ⊢
  obtain ⟨h1, ⟨-, h2, h3⟩, h4⟩ := h
  refine ⟨h1, ⟨fun b hb' => hb b hb' (h2 b hb'), h3⟩, fun a ha' b hb' => ?_⟩
  rcases hb' with rfl | hb'
  · exact ha a ha' (h4 a ha' _ (Or.inl rfl))
  · exact h4 a ha' b (Or.inr (Or.inr hb'))

theorem mem_mid {α : Type} {A B : List α} {x i : α} : i ∈ A ++ x :: B ↔ i ∈ A ∨ i = x ∨ i ∈ B := by
  simp

/-- What the allocator's clients see of a CPU: the run it holds, and
how many records it has donated. -/
structure View where
  hold : Option (Nat × Nat)
  dn : Nat

/-- The free intervals and the held runs: every held run is a run of
the area, meets no free interval and no other held run. -/
structure AbsOK {n : Nat} (I : List (Nat × Nat)) (V : Fin n → View) : Prop where
  ivs : Ivs I
  held : ∀ c r, (V c).hold = some r → RunOK r ∧ ∀ i, i ∈ I → Dj r i
  apart : ∀ c c' r r', c ≠ c' → (V c).hold = some r → (V c').hold = some r' → Dj r r'

/-- One CPU's view changes and the intervals with it. -/
theorem AbsOK.change {n : Nat} {I I' : List (Nat × Nat)} {V : Fin n → View} (h : AbsOK I V)
    (k : Fin n) (v : View) (hI : Ivs I')
    (hnew : ∀ r, v.hold = some r → RunOK r ∧ (∀ i, i ∈ I' → Dj r i) ∧
      ∀ c, c ≠ k → ∀ r', (V c).hold = some r' → Dj r r')
    (hold : ∀ c, c ≠ k → ∀ r', (V c).hold = some r' → ∀ i, i ∈ I' → Dj r' i) :
    AbsOK I' (upd V k v) := by
  refine ⟨hI, fun c r hr => ?_, fun c c' r r' hcc hr hr' => ?_⟩
  · by_cases hc : c = k
    · subst hc; simp only [upd_same] at hr
      exact ⟨(hnew r hr).1, (hnew r hr).2.1⟩
    · simp only [upd_apply, hc, ite_false] at hr
      exact ⟨(h.held c r hr).1, hold c hc r hr⟩
  · by_cases hc : c = k <;> by_cases hc' : c' = k
    · exact absurd (hc.trans hc'.symm) hcc
    · subst hc; simp only [upd_same, upd_apply, hc', ite_false] at hr hr'
      exact (hnew r hr).2.2 c' hc' r' hr'
    · subst hc'; simp only [upd_same, upd_apply, hc, ite_false] at hr hr'
      exact ((hnew r' hr').2.2 c hc r hr).symm
    · simp only [upd_apply, hc, hc', ite_false] at hr hr'
      exact h.apart c c' r r' hcc hr hr'

/-- First fit takes the low `n` pages of an interval of more. -/
theorem AbsOK.take_low {n' : Nat} {A B : List (Nat × Nat)} {b m n : Nat} {V : Fin n' → View}
    (h : AbsOK (A ++ (b, m) :: B) V) (k : Fin n') (hn : 1 ≤ n) (hlt : n < m) (d : Nat) :
    AbsOK (A ++ (b + n * 4096, m - n) :: B) (upd V k ⟨some (b, n), d⟩) := by
  have hx := h.ivs.ok (b, m) (mem_mid.2 (Or.inr (Or.inl rfl)))
  have hs := h.ivs.sorted
  simp only [List.pairwise_append, List.pairwise_cons, List.mem_cons] at hs
  obtain ⟨-, ⟨hsB, -⟩, hsA⟩ := hs
  simp only [RunOK] at hx
  refine h.change k _ ⟨fun i hi => ?_, pw_replace h.ivs.sorted (fun a _ hab => ?_) (fun c _ hc => ?_)⟩
    (fun r hr => ?_) (fun c hc r' hr' i hi => ?_)
  · rcases mem_mid.1 hi with hi | rfl | hi
    · exact h.ivs.ok i (mem_mid.2 (Or.inl hi))
    · simp only [RunOK]; omega
    · exact h.ivs.ok i (mem_mid.2 (Or.inr (Or.inr hi)))
  · simp only [Below] at hab ⊢; omega
  · simp only [Below] at hc ⊢; omega
  · cases hr
    refine ⟨by simp only [RunOK]; omega, fun i hi => ?_, fun c hc r' hr' => ?_⟩
    · rcases mem_mid.1 hi with hi | rfl | hi
      · have := hsA i hi (b, m) (Or.inl rfl); simp only [Below, Dj] at this ⊢; omega
      · simp only [Dj]; omega
      · have := hsB i hi; simp only [Below, Dj] at this ⊢; omega
    · have := (h.held c r' hr').2 (b, m) (mem_mid.2 (Or.inr (Or.inl rfl)))
      simp only [Dj] at this ⊢; omega
  · rcases mem_mid.1 hi with hi | rfl | hi
    · exact (h.held c r' hr').2 i (mem_mid.2 (Or.inl hi))
    · have := (h.held c r' hr').2 (b, m) (mem_mid.2 (Or.inr (Or.inl rfl)))
      simp only [Dj] at this ⊢; omega
    · exact (h.held c r' hr').2 i (mem_mid.2 (Or.inr (Or.inr hi)))

/-- First fit takes a whole interval. -/
theorem AbsOK.take_all {n' : Nat} {A B : List (Nat × Nat)} {b m : Nat} {V : Fin n' → View}
    (h : AbsOK (A ++ (b, m) :: B) V) (k : Fin n') (d : Nat) :
    AbsOK (A ++ B) (upd V k ⟨some (b, m), d⟩) := by
  have hx := h.ivs.ok (b, m) (mem_mid.2 (Or.inr (Or.inl rfl)))
  have hs := h.ivs.sorted
  simp only [List.pairwise_append, List.pairwise_cons, List.mem_cons] at hs
  obtain ⟨-, ⟨hsB, -⟩, hsA⟩ := hs
  refine h.change k _ ⟨fun i hi => ?_, pw_remove h.ivs.sorted⟩ (fun r hr => ?_)
    (fun c hc r' hr' i hi => ?_)
  · rcases List.mem_append.1 hi with hi | hi
    · exact h.ivs.ok i (mem_mid.2 (Or.inl hi))
    · exact h.ivs.ok i (mem_mid.2 (Or.inr (Or.inr hi)))
  · cases hr
    refine ⟨hx, fun i hi => ?_, fun c hc r' hr' => ?_⟩
    · rcases List.mem_append.1 hi with hi | hi
      · have := hsA i hi (b, m) (Or.inl rfl); simp only [Below, Dj] at this ⊢; omega
      · have := hsB i hi; simp only [Below, Dj] at this ⊢; omega
    · exact ((h.held c r' hr').2 (b, m) (mem_mid.2 (Or.inr (Or.inl rfl)))).symm
  · rcases List.mem_append.1 hi with hi | hi
    · exact (h.held c r' hr').2 i (mem_mid.2 (Or.inl hi))
    · exact (h.held c r' hr').2 i (mem_mid.2 (Or.inr (Or.inr hi)))

/-- A freed run that touches the interval below and the one above
makes one interval of the three. -/
theorem AbsOK.join_both {n' : Nat} {A B : List (Nat × Nat)} {pb pn nb nn va n : Nat}
    {V : Fin n' → View} (h : AbsOK (A ++ (pb, pn) :: (nb, nn) :: B) V) (k : Fin n')
    (hk : (V k).hold = some (va, n)) (e1 : pb + pn * 4096 = va) (e2 : va + n * 4096 = nb)
    (d : Nat) : AbsOK (A ++ (pb, pn + n + nn) :: B) (upd V k ⟨none, d⟩) := by
  have hp := h.ivs.ok (pb, pn) (mem_mid.2 (Or.inr (Or.inl rfl)))
  have hq := h.ivs.ok (nb, nn) (mem_mid.2 (Or.inr (Or.inr (List.mem_cons.2 (Or.inl rfl)))))
  simp only [RunOK] at hp hq
  refine h.change k _ ⟨fun i hi => ?_, pw_merge h.ivs.sorted (fun a _ hab => ?_) (fun c _ hc => ?_)⟩
    (fun r hr => by cases hr) (fun c hc r' hr' i hi => ?_)
  · rcases mem_mid.1 hi with hi | rfl | hi
    · exact h.ivs.ok i (mem_mid.2 (Or.inl hi))
    · simp only [RunOK]; omega
    · exact h.ivs.ok i (mem_mid.2 (Or.inr (Or.inr (List.mem_cons.2 (Or.inr hi)))))
  · simp only [Below] at hab ⊢; omega
  · simp only [Below] at hc ⊢; omega
  · have hr := h.held c r' hr'
    rcases mem_mid.1 hi with hi | rfl | hi
    · exact hr.2 i (mem_mid.2 (Or.inl hi))
    · have h1 := hr.2 (pb, pn) (mem_mid.2 (Or.inr (Or.inl rfl)))
      have h2 := hr.2 (nb, nn) (mem_mid.2 (Or.inr (Or.inr (List.mem_cons.2 (Or.inl rfl)))))
      have h3 := h.apart c k r' (va, n) hc hr' hk
      have h4 : 1 ≤ r'.2 := hr.1.1
      simp only [Dj] at h1 h2 h3 ⊢; omega
    · exact hr.2 i (mem_mid.2 (Or.inr (Or.inr (List.mem_cons.2 (Or.inr hi)))))

/-- A freed run that touches only the interval below extends it. -/
theorem AbsOK.join_below {n' : Nat} {A B : List (Nat × Nat)} {pb pn va n : Nat}
    {V : Fin n' → View} (h : AbsOK (A ++ (pb, pn) :: B) V) (k : Fin n')
    (hk : (V k).hold = some (va, n)) (e1 : pb + pn * 4096 = va)
    (hB : ∀ q, q ∈ B → va + n * 4096 < q.1) (d : Nat) :
    AbsOK (A ++ (pb, pn + n) :: B) (upd V k ⟨none, d⟩) := by
  have hp := h.ivs.ok (pb, pn) (mem_mid.2 (Or.inr (Or.inl rfl)))
  have hv := (h.held k (va, n) hk).1
  simp only [RunOK] at hp hv
  refine h.change k _ ⟨fun i hi => ?_, pw_replace h.ivs.sorted (fun a _ hab => ?_) (fun c hc _ => ?_)⟩
    (fun r hr => by cases hr) (fun c hc r' hr' i hi => ?_)
  · rcases mem_mid.1 hi with hi | rfl | hi
    · exact h.ivs.ok i (mem_mid.2 (Or.inl hi))
    · simp only [RunOK]; omega
    · exact h.ivs.ok i (mem_mid.2 (Or.inr (Or.inr hi)))
  · simp only [Below] at hab ⊢; omega
  · have := hB c hc; simp only [Below]; omega
  · have hr := h.held c r' hr'
    rcases mem_mid.1 hi with hi | rfl | hi
    · exact hr.2 i (mem_mid.2 (Or.inl hi))
    · have h1 := hr.2 (pb, pn) (mem_mid.2 (Or.inr (Or.inl rfl)))
      have h3 := h.apart c k r' (va, n) hc hr' hk
      have h4 : 1 ≤ r'.2 := hr.1.1
      simp only [Dj] at h1 h3 ⊢; omega
    · exact hr.2 i (mem_mid.2 (Or.inr (Or.inr hi)))

/-- A freed run that touches only the interval above extends it
downwards. -/
theorem AbsOK.join_above {n' : Nat} {A B : List (Nat × Nat)} {nb nn va n : Nat}
    {V : Fin n' → View} (h : AbsOK (A ++ (nb, nn) :: B) V) (k : Fin n')
    (hk : (V k).hold = some (va, n)) (e2 : va + n * 4096 = nb)
    (hA : ∀ a, a ∈ A → a.1 + a.2 * 4096 < va) (d : Nat) :
    AbsOK (A ++ (va, nn + n) :: B) (upd V k ⟨none, d⟩) := by
  have hq := h.ivs.ok (nb, nn) (mem_mid.2 (Or.inr (Or.inl rfl)))
  have hv := (h.held k (va, n) hk).1
  simp only [RunOK] at hq hv
  refine h.change k _ ⟨fun i hi => ?_, pw_replace h.ivs.sorted (fun a ha _ => ?_) (fun c _ hc => ?_)⟩
    (fun r hr => by cases hr) (fun c hc r' hr' i hi => ?_)
  · rcases mem_mid.1 hi with hi | rfl | hi
    · exact h.ivs.ok i (mem_mid.2 (Or.inl hi))
    · simp only [RunOK]; omega
    · exact h.ivs.ok i (mem_mid.2 (Or.inr (Or.inr hi)))
  · have := hA a ha; simp only [Below]; omega
  · simp only [Below] at hc ⊢; omega
  · have hr := h.held c r' hr'
    rcases mem_mid.1 hi with hi | rfl | hi
    · exact hr.2 i (mem_mid.2 (Or.inl hi))
    · have h1 := hr.2 (nb, nn) (mem_mid.2 (Or.inr (Or.inl rfl)))
      have h3 := h.apart c k r' (va, n) hc hr' hk
      have h4 : 1 ≤ r'.2 := hr.1.1
      simp only [Dj] at h1 h3 ⊢; omega
    · exact hr.2 i (mem_mid.2 (Or.inr (Or.inr hi)))

/-- A freed run that touches neither neighbour is an interval of its
own between them. -/
theorem AbsOK.insert {n' : Nat} {A B : List (Nat × Nat)} {va n : Nat}
    {V : Fin n' → View} (h : AbsOK (A ++ B) V) (k : Fin n')
    (hk : (V k).hold = some (va, n)) (hA : ∀ a, a ∈ A → a.1 + a.2 * 4096 < va)
    (hB : ∀ q, q ∈ B → va + n * 4096 < q.1) (d : Nat) :
    AbsOK (A ++ (va, n) :: B) (upd V k ⟨none, d⟩) := by
  have hv := h.held k (va, n) hk
  refine h.change k _ ⟨fun i hi => ?_, pw_insert h.ivs.sorted (fun a ha => ?_) (fun c hc => ?_)⟩
    (fun r hr => by cases hr) (fun c hc r' hr' i hi => ?_)
  · rcases mem_mid.1 hi with hi | rfl | hi
    · exact h.ivs.ok i (List.mem_append.2 (Or.inl hi))
    · exact hv.1
    · exact h.ivs.ok i (List.mem_append.2 (Or.inr hi))
  · exact hA a ha
  · exact hB c hc
  · have hr := h.held c r' hr'
    rcases mem_mid.1 hi with hi | rfl | hi
    · exact hr.2 i (List.mem_append.2 (Or.inl hi))
    · exact h.apart c k r' (va, n) hc hr' hk
    · exact hr.2 i (List.mem_append.2 (Or.inr hi))

/-- A CPU lets go of its run and the intervals stay as they were. -/
theorem AbsOK.drop {n' : Nat} {I : List (Nat × Nat)} {V : Fin n' → View} (h : AbsOK I V)
    (k : Fin n') (d : Nat) : AbsOK I (upd V k ⟨none, d⟩) :=
  h.change k _ h.ivs (fun r hr => by cases hr) (fun c _ r' hr' => (h.held c r' hr').2)

/-- Every interval up to one that ends below `va` ends below it. -/
theorem all_below {A : List (Nat × Nat)} {p : Nat × Nat} (hs : (A ++ [p]).Pairwise Below)
    (hp1 : 1 ≤ p.2) {va : Nat} (hp : p.1 + p.2 * 4096 < va) :
    ∀ a, a ∈ A ++ [p] → a.1 + a.2 * 4096 < va := by
  intro a ha
  simp only [List.pairwise_append, List.pairwise_cons, List.mem_singleton] at hs
  rcases List.mem_append.1 ha with ha | ha
  · have := hs.2.2 a ha p rfl; simp only [Below] at this; omega
  · rw [List.mem_singleton.1 ha]; exact hp

/-- Every interval from one that starts above `e` starts above it. -/
theorem all_above {B : List (Nat × Nat)} {q : Nat × Nat} (hs : (q :: B).Pairwise Below)
    {e : Nat} (hq : e < q.1) : ∀ b, b ∈ q :: B → e < b.1 := by
  intro b hb
  simp only [List.pairwise_cons] at hs
  rcases List.mem_cons.1 hb with rfl | hb
  · exact hq
  · have := hs.1 b hb; simp only [Below] at this; omega

/-! ## Records -/

/-- Every record on a list is one the boot CPU donated, and it donates
at most KVA_EXTENTS. -/
structure RecOK {n : Nat} (R : List Nat) (V : Fin n → View) : Prop where
  src : ∀ e, e ∈ R → ∃ c, e ≤ (V c).dn
  cap : ∀ c, (V c).dn ≤ 2098

theorem RecOK.change {n : Nat} {R R' : List Nat} {V : Fin n → View} (h : RecOK R V) (k : Fin n)
    (v : View) (hR : ∀ e, e ∈ R' → e ∈ R ∨ e ≤ v.dn) (hd : (V k).dn ≤ v.dn) (hc : v.dn ≤ 2098) :
    RecOK R' (upd V k v) := by
  refine ⟨fun e he => ?_, fun c => ?_⟩
  · rcases hR e he with he | he
    · obtain ⟨c, hc'⟩ := h.src e he
      by_cases hck : c = k
      · subst hck; exact ⟨c, by simp only [upd_same]; omega⟩
      · exact ⟨c, by simpa [upd_apply, hck] using hc'⟩
    · exact ⟨k, by simpa using he⟩
  · by_cases hck : c = k
    · subst hck; simpa using hc
    · simpa [upd_apply, hck] using h.cap c

/-- A list of distinct numbers from 1 to `N` has at most `N`. -/
theorem nodup_length_le : ∀ (N : Nat) (L : List Nat), L.Nodup → (∀ e, e ∈ L → 1 ≤ e ∧ e ≤ N) →
    L.length ≤ N
  | 0, L, _, h => by
      cases L with
      | nil => simp
      | cons a L => have := h a (List.mem_cons.2 (Or.inl rfl)); omega
  | N + 1, L, hnd, h => by
      have hnd' : (L.erase (N + 1)).Nodup := hnd.erase _
      have hle := nodup_length_le N (L.erase (N + 1)) hnd' (fun e he => by
        have hm := (List.Nodup.mem_erase_iff hnd).1 he
        have := h e hm.2
        omega)
      have := List.length_erase_le (a := N + 1) (l := L)
      by_cases hin : N + 1 ∈ L
      · rw [List.length_erase_of_mem hin] at hle; omega
      · rw [List.erase_of_not_mem hin] at hle; omega

/-! ## The whole: records, their intervals and the clients -/

/-- The interval a record stands for. -/
def ivOf (g : Store) (e : Nat) : Nat × Nat := (g "base" e, g "np" e)
def imap (g : Store) (L : List Nat) : List (Nat × Nat) := L.map (ivOf g)

theorem imap_frame {g g' : Store} {L : List Nat}
    (h : ∀ a, a ∈ L → g' "base" a = g "base" a ∧ g' "np" a = g "np" a) : imap g' L = imap g L := by
  unfold imap
  apply List.map_congr_left
  intro a ha
  simp [ivOf, h a ha]

theorem imap_mid (g : Store) (A B : List Nat) (x : Nat) :
    imap g (A ++ x :: B) = imap g A ++ ivOf g x :: imap g B := by simp [imap]

/-- What holds whenever no CPU is inside a section: the two lists are
chains with no record shared, the free extents are sorted runs of the
area with none adjacent, every held run is a run of the area that
meets no free extent and no other held run, and every record was
donated. -/
def Stable {n : Nat} (g : Store) (V : Fin n → View) : Prop :=
  ∃ L P, Struct g L P ∧ AbsOK (imap g L) V ∧ RecOK (L ++ P) V

/-- `Stable` reads memory only at the lists' words. -/
theorem Stable.congr {n : Nat} {g g' : Store} {V : Fin n → View} (h : Stable g V)
    (hn : ∀ a, g' "next" a = g "next" a) (hh : g' "head" 0 = g "head" 0)
    (hp : g' "pool" 0 = g "pool" 0) (hb : ∀ a, g' "base" a = g "base" a)
    (hc : ∀ a, g' "np" a = g "np" a) : Stable g' V := by
  obtain ⟨L, P, hS, hA, hR⟩ := h
  refine ⟨L, P, hS.congr hn hh hp, ?_, hR⟩
  rw [imap_frame fun a _ => ⟨hb a, hc a⟩]; exact hA

/-- The free list is no longer than the pool. -/
theorem Struct.length_le {n : Nat} {g : Store} {L P : List Nat} {V : Fin n → View}
    (hS : Struct g L P) (hR : RecOK (L ++ P) V) : L.length ≤ 2098 := by
  apply nodup_length_le 2098 L (List.nodup_append.1 hS.nd).1
  intro e he
  have h0 := hS.chL.mem_ne_zero he
  obtain ⟨c, hc⟩ := hR.src e (List.mem_append.2 (Or.inl he))
  have := hR.cap c
  omega

theorem AbsOK.congr_hold {n : Nat} {I : List (Nat × Nat)} {V V' : Fin n → View} (h : AbsOK I V)
    (hv : ∀ c, (V' c).hold = (V c).hold) : AbsOK I V' :=
  ⟨h.ivs, fun c r hr => h.held c r (hv c ▸ hr),
   fun c c' r r' hcc hr hr' => h.apart c c' r r' hcc (hv c ▸ hr) (hv c' ▸ hr')⟩

theorem nd_mid3 {A B P : List Nat} {x : Nat} (h : ((A ++ x :: B) ++ P).Nodup) :
    x ∉ A ∧ x ∉ B ∧ x ∉ P := by
  have e : (A ++ x :: B) ++ P = A ++ x :: (B ++ P) := by simp
  rw [e, nd_mid] at h
  simp only [List.mem_append, not_or] at h
  exact ⟨h.1, h.2.1.1, h.2.1.2⟩

/-- `kva_alloc`, the extent is larger than the request. -/
theorem stable_alloc_low {n' : Nat} {g : Store} {A B P : List Nat} {hit n : Nat}
    {V : Fin n' → View} (k : Fin n') (hS : Struct g (A ++ hit :: B) P)
    (hA : AbsOK (imap g (A ++ hit :: B)) V) (hR : RecOK ((A ++ hit :: B) ++ P) V)
    (hn : 1 ≤ n) (hlt : n < g "np" hit) (w : Nat) :
    Stable (((g.set "base" hit (g "base" hit + n * 4096)).set "np" hit (g "np" hit - n)).set
        "nfree" 0 w) (upd V k ⟨some (g "base" hit, n), (V k).dn⟩) := by
  obtain ⟨hhA, hhB, -⟩ := nd_mid3 hS.nd
  refine ⟨A ++ hit :: B, P, ?_, ?_, ?_⟩
  · exact ((hS.set_data "base" hit _ (Or.inl rfl)).set_data "np" hit _
      (Or.inr (Or.inl rfl))).set_data "nfree" 0 w (Or.inr (Or.inr rfl))
  · rw [imap_mid] at hA ⊢
    rw [imap_frame (L := A) (g := g) fun a ha => by
          have : a ≠ hit := fun e => hhA (e ▸ ha)
          simp [Store.set_def, this],
        imap_frame (L := B) (g := g) fun a ha => by
          have : a ≠ hit := fun e => hhB (e ▸ ha)
          simp [Store.set_def, this]]
    have e : ivOf (((g.set "base" hit (g "base" hit + n * 4096)).set "np" hit (g "np" hit - n)).set
        "nfree" 0 w) hit = (g "base" hit + n * 4096, g "np" hit - n) := by
      simp [ivOf, Store.set_def]
    rw [e]
    exact hA.take_low k hn hlt _
  · exact hR.change k _ (fun e he => Or.inl he) (Nat.le_refl _) (hR.cap k)

/-- `kva_alloc`, an exact fit at the head of the list. -/
theorem stable_alloc_head {n' : Nat} {g : Store} {B P : List Nat} {hit : Nat}
    {V : Fin n' → View} (k : Fin n') (hS : Struct g (hit :: B) P)
    (hA : AbsOK (imap g (hit :: B)) V) (hR : RecOK ((hit :: B) ++ P) V)
    {nxv pf : Nat} (hnx : nxv = g "next" hit) (hpf : pf = g "pool" 0) (w : Nat) :
    Stable ((((g.set "head" 0 nxv).set "next" hit pf).set "pool" 0 hit).set "nfree" 0 w)
      (upd V k ⟨some (g "base" hit, g "np" hit), (V k).dn⟩) := by
  refine ⟨B, hit :: P, (hS.unlink_head hnx hpf).set_data "nfree" 0 w (Or.inr (Or.inr rfl)), ?_, ?_⟩
  · rw [imap_frame (g := g) fun a _ => by simp [Store.set_def]]
    have := AbsOK.take_all (A := []) (by simpa [imap, ivOf] using hA) k (V k).dn
    simpa [imap] using this
  · exact hR.change k _ (fun e he => Or.inl (by grind)) (Nat.le_refl _) (hR.cap k)

/-- `kva_alloc`, an exact fit after `prev`. -/
theorem stable_alloc_mid {n' : Nat} {g : Store} {A B P : List Nat} {prev hit : Nat}
    {V : Fin n' → View} (k : Fin n') (hS : Struct g (A ++ prev :: hit :: B) P)
    (hA : AbsOK (imap g (A ++ prev :: hit :: B)) V) (hR : RecOK ((A ++ prev :: hit :: B) ++ P) V)
    {nxv pf : Nat} (hnx : nxv = g "next" hit) (hpf : pf = g "pool" 0) (w : Nat) :
    Stable ((((g.set "next" prev nxv).set "next" hit pf).set "pool" 0 hit).set "nfree" 0 w)
      (upd V k ⟨some (g "base" hit, g "np" hit), (V k).dn⟩) := by
  refine ⟨A ++ prev :: B, hit :: P,
    (hS.unlink_mid hnx hpf).set_data "nfree" 0 w (Or.inr (Or.inr rfl)), ?_, ?_⟩
  · rw [imap_frame (g := g) fun a _ => by simp [Store.set_def]]
    have e : imap g (A ++ prev :: hit :: B) = (imap g A ++ [ivOf g prev]) ++
        (g "base" hit, g "np" hit) :: imap g B := by simp [imap, ivOf]
    rw [e] at hA
    have := hA.take_all k (V k).dn
    simpa [imap] using this
  · exact hR.change k _ (fun e he => Or.inl (by grind)) (Nat.le_refl _) (hR.cap k)

/-- The run `(va, n)` is free: inside one extent of the free list. -/
def FreeAt (g : Store) (va n : Nat) : Prop :=
  ∃ L, Chain (Nxt g) (g "head" 0) L ∧ ∃ e, e ∈ L ∧ g "base" e ≤ va ∧
    va + n * 4096 ≤ g "base" e + g "np" e * 4096

/-- `kva_free`, the run touches the extent below and the one above. -/
theorem stable_free_both {n' : Nat} {g : Store} {A B P : List Nat} {prev nx va n : Nat}
    {V : Fin n' → View} (k : Fin n') (hS : Struct g (A ++ prev :: nx :: B) P)
    (hA : AbsOK (imap g (A ++ prev :: nx :: B)) V) (hR : RecOK ((A ++ prev :: nx :: B) ++ P) V)
    (hk : (V k).hold = some (va, n)) (e1 : g "base" prev + g "np" prev * 4096 = va)
    (e2 : va + n * 4096 = g "base" nx) {nxn pf : Nat} (hnx : nxn = g "next" nx)
    (hpf : pf = g "pool" 0) (w : Nat) :
    Stable (((((g.set "np" prev (g "np" prev + n + g "np" nx)).set "next" prev nxn).set
        "next" nx pf).set "pool" 0 nx).set "nfree" 0 w) (upd V k ⟨none, (V k).dn⟩) ∧
    FreeAt (((((g.set "np" prev (g "np" prev + n + g "np" nx)).set "next" prev nxn).set
        "next" nx pf).set "pool" 0 nx).set "nfree" 0 w) va n := by
  obtain ⟨hpA, hpB', -⟩ := nd_mid3 hS.nd
  have hpB : prev ∉ B := fun h => hpB' (List.mem_cons.2 (Or.inr h))
  have hS' : Struct (((((g.set "np" prev (g "np" prev + n + g "np" nx)).set "next" prev nxn).set
      "next" nx pf).set "pool" 0 nx).set "nfree" 0 w) (A ++ prev :: B) (nx :: P) := by
    have h1 := hS.set_data "np" prev (g "np" prev + n + g "np" nx) (Or.inr (Or.inl rfl))
    exact (h1.unlink_mid (by simp [Store.set_def, hnx]) (by simp [Store.set_def, hpf])).set_data
      "nfree" 0 w (Or.inr (Or.inr rfl))
  refine ⟨⟨A ++ prev :: B, nx :: P, hS', ?_, ?_⟩, A ++ prev :: B, hS'.chL, prev, by simp, ?_⟩
  rotate_left 2
  · simp [Store.set_def]; omega
  · rw [imap_mid]
    rw [imap_frame (L := A) (g := g) fun a ha => by
          have : a ≠ prev := fun e => hpA (e ▸ ha)
          simp [Store.set_def, this],
        imap_frame (L := B) (g := g) fun a ha => by
          have : a ≠ prev := fun e => hpB (e ▸ ha)
          simp [Store.set_def, this]]
    have e : ivOf (((((g.set "np" prev (g "np" prev + n + g "np" nx)).set "next" prev nxn).set
        "next" nx pf).set "pool" 0 nx).set "nfree" 0 w) prev
        = (g "base" prev, g "np" prev + n + g "np" nx) := by simp [ivOf, Store.set_def]
    rw [e]
    have e' : imap g (A ++ prev :: nx :: B) = imap g A ++ (g "base" prev, g "np" prev) ::
        (g "base" nx, g "np" nx) :: imap g B := by simp [imap, ivOf]
    rw [e'] at hA
    exact hA.join_both k hk e1 e2 _
  · exact hR.change k _ (fun e he => Or.inl (by grind)) (Nat.le_refl _) (hR.cap k)

/-- `kva_free`, the run touches only the extent below. -/
theorem stable_free_below {n' : Nat} {g : Store} {A B P : List Nat} {prev va n : Nat}
    {V : Fin n' → View} (k : Fin n') (hS : Struct g (A ++ prev :: B) P)
    (hA : AbsOK (imap g (A ++ prev :: B)) V) (hR : RecOK ((A ++ prev :: B) ++ P) V)
    (hk : (V k).hold = some (va, n)) (e1 : g "base" prev + g "np" prev * 4096 = va)
    (hB : ∀ q, q ∈ imap g B → va + n * 4096 < q.1) (w : Nat) :
    Stable ((g.set "np" prev (g "np" prev + n)).set "nfree" 0 w)
      (upd V k ⟨none, (V k).dn⟩) ∧
    FreeAt ((g.set "np" prev (g "np" prev + n)).set "nfree" 0 w) va n := by
  obtain ⟨hpA, hpB, -⟩ := nd_mid3 hS.nd
  have hS' : Struct ((g.set "np" prev (g "np" prev + n)).set "nfree" 0 w) (A ++ prev :: B) P :=
    (hS.set_data "np" prev _ (Or.inr (Or.inl rfl))).set_data "nfree" 0 w (Or.inr (Or.inr rfl))
  refine ⟨⟨A ++ prev :: B, P, hS', ?_, ?_⟩, A ++ prev :: B, hS'.chL, prev, by simp, ?_⟩
  rotate_left 2
  · simp [Store.set_def]; omega
  · rw [imap_mid] at hA ⊢
    rw [imap_frame (L := A) (g := g) fun a ha => by
          have : a ≠ prev := fun e => hpA (e ▸ ha)
          simp [Store.set_def, this],
        imap_frame (L := B) (g := g) fun a ha => by
          have : a ≠ prev := fun e => hpB (e ▸ ha)
          simp [Store.set_def, this]]
    have e : ivOf ((g.set "np" prev (g "np" prev + n)).set "nfree" 0 w) prev
        = (g "base" prev, g "np" prev + n) := by simp [ivOf, Store.set_def]
    rw [e]
    exact hA.join_below k hk e1 hB _
  · exact hR.change k _ (fun e he => Or.inl he) (Nat.le_refl _) (hR.cap k)

/-- `kva_free`, the run touches only the extent above. -/
theorem stable_free_above {n' : Nat} {g : Store} {A B P : List Nat} {nx va n : Nat}
    {V : Fin n' → View} (k : Fin n') (hS : Struct g (A ++ nx :: B) P)
    (hA : AbsOK (imap g (A ++ nx :: B)) V) (hR : RecOK ((A ++ nx :: B) ++ P) V)
    (hk : (V k).hold = some (va, n)) (e2 : va + n * 4096 = g "base" nx)
    (hA' : ∀ a, a ∈ imap g A → a.1 + a.2 * 4096 < va) (w : Nat) :
    Stable (((g.set "base" nx va).set "np" nx (g "np" nx + n)).set "nfree" 0 w)
      (upd V k ⟨none, (V k).dn⟩) ∧
    FreeAt (((g.set "base" nx va).set "np" nx (g "np" nx + n)).set "nfree" 0 w) va n := by
  obtain ⟨hpA, hpB, -⟩ := nd_mid3 hS.nd
  have hS' : Struct (((g.set "base" nx va).set "np" nx (g "np" nx + n)).set "nfree" 0 w)
      (A ++ nx :: B) P :=
    ((hS.set_data "base" nx _ (Or.inl rfl)).set_data "np" nx _
      (Or.inr (Or.inl rfl))).set_data "nfree" 0 w (Or.inr (Or.inr rfl))
  refine ⟨⟨A ++ nx :: B, P, hS', ?_, ?_⟩, A ++ nx :: B, hS'.chL, nx, by simp, ?_⟩
  rotate_left 2
  · simp [Store.set_def]; omega
  · rw [imap_mid] at hA ⊢
    rw [imap_frame (L := A) (g := g) fun a ha => by
          have : a ≠ nx := fun e => hpA (e ▸ ha)
          simp [Store.set_def, this],
        imap_frame (L := B) (g := g) fun a ha => by
          have : a ≠ nx := fun e => hpB (e ▸ ha)
          simp [Store.set_def, this]]
    have e : ivOf (((g.set "base" nx va).set "np" nx (g "np" nx + n)).set "nfree" 0 w) nx
        = (va, g "np" nx + n) := by simp [ivOf, Store.set_def]
    rw [e]
    exact hA.join_above k hk e2 hA' _
  · exact hR.change k _ (fun e he => Or.inl he) (Nat.le_refl _) (hR.cap k)

/-- `kva_free`, a new extent at the head of the list. -/
theorem stable_free_head {n' : Nat} {g : Store} {L P : List Nat} {e va n : Nat}
    {V : Fin n' → View} (k : Fin n') (hS : Struct g L (e :: P))
    (hA : AbsOK (imap g L) V) (hR : RecOK (L ++ e :: P) V)
    (hk : (V k).hold = some (va, n)) (hB : ∀ q, q ∈ imap g L → va + n * 4096 < q.1)
    {pf nx : Nat} (hpf : pf = g "next" e) (hnx : nx = g "head" 0) (w : Nat) :
    Stable ((((((g.set "pool" 0 pf).set "base" e va).set "np" e n).set "next" e nx).set
        "head" 0 e).set "nfree" 0 w) (upd V k ⟨none, (V k).dn⟩) ∧
    FreeAt ((((((g.set "pool" 0 pf).set "base" e va).set "np" e n).set "next" e nx).set
        "head" 0 e).set "nfree" 0 w) va n := by
  have nd := hS.nd
  rw [nd_mid] at nd
  have heL := nd.1
  have hS' := (hS.link_head hpf hnx va n).set_data "nfree" 0 w (Or.inr (Or.inr rfl))
  refine ⟨⟨e :: L, P, hS', ?_, ?_⟩, e :: L, hS'.chL, e, by simp, ?_⟩
  rotate_left 2
  · simp [Store.set_def]
  · have e1 : imap ((((((g.set "pool" 0 pf).set "base" e va).set "np" e n).set "next" e nx).set
        "head" 0 e).set "nfree" 0 w) (e :: L) = [] ++ (va, n) :: imap g L := by
      have := imap_frame (L := L) (g := g) (g' := (((((g.set "pool" 0 pf).set "base" e va).set
        "np" e n).set "next" e nx).set "head" 0 e).set "nfree" 0 w) fun a ha => by
          have : a ≠ e := fun e' => heL (e' ▸ ha)
          simp [Store.set_def, this]
      simp only [imap, List.map_cons, List.nil_append] at this ⊢
      rw [this]; simp [ivOf, Store.set_def]
    rw [e1]
    exact AbsOK.insert (A := []) (by simpa using hA) k hk (by simp) hB _
  · exact hR.change k _ (fun e he => Or.inl (by grind)) (Nat.le_refl _) (hR.cap k)

/-- `kva_free`, a new extent after `prev`. -/
theorem stable_free_mid {n' : Nat} {g : Store} {A B P : List Nat} {prev e va n : Nat}
    {V : Fin n' → View} (k : Fin n') (hS : Struct g (A ++ prev :: B) (e :: P))
    (hA : AbsOK (imap g (A ++ prev :: B)) V) (hR : RecOK ((A ++ prev :: B) ++ e :: P) V)
    (hk : (V k).hold = some (va, n))
    (hA' : ∀ a, a ∈ imap g (A ++ [prev]) → a.1 + a.2 * 4096 < va)
    (hB : ∀ q, q ∈ imap g B → va + n * 4096 < q.1)
    {pf nx : Nat} (hpf : pf = g "next" e) (hnx : nx = g "next" prev) (w : Nat) :
    Stable ((((((g.set "pool" 0 pf).set "base" e va).set "np" e n).set "next" e nx).set
        "next" prev e).set "nfree" 0 w) (upd V k ⟨none, (V k).dn⟩) ∧
    FreeAt ((((((g.set "pool" 0 pf).set "base" e va).set "np" e n).set "next" e nx).set
        "next" prev e).set "nfree" 0 w) va n := by
  have nd := hS.nd
  rw [nd_mid] at nd
  have heL := nd.1
  have hS' := (hS.link_mid hpf hnx va n).set_data "nfree" 0 w (Or.inr (Or.inr rfl))
  refine ⟨⟨A ++ prev :: e :: B, P, hS', ?_, ?_⟩, A ++ prev :: e :: B, hS'.chL, e, by simp, ?_⟩
  rotate_left 2
  · simp [Store.set_def]
  · have e1 : imap ((((((g.set "pool" 0 pf).set "base" e va).set "np" e n).set "next" e nx).set
        "next" prev e).set "nfree" 0 w) (A ++ prev :: e :: B)
        = imap g (A ++ [prev]) ++ (va, n) :: imap g B := by
      have h1 := imap_frame (L := A ++ [prev]) (g := g) (g' := (((((g.set "pool" 0 pf).set
        "base" e va).set "np" e n).set "next" e nx).set "next" prev e).set "nfree" 0 w)
        fun a ha => by
          have : a ≠ e := fun e' => heL (e' ▸ (by simp at ha ⊢; grind))
          simp [Store.set_def, this]
      have h2 := imap_frame (L := B) (g := g) (g' := (((((g.set "pool" 0 pf).set
        "base" e va).set "np" e n).set "next" e nx).set "next" prev e).set "nfree" 0 w)
        fun a ha => by
          have : a ≠ e := fun e' => heL (e' ▸ (by simp; exact Or.inr (Or.inr ha)))
          simp [Store.set_def, this]
      have e3 : A ++ prev :: e :: B = (A ++ [prev]) ++ e :: B := by simp
      rw [e3, imap_mid, h1, h2]
      simp [ivOf, Store.set_def]
    rw [e1]
    have e4 : imap g (A ++ prev :: B) = imap g (A ++ [prev]) ++ imap g B := by simp [imap]
    rw [e4] at hA
    exact hA.insert k hk hA' hB _
  · exact hR.change k _ (fun e he => Or.inl (by grind)) (Nat.le_refl _) (hR.cap k)

/-- `kva_free` with the pool empty: the run is dropped, the lists are
as they were. -/
theorem stable_free_drop {n' : Nat} {g : Store} {V : Fin n' → View} (k : Fin n')
    (h : Stable g V) (w : Nat) : Stable (g.set "nfree" 0 w) (upd V k ⟨none, (V k).dn⟩) := by
  obtain ⟨L, P, hS, hA, hR⟩ := h
  refine ⟨L, P, hS.set_data "nfree" 0 w (Or.inr (Or.inr rfl)), ?_,
    hR.change k _ (fun e he => Or.inl he) (Nat.le_refl _) (hR.cap k)⟩
  rw [imap_frame (g := g) fun a _ => by simp [Store.set_def]]
  exact hA.drop k _

/-- `kva_region_donate`: the boot CPU's next record joins the pool. -/
theorem stable_donate {n' : Nat} {g : Store} {V : Fin n' → View} (k : Fin n')
    (h : Stable g V) (hmax : ∀ c, (V c).dn ≤ (V k).dn) (hlt : (V k).dn < 2098)
    {pf : Nat} (hpf : pf = g "pool" 0) :
    Stable ((g.set "next" ((V k).dn + 1) pf).set "pool" 0 ((V k).dn + 1))
      (upd V k ⟨(V k).hold, (V k).dn + 1⟩) := by
  obtain ⟨L, P, hS, hA, hR⟩ := h
  have hfresh : ∀ e, e ∈ L ++ P → e ≠ (V k).dn + 1 := by
    intro e he
    obtain ⟨c, hc⟩ := hR.src e he
    have := hmax c
    omega
  refine ⟨L, ((V k).dn + 1) :: P, ?_, ?_, ?_⟩
  · exact hS.donate (by omega) (fun h => hfresh _ (List.mem_append.2 (Or.inl h)) rfl)
      (fun h => hfresh _ (List.mem_append.2 (Or.inr h)) rfl) hpf
  · rw [imap_frame (g := g) fun a _ => by simp [Store.set_def]]
    refine hA.congr_hold fun c => ?_
    by_cases hc : c = k
    · subst hc; simp
    · simp [upd_apply, hc]
  · refine hR.change k _ (fun e he => ?_) (by simp) (by simp; omega)
    simp only [List.mem_append, List.mem_cons] at he ⊢
    rcases he with he | rfl | he
    · exact Or.inl (Or.inl he)
    · exact Or.inr (Nat.le_refl _)
    · exact Or.inl (Or.inr he)

/-- The upper part of the list starts above `e` if its first extent
does. -/
theorem above_of_head {n : Nat} {g : Store} {A B : List Nat} {V : Fin n → View}
    (hA : AbsOK (imap g (A ++ B)) V) {e nx : Nat}
    (hB : B = [] ∨ ∃ B', B = nx :: B' ∧ e < g "base" nx) : ∀ q, q ∈ imap g B → e < q.1 := by
  rcases hB with rfl | ⟨B', rfl, hlt⟩
  · intro q hq; simp [imap] at hq
  · have hs := hA.ivs.sorted
    simp only [imap, List.map_append, List.pairwise_append] at hs
    exact all_above (q := ivOf g nx) (by simpa [imap] using hs.2.1) hlt

/-- The lower part of the list ends below `va` if its last extent
does. -/
theorem below_of_last {n : Nat} {g : Store} {A B : List Nat} {V : Fin n → View}
    (hA : AbsOK (imap g (A ++ B)) V) {va p : Nat}
    (hAl : A = [] ∨ ∃ A', A = A' ++ [p] ∧ g "base" p + g "np" p * 4096 < va) :
    ∀ a, a ∈ imap g A → a.1 + a.2 * 4096 < va := by
  rcases hAl with rfl | ⟨A', rfl, hlt⟩
  · intro a ha; simp [imap] at ha
  · have hs := hA.ivs.sorted
    have e : imap g ((A' ++ [p]) ++ B) = (imap g A' ++ [ivOf g p]) ++ imap g B := by simp [imap]
    rw [e] at hs
    have hok := hA.ivs.ok (ivOf g p) (List.mem_map.2 ⟨p, by simp, rfl⟩)
    have := all_below (A := imap g A') (p := ivOf g p) (List.pairwise_append.1 hs).1 hok.1
      (va := va) hlt
    simpa [imap] using this

/-- The link into the upper part of the list: from the head when the
lower part is empty, from the lower part's last extent otherwise. -/
theorem junction {g : Store} {h nx : Nat} {A B : List Nat} (hc : Chain (Nxt g) h (A ++ B))
    (hB : (B = [] ∧ nx = 0) ∨ ∃ B', B = nx :: B') :
    (A = [] → nx = h) ∧ (∀ A' p, A = A' ++ [p] → nx = g "next" p) := by
  obtain ⟨m, hs, hb⟩ := hc.split
  have hm : nx = m := by
    rcases hB with ⟨rfl, rfl⟩ | ⟨B', rfl⟩
    · exact hb.nil_inv.symm
    · exact hb.cons_inv.1.symm
  refine ⟨fun hA => ?_, fun A' p hA => ?_⟩
  · subst hA; cases hs; exact hm
  · subst hA; exact hm.trans (Seg.unsnoc hs).2.2.symm

end VM.KvaRegion
