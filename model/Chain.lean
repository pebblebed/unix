-- Copyright 2026 Pebblebed Management Company, LLC.
/-!
# model/Chain.lean

Intrusive singly linked lists, as proofs see them. A list is the
chain from a head through a successor relation to 0. A module states
its invariant with an explicit list witness (`∃ L, Chain R head L`)
and constructs the new witness at every step; `congr_on` carries a
chain across a step that changes the successor relation only off the
chain's nodes, `unique` lets exported theorems speak about any chain
the reader names once the relation is a function, and `append_last`
is appending at the tail. Used by scheduler/wakelist.lean and
scheduler/runqueue.lean.
-/

namespace Model

theorem mem_of_getLast? {xs : List Nat} {a : Nat} (h : xs.getLast? = some a) : a ∈ xs := by
  obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.1 h; simp

/-- Following `R` from `h` visits exactly `L` and ends at 0. -/
inductive Chain (R : Nat → Nat → Prop) : Nat → List Nat → Prop
  | nil : Chain R 0 []
  | cons {h h' : Nat} {L : List Nat} : h ≠ 0 → R h h' → Chain R h' L → Chain R h (h :: L)

theorem Chain.zero {R : Nat → Nat → Prop} {L : List Nat} (h : Chain R 0 L) : L = [] := by
  cases h with
  | nil => rfl
  | cons h0 _ _ => exact absurd rfl h0

theorem Chain.head_mem {R : Nat → Nat → Prop} {h : Nat} {L : List Nat}
    (hc : Chain R h L) (h0 : h ≠ 0) : h ∈ L := by
  cases hc with
  | nil => exact absurd rfl h0
  | cons _ _ _ => exact List.mem_cons_self

theorem Chain.head_cases {R : Nat → Nat → Prop} {h : Nat} {L : List Nat}
    (hc : Chain R h L) : h = 0 ∨ h ∈ L := by
  cases hc with
  | nil => exact Or.inl rfl
  | cons _ _ _ => exact Or.inr List.mem_cons_self

theorem Chain.uncons {R : Nat → Nat → Prop} {h : Nat} {L : List Nat}
    (hc : Chain R h L) (h0 : h ≠ 0) : ∃ h' L', L = h :: L' ∧ R h h' ∧ Chain R h' L' := by
  cases hc with
  | nil => exact absurd rfl h0
  | cons _ hr hc' => exact ⟨_, _, rfl, hr, hc'⟩

/-- A chain's nodes are not 0. -/
theorem Chain.mem_ne_zero {R : Nat → Nat → Prop} {h : Nat} {L : List Nat}
    (hc : Chain R h L) {a : Nat} (ha : a ∈ L) : a ≠ 0 := by
  induction hc with
  | nil => simp at ha
  | cons h0 _ _ ih =>
    rcases List.mem_cons.1 ha with e | ha'
    · exact e ▸ h0
    · exact ih ha'

/-- Every node has a successor. -/
theorem Chain.succ_of_mem {R : Nat → Nat → Prop} {h : Nat} {L : List Nat}
    (hc : Chain R h L) {a : Nat} (ha : a ∈ L) : ∃ b, R a b := by
  induction hc with
  | nil => simp at ha
  | cons _ hr _ ih =>
    rcases List.mem_cons.1 ha with e | ha'
    · subst e; exact ⟨_, hr⟩
    · exact ih ha'

theorem Chain.congr_on {R R' : Nat → Nat → Prop} {h : Nat} {L : List Nat}
    (hc : Chain R h L) (he : ∀ a, a ∈ L → ∀ b, R a b ↔ R' a b) : Chain R' h L := by
  induction hc with
  | nil => exact .nil
  | cons h0 hr _ ih =>
    exact .cons h0 ((he _ List.mem_cons_self _).1 hr)
      (ih fun a ha b => he a (List.mem_cons_of_mem _ ha) b)

theorem Chain.unique {R : Nat → Nat → Prop} (hf : ∀ a b b', R a b → R a b' → b = b')
    {h : Nat} {L L' : List Nat} (h1 : Chain R h L) (h2 : Chain R h L') : L = L' := by
  induction h1 generalizing L' with
  | nil => exact h2.zero.symm
  | cons h0 hr _ ih =>
    cases h2 with
    | nil => exact absurd rfl h0
    | cons _ hr' hc' =>
      have e := hf _ _ _ hr hr'
      subst e
      exact congrArg _ (ih hc')

/-- The last node of a non-empty chain has successor 0. -/
theorem Chain.last_succ {R : Nat → Nat → Prop} {h : Nat} {L : List Nat}
    (hc : Chain R h L) {a : Nat} (hl : L.getLast? = some a) : R a 0 := by
  induction L generalizing h with
  | nil => simp at hl
  | cons x xs ih =>
    cases hc with
    | cons h0 hr hc' =>
      cases xs with
      | nil =>
        simp at hl; subst hl
        cases hc' with
        | nil => exact hr
      | cons y ys =>
        rw [List.getLast?_cons_cons] at hl
        exact ih hc' hl

/-- Appending at the tail: redirect the last node's successor from 0
to `t`, with `t`'s successor 0. `R'` is `R` except at the last node. -/
theorem Chain.append_last {R R' : Nat → Nat → Prop} {h : Nat} {L : List Nat}
    (hc : Chain R h L) (hnd : L.Nodup) {a t : Nat} (hl : L.getLast? = some a)
    (hR : ∀ x, x ∈ L → x ≠ a → ∀ b, R x b ↔ R' x b)
    (ha : R' a t) (ht : t ≠ 0) (ht0 : R' t 0) : Chain R' h (L ++ [t]) := by
  induction L generalizing h with
  | nil => simp at hl
  | cons x xs ih =>
    cases hc with
    | cons h0 hr hc' =>
      cases xs with
      | nil =>
        simp at hl; subst hl
        exact .cons h0 ha (.cons ht ht0 .nil)
      | cons y ys =>
        rw [List.getLast?_cons_cons] at hl
        have hnd' := List.nodup_cons.1 hnd
        have hxa : x ≠ a := fun e => hnd'.1 (e ▸ mem_of_getLast? hl)
        exact .cons h0 ((hR x List.mem_cons_self hxa _).1 hr)
          (ih hc' hnd'.2 hl (fun z hz hza b => hR z (List.mem_cons_of_mem _ hz) hza b))

/-- Dropping the head. -/
theorem Chain.tail {R : Nat → Nat → Prop} {h h' : Nat} {L : List Nat}
    (hc : Chain R h (h :: L)) (hr : R h h') (hf : ∀ b b', R h b → R h b' → b = b') :
    Chain R h' L := by
  cases hc with
  | cons _ hr' hc' => rw [hf _ _ hr hr']; exact hc'

end Model
