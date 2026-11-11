-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Chain
import model.Sem

/-!
# time/callout_list.lean

A sorted singly linked list as memory: what one store of the callout
code does to it. The list from a head `h` over a link relation `R` is
model/Chain.lean's `Chain R h L`; a walk has passed `A` and stands
before `B`, `L = A ++ B`, its trailing pointer the last of `A` (or
null) and its cursor the head of `B` (or null).

* `chain_insert`: with the new node's link already at the head of `B`,
  the one store that points the last of `A` (or the head word) at it
  makes the chain `A ++ co :: B`.
* `chain_unlink`: the one store that points the last of `A` (or the
  head word) past `co` makes the chain `A ++ B`.
* `sorted_insert`: sortedness of the result, from what the walk knows.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Time.Callout
open Model

/-- The head of a list, or null. -/
def head0 : List Nat → Nat
  | [] => 0
  | x :: _ => x

/-- The last of a list, or null. -/
def last0 : List Nat → Nat
  | [] => 0
  | [x] => x
  | _ :: y :: r => last0 (y :: r)

theorem last0_mem : ∀ {A : List Nat}, A ≠ [] → last0 A ∈ A
  | [], h => absurd rfl h
  | [x], _ => by simp [last0]
  | _ :: y :: r, _ => List.mem_cons_of_mem _ (last0_mem (A := y :: r) (by simp))

theorem last0_snoc : ∀ (A : List Nat) (x : Nat), last0 (A ++ [x]) = x
  | [], x => rfl
  | [a], x => rfl
  | a :: b :: r, x => by
    have := last0_snoc (b :: r) x
    simpa [last0] using this

/-- A chain starts at its list's head. -/
theorem _root_.Model.Chain.head_eq {R : Nat → Nat → Prop} {h : Nat} {L : List Nat} (hc : Chain R h L) :
    h = head0 L := by
  cases hc with
  | nil => rfl
  | cons _ _ _ => rfl

/-- A chain over links that only gain. -/
theorem _root_.Model.Chain.mono_on {R R' : Nat → Nat → Prop} {h : Nat} {L : List Nat}
    (hc : Chain R h L) (he : ∀ a, a ∈ L → ∀ b, R a b → R' a b) : Chain R' h L := by
  induction hc with
  | nil => exact .nil
  | cons h0 hr _ ih =>
    exact .cons h0 (he _ List.mem_cons_self _ hr) (ih fun a ha b => he a (List.mem_cons_of_mem _ ha) b)

/-- The chain past a prefix. -/
theorem _root_.Model.Chain.drop {R : Nat → Nat → Prop} : ∀ {A : List Nat} {h : Nat} {B : List Nat},
    Chain R h (A ++ B) → Chain R (head0 B) B
  | [], h, B, hc => by
    have hc0 : Chain R h B := hc
    rw [← hc0.head_eq]; exact hc0
  | a :: A, h, B, hc => by
    cases hc with
    | cons _ _ hc' => exact Model.Chain.drop (A := A) hc'

/-- The last node of a passed prefix links to the cursor. -/
theorem _root_.Model.Chain.last_link {R : Nat → Nat → Prop} : ∀ {A : List Nat} {h : Nat} {B : List Nat},
    A ≠ [] → Chain R h (A ++ B) → R (last0 A) (head0 B)
  | [], _, _, hne, _ => absurd rfl hne
  | [a], h, B, _, hc => by
    cases hc with
    | cons _ hr hc' =>
      have hc0 : Chain R _ B := hc'
      rw [← hc0.head_eq]; exact hr
  | a :: b :: r, h, B, _, hc => by
    cases hc with
    | cons _ _ hc' => exact Model.Chain.last_link (A := b :: r) (by simp) hc'

/-- The insert's last store. `R'` is the links after it: as before but
at the last of `A`, which now links to `co`; `co` links to the head of
`B` already. The chain from the new head is `A ++ co :: B`. -/
theorem chain_insert {R R' : Nat → Nat → Prop} {co : Nat} {B : List Nat} (hco : co ≠ 0)
    (hlink : R' co (head0 B)) :
    ∀ {A : List Nat} {h : Nat}, Chain R h (A ++ B) → (A ++ B).Nodup →
      (∀ a b, a ∈ A ++ B → a ≠ last0 A → R a b → R' a b) →
      (A ≠ [] → R' (last0 A) co) →
      Chain R' (if A = [] then co else h) (A ++ co :: B)
  | [], h, hc, _, hsame, _ => by
    simp only [ite_true, List.nil_append]
    refine Chain.cons hco hlink ?_
    have hB := Model.Chain.drop (A := []) hc
    refine hB.mono_on (fun a ha b hr => hsame a b ha ?_ hr)
    intro e
    exact (Chain.mem_ne_zero hB ha) (by simpa [last0] using e)
  | [a], h, hc, hnd, hsame, hlast => by
    simp only [List.cons_ne_nil, ite_false]
    cases hc with
    | cons h0 hr hc' =>
      refine Chain.cons h0 (hlast (by simp)) ?_
      refine Chain.cons hco hlink ?_
      have hB : Chain R (head0 B) B := by
        have hc0 : Chain R _ B := hc'
        rw [← hc0.head_eq]; exact hc0
      refine hB.mono_on (fun x hx b hrx => hsame x b (List.mem_cons_of_mem _ hx) ?_ hrx)
      intro e
      have : x = a := by simpa [last0] using e
      subst this
      exact (List.nodup_cons.1 hnd).1 hx
  | a :: b :: r, h, hc, hnd, hsame, hlast => by
    simp only [List.cons_ne_nil, ite_false]
    cases hc with
    | @cons _ h' _ h0 hr hc' =>
      have hne : a ≠ last0 (a :: b :: r) := by
        intro e
        have hm : last0 (b :: r) ∈ b :: r := last0_mem (by simp)
        have : a ∈ b :: r ++ B := List.mem_append_left _ (by rw [e]; exact hm)
        exact (List.nodup_cons.1 hnd).1 this
      have ih := chain_insert hco hlink (A := b :: r) hc' (List.nodup_cons.1 hnd).2
        (fun x y hx hxl hrx => hsame x y (List.mem_cons_of_mem _ hx) hxl hrx)
        (fun _ => hlast (by simp))
      simp only [List.cons_ne_nil, ite_false] at ih
      have hh' : h' = b := by
        have := hc'.head_eq; simpa [head0] using this
      subst hh'
      exact Chain.cons h0 (hsame a _ List.mem_cons_self hne hr) ih

/-- The unlink's store. `R'` is the links after it: as before but at
the last of `A`, which now links past `co`. The chain from the new
head is `A ++ B`. -/
theorem chain_unlink {R R' : Nat → Nat → Prop} {co : Nat} {B : List Nat} :
    ∀ {A : List Nat} {h : Nat}, Chain R h (A ++ co :: B) → (A ++ co :: B).Nodup →
      (∀ a b, a ∈ A ++ co :: B → a ≠ last0 A → R a b → R' a b) →
      (A ≠ [] → R' (last0 A) (head0 B)) →
      Chain R' (if A = [] then head0 B else h) (A ++ B)
  | [], h, hc, hnd, hsame, _ => by
    simp only [ite_true, List.nil_append] at hc hnd ⊢
    cases hc with
    | cons h0 hr hc' =>
      have hB : Chain R (head0 B) B := by
        have hc0 : Chain R _ B := hc'
        rw [← hc0.head_eq]; exact hc0
      refine hB.mono_on (fun a ha b hrx => hsame a b (List.mem_cons_of_mem _ ha) ?_ hrx)
      intro e
      exact (Chain.mem_ne_zero hB ha) (by simpa [last0] using e)
  | [a], h, hc, hnd, hsame, hlast => by
    simp only [List.cons_ne_nil, ite_false]
    cases hc with
    | cons h0 hr hc' =>
      cases hc' with
      | cons h0' hr' hc'' =>
        refine Chain.cons h0 (hlast (by simp)) ?_
        have hB : Chain R (head0 B) B := by
          have hc0 : Chain R _ B := hc''
          rw [← hc0.head_eq]; exact hc0
        refine hB.mono_on (fun x hx b hrx =>
          hsame x b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)) ?_ hrx)
        intro e
        have : x = a := by simpa [last0] using e
        subst this
        exact (List.nodup_cons.1 hnd).1 (List.mem_cons_of_mem _ hx)
  | a :: b :: r, h, hc, hnd, hsame, hlast => by
    simp only [List.cons_ne_nil, ite_false]
    cases hc with
    | @cons _ h' _ h0 hr hc' =>
      have hne : a ≠ last0 (a :: b :: r) := by
        intro e
        have hm : last0 (b :: r) ∈ b :: r := last0_mem (by simp)
        have : a ∈ b :: r ++ co :: B := List.mem_append_left _ (by rw [e]; exact hm)
        exact (List.nodup_cons.1 hnd).1 this
      have ih := chain_unlink (A := b :: r) hc' (List.nodup_cons.1 hnd).2
        (fun x y hx hxl hrx => hsame x y (List.mem_cons_of_mem _ hx) hxl hrx)
        (fun _ => hlast (by simp))
      simp only [List.cons_ne_nil, ite_false] at ih
      have hh' : h' = b := by
        have := hc'.head_eq; simpa [head0] using this
      subst hh'
      exact Chain.cons h0 (hsame a _ List.mem_cons_self hne hr) ih

/-- Sorted by a key. -/
def SortedBy (key : Nat → Nat) (L : List Nat) : Prop := L.Pairwise (fun a b => key a ≤ key b)

/-- The insert keeps the order: everything passed is due no later, and
the walk stopped before a node due later (or at the end). -/
theorem sorted_insert {key : Nat → Nat} {A B : List Nat} {co : Nat}
    (hs : SortedBy key (A ++ B)) (hA : ∀ a ∈ A, key a ≤ key co)
    (hB : B ≠ [] → key co ≤ key (head0 B)) : SortedBy key (A ++ co :: B) := by
  unfold SortedBy at *
  rw [List.pairwise_append] at hs ⊢
  obtain ⟨h1, h2, h3⟩ := hs
  have hBall : ∀ b ∈ B, key co ≤ key b := by
    intro b hb
    cases B with
    | nil => simp at hb
    | cons x xs =>
      have hx := hB (by simp)
      simp only [head0] at hx
      rcases List.mem_cons.1 hb with e | e
      · rw [e]; exact hx
      · exact Nat.le_trans hx ((List.pairwise_cons.1 h2).1 b e)
  refine ⟨h1, List.pairwise_cons.2 ⟨hBall, h2⟩, fun a ha b hb => ?_⟩
  rcases List.mem_cons.1 hb with e | e
  · rw [e]; exact hA a ha
  · exact h3 a ha b e

/-- Taking a node out keeps the order. -/
theorem sorted_unlink {key : Nat → Nat} {A B : List Nat} {co : Nat}
    (hs : SortedBy key (A ++ co :: B)) : SortedBy key (A ++ B) := by
  unfold SortedBy at *
  rw [List.pairwise_append] at hs ⊢
  obtain ⟨h1, h2, h3⟩ := hs
  exact ⟨h1, (List.pairwise_cons.1 h2).2, fun a ha b hb => h3 a ha b (List.mem_cons_of_mem _ hb)⟩

end Time.Callout
