-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Chain
import model.Sem

/-!
# time/callout_list.lean

A doubly linked list as memory: what one store of the callout code
does to it. The list from a head `h` over a link relation `R` is
model/Chain.lean's `Chain R h L`; a place in it has `A` behind and
`B` ahead, `L = A ++ B`, the last of `A` (or null) behind it and the
head of `B` (or null) ahead. The first family's lists were sorted and
singly linked, and its walks stood at such places; since PLAN.md's
X12c a place is found by a callout's back link.

* `chain_insert`: with the new node's link already at the head of `B`,
  the one store that points the last of `A` (or the head word) at it
  makes the chain `A ++ co :: B`.
* `chain_unlink`: the one store that points the last of `A` (or the
  head word) past `co` makes the chain `A ++ B`.
* `PrevOK`, `PrevCut`: the back links, whole and as an unlink leaves
  them until its second store (`PrevCut.fix`).
* `cut_unlink`: a list cut at a cursor stays cut there when a callout
  that is not the cursor's is unlinked.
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

/-! ## Back links, and a list cut at a cursor (PLAN.md, X12c) -/

/-- Every callout's back link is the callout before it, `p` before
the first. -/
def PrevOK (g : Store) : Nat → List Nat → Prop
  | _, [] => True
  | p, x :: r => g "cprev" x = p ∧ PrevOK g x r

theorem last0_cons (a : Nat) (A : List Nat) : last0 (a :: A) = if A = [] then a else last0 A := by
  cases A <;> simp [last0]

theorem PrevOK.append {g : Store} : ∀ {A : List Nat} {p : Nat} {B : List Nat},
    PrevOK g p (A ++ B) ↔ PrevOK g p A ∧ PrevOK g (if A = [] then p else last0 A) B
  | [], p, B => by simp [PrevOK]
  | a :: A, p, B => by
    simp only [List.cons_append, PrevOK, PrevOK.append (A := A), last0_cons, reduceCtorEq, ite_false,
      and_assoc]

/-- From the head: the part ahead of a cut starts at the last of the
part behind. -/
theorem PrevOK.append0 {g : Store} {A B : List Nat} :
    PrevOK g 0 (A ++ B) ↔ PrevOK g 0 A ∧ PrevOK g (last0 A) B := by
  rw [PrevOK.append]
  cases A <;> simp [last0]

theorem PrevOK.congr {g g' : Store} : ∀ {L : List Nat} {p : Nat},
    (∀ x ∈ L, g' "cprev" x = g "cprev" x) → PrevOK g p L → PrevOK g' p L
  | [], _, _, _ => trivial
  | x :: _, _, he, h =>
    ⟨(he x List.mem_cons_self).trans h.1,
     PrevOK.congr (fun y hy => he y (List.mem_cons_of_mem _ hy)) h.2⟩

/-- A listed callout's back link finds its place: no walk. -/
theorem PrevOK.split {g : Store} {L : List Nat} {x : Nat} (h : PrevOK g 0 L) (hx : x ∈ L) :
    ∃ A B, L = A ++ x :: B ∧ g "cprev" x = last0 A := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hx
  exact ⟨A, B, rfl, (PrevOK.append0.1 h).2.1⟩

/-- What an unlink leaves of the back links: right behind the cut,
and right ahead of it but for the first, which still names the
callout that left. -/
def PrevCut (g : Store) (A B : List Nat) : Prop :=
  PrevOK g 0 A ∧ ∀ b r, B = b :: r → PrevOK g b r

theorem PrevCut.of_ok {g : Store} {A B : List Nat} {x : Nat} (h : PrevOK g 0 (A ++ x :: B)) :
    PrevCut g A B := by
  obtain ⟨hA, -, hB⟩ := PrevOK.append0.1 h
  refine ⟨hA, fun b r e => ?_⟩
  subst e; exact hB.2

theorem PrevCut.nil {g : Store} {A : List Nat} (h : PrevCut g A []) : PrevOK g 0 (A ++ []) :=
  PrevOK.append0.2 ⟨h.1, trivial⟩

/-- The store that mends them. -/
theorem PrevCut.fix {g : Store} {A : List Nat} {b : Nat} {r : List Nat} (h : PrevCut g A (b :: r))
    (hnd : (A ++ b :: r).Nodup) :
    PrevOK (g.set "cprev" b (last0 A)) 0 (A ++ b :: r) := by
  have hbA : b ∉ A := fun hb => (List.nodup_append.1 hnd).2.2 b hb b List.mem_cons_self rfl
  have hbr : b ∉ r := (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1
  refine PrevOK.append0.2 ⟨PrevOK.congr (fun x hx => ?_) h.1, ?_, PrevOK.congr (fun x hx => ?_) (h.2 b r rfl)⟩
  · rw [Store.set_def]; split
    · rename_i e; exact absurd (e.2 ▸ hx) hbA
    · rfl
  · simp [Store.set_def]
  · rw [Store.set_def]; split
    · rename_i e; exact absurd (e.2 ▸ hx) hbr
    · rfl

/-- A listed callout links to the one after it. -/
theorem chain_next {R : Nat → Nat → Prop} {h x : Nat} {A B : List Nat} (hc : Chain R h (A ++ x :: B)) :
    R x (head0 B) := by
  have := Chain.drop hc
  cases this with
  | cons _ hr hc' => rw [← hc'.head_eq]; exact hr

/-- A list cut at a cursor, and a callout that is not the cursor's
unlinked from it: the cut stands, the cursor where it was, and
nothing joins the part behind it. -/
theorem cut_unlink {A1 B1 A B : List Nat} {x : Nat} (he : A1 ++ B1 = A ++ x :: B)
    (hnd : (A ++ x :: B).Nodup) (hx : head0 B1 ≠ x) :
    ∃ A1' B1', A ++ B = A1' ++ B1' ∧ head0 B1' = head0 B1 ∧ ∀ a ∈ A1', a ∈ A1 ∧ a ≠ x := by
  have hxA : x ∉ A := fun hb => (List.nodup_append.1 hnd).2.2 x hb x List.mem_cons_self rfl
  have hxB : x ∉ B := (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1
  rcases List.append_eq_append_iff.1 he with ⟨C, hA, hB⟩ | ⟨C, hA, hB⟩
  · -- the cut is behind `x`: `A = A1 ++ C`, `B1 = C ++ x :: B`
    cases C with
    | nil => simp at hB; subst hB; exact absurd rfl hx
    | cons c C =>
      subst hA; subst hB
      refine ⟨A1, c :: C ++ B, by simp, rfl, fun a ha => ⟨ha, ?_⟩⟩
      rintro rfl; exact hxA (List.mem_append_left _ ha)
  · -- the cut is ahead of `x`: `A1 = A ++ C`, `x :: B = C ++ B1`
    cases C with
    | nil => simp at hB; subst hB; exact absurd rfl hx
    | cons c C =>
      simp only [List.cons_append, List.cons.injEq] at hB
      obtain ⟨rfl, rfl⟩ := hB
      subst hA
      refine ⟨A ++ C, B1, by simp, rfl, fun a ha => ?_⟩
      rcases List.mem_append.1 ha with h1 | h1
      · exact ⟨List.mem_append_left _ h1, fun e => hxA (e ▸ h1)⟩
      · exact ⟨List.mem_append_right _ (List.mem_cons_of_mem _ h1),
          fun e => hxB (List.mem_append_left _ (e ▸ h1))⟩

end Time.Callout
