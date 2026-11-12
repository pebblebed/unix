-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Sem
import model.Chain

/-!
# threads/thread_alloc_list.lean

The thread cache as a chain of records, and one lemma for each thing
a section does to it. No program here: memory, what each CPU has in
its hand, and what `Stable` says of the two.

A record is a number, 0 no record. `chead` is the cache's first
unit, `cnext[t]` record `t`'s link (the C's `reap_next`, which is the
zombie list's while the record is out of the cache), `cfree` the
count the boot harness prints, and `born[t]` a ghost: 1 once
`unit_new` has made the record. A CPU's view is the record in its
hand, 0 for none.

`Stable`: the cached units are a chain from the head with no
repeats, each a record that was made; a record in a hand was made,
is not cached and is in no other hand; the count is the chain's
length.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Threads.Alloc
open Model

/-- A cached unit's link. -/
def Nxt (g : Store) (a b : Nat) : Prop := g "cnext" a = b

structure Lists {n : Nat} (g : Store) (V : Fin n → Nat) (L : List Nat) : Prop where
  ch : Chain (Nxt g) (g "chead" 0) L
  nd : L.Nodup
  born : ∀ t, t ∈ L → g "born" t = 1
  heldB : ∀ j, V j ≠ 0 → g "born" (V j) = 1
  heldNL : ∀ j, V j ≠ 0 → V j ∉ L
  apart : ∀ i j, i ≠ j → V i ≠ 0 → V i ≠ V j
  cnt : g "cfree" 0 = L.length

/-- The cache outside every section's body. -/
def Stable {n : Nat} (g : Store) (V : Fin n → Nat) : Prop := ∃ L, Lists g V L

theorem upd_upd {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b b' : β) :
    upd (upd f a b) a b' = upd f a b' := by
  funext x; by_cases h : x = a <;> simp [upd_apply, h]

theorem upd_self' {α β : Type} [DecidableEq α] (f : α → β) (a : α) : upd f a (f a) = f := by
  funext x; by_cases h : x = a <;> simp [upd_apply, h]

/-- Memory changed off the cache: the head and the count are the
same, the links of records in no hand are the same, and a record that
was made is still made. -/
theorem Stable.congr {n : Nat} {g g' : Store} {V : Fin n → Nat} (h : Stable g V)
    (hhd : g' "chead" 0 = g "chead" 0)
    (hnx : ∀ t, (∀ j, V j ≠ t) → g' "cnext" t = g "cnext" t)
    (hb : ∀ t, g "born" t = 1 → g' "born" t = 1)
    (hc : g' "cfree" 0 = g "cfree" 0) : Stable g' V := by
  obtain ⟨L, h⟩ := h
  refine ⟨L, ?_, h.nd, fun t ht => hb t (h.born t ht), fun j hj => hb _ (h.heldB j hj), h.heldNL,
    h.apart, by rw [hc]; exact h.cnt⟩
  rw [hhd]
  refine h.ch.congr_on fun a ha b => ?_
  have : ∀ j, V j ≠ a := fun j e => h.heldNL j (by rw [e]; exact h.ch.mem_ne_zero ha) (e ▸ ha)
  simp only [Nxt, hnx a this]

/-- The cache's head is in nobody's hand. -/
theorem Stable.head_free {n : Nat} {g : Store} {V : Fin n → Nat} (h : Stable g V)
    (h0 : g "chead" 0 ≠ 0) (j : Fin n) : V j ≠ g "chead" 0 := by
  obtain ⟨L, h⟩ := h
  intro e
  exact h.heldNL j (by rw [e]; exact h0) (e ▸ h.ch.head_mem h0)

theorem Stable.held_apart {n : Nat} {g : Store} {V : Fin n → Nat} (h : Stable g V) {i j : Fin n}
    (hij : i ≠ j) (hi : V i ≠ 0) : V i ≠ V j := by
  obtain ⟨L, h⟩ := h
  exact h.apart i j hij hi

/-- `unit_new`'s step: a record that was not made is, and is in its
maker's hand. -/
theorem Stable.claim {n : Nat} {g : Store} {V : Fin n → Nat} (h : Stable g V) (k : Fin n)
    {u : Nat} (h0 : g "born" u = 0) (hk : V k = 0) : Stable (g.set "born" u 1) (upd V k u) := by
  obtain ⟨L, h⟩ := h
  have hV : ∀ j, j ≠ k → upd V k u j = V j := fun j hjk => by simp [upd_apply, hjk]
  have hb : ∀ t, g "born" t = 1 → (g.set "born" u 1) "born" t = 1 := fun t ht => by
    simp only [Store.set_def]; split
    · rfl
    · exact ht
  have hne : ∀ t, g "born" t = 1 → t ≠ u := fun t ht e => by rw [e, h0] at ht; cases ht
  have hN : Nxt (g.set "born" u 1) = Nxt g := by funext a b; simp [Nxt, Store.set_def]
  refine ⟨L, by rw [hN]; simpa [Store.set_def] using h.ch, h.nd, fun t ht => hb t (h.born t ht),
    fun j hj => ?_, fun j hj => ?_, fun i j hij hi => ?_, by simpa [Store.set_def] using h.cnt⟩
  · by_cases hjk : j = k
    · subst hjk; simp [Store.set_def]
    · rw [hV j hjk] at hj ⊢; exact hb _ (h.heldB j hj)
  · by_cases hjk : j = k
    · subst hjk; simp only [upd_same]
      exact fun hm => hne u (h.born u hm) rfl
    · rw [hV j hjk] at hj ⊢; exact h.heldNL j hj
  · by_cases hik : i = k
    · subst hik
      have hjk : j ≠ i := fun e => hij e.symm
      rw [hV j hjk]; simp only [upd_same] at hi ⊢
      intro e
      exact hne (V j) (h.heldB j (by rw [← e]; exact hi)) e.symm
    · rw [hV i hik] at hi ⊢
      by_cases hjk : j = k
      · subst hjk; simp only [upd_same]
        exact fun e => hne _ (h.heldB i hi) e
      · rw [hV j hjk]; exact h.apart i j hij hi

/-- The push: the record in `k`'s hand joins the cache. -/
theorem Stable.push {n : Nat} {g : Store} {V : Fin n → Nat} (h : Stable g V) (k : Fin n) {t : Nat}
    (hk : V k = t) (ht : t ≠ 0) :
    Stable (((g.set "cnext" t (g "chead" 0)).set "chead" 0 t).set "cfree" 0 (g "cfree" 0 + 1))
      (upd V k 0) := by
  obtain ⟨L, h⟩ := h
  have hV : ∀ j, j ≠ k → upd V k 0 j = V j := fun j hjk => by simp [upd_apply, hjk]
  have hnl : t ∉ L := by have := h.heldNL k (by rw [hk]; exact ht); rwa [hk] at this
  refine ⟨t :: L, ?_, List.nodup_cons.2 ⟨hnl, h.nd⟩, fun a ha => ?_, fun j hj => ?_,
    fun j hj => ?_, fun i j hij hi => ?_, by simp [Store.set_def, h.cnt]⟩
  · have e : (((g.set "cnext" t (g "chead" 0)).set "chead" 0 t).set "cfree" 0 (g "cfree" 0 + 1))
        "chead" 0 = t := by simp [Store.set_def]
    rw [e]
    refine .cons ht (by simp [Nxt, Store.set_def]) (h.ch.congr_on fun a ha b => ?_)
    have : a ≠ t := fun e => hnl (e ▸ ha)
    simp [Nxt, Store.set_def, this]
  · rcases List.mem_cons.1 ha with rfl | ha
    · have := h.heldB k (by rw [hk]; exact ht); rw [hk] at this
      simpa [Store.set_def] using this
    · simpa [Store.set_def] using h.born a ha
  · by_cases hjk : j = k
    · subst hjk; simp at hj
    · rw [hV j hjk] at hj ⊢; simpa [Store.set_def] using h.heldB j hj
  · by_cases hjk : j = k
    · subst hjk; simp at hj
    · rw [hV j hjk] at hj ⊢
      intro hm
      rcases List.mem_cons.1 hm with e | hm
      · have := h.apart j k hjk hj; rw [hk] at this; exact this e
      · exact h.heldNL j hj hm
  · by_cases hik : i = k
    · subst hik; simp at hi
    · rw [hV i hik] at hi ⊢
      by_cases hjk : j = k
      · subst hjk; simpa using hi
      · rw [hV j hjk]; exact h.apart i j hij hi

/-- The pop: the cache's first unit leaves it for `k`'s hand. -/
theorem Stable.pop {n : Nat} {g : Store} {V : Fin n → Nat} (h : Stable g V) (k : Fin n) {t : Nat}
    (hk : V k = 0) (hhd : g "chead" 0 = t) (ht : t ≠ 0) :
    Stable (((g.set "chead" 0 (g "cnext" t)).set "cnext" t 0).set "cfree" 0 (g "cfree" 0 - 1))
      (upd V k t) := by
  obtain ⟨L, h⟩ := h
  obtain ⟨h', L', hL, hr, hch⟩ := h.ch.uncons (by rw [hhd]; exact ht)
  rw [hhd] at hL hr
  have hr' : g "cnext" t = h' := hr
  have hnd := h.nd
  rw [hL] at hnd
  obtain ⟨hnotin, hnd'⟩ := List.nodup_cons.1 hnd
  have hin : t ∈ L := by rw [hL]; exact List.mem_cons_self
  have hV : ∀ j, j ≠ k → upd V k t j = V j := fun j hjk => by simp [upd_apply, hjk]
  refine ⟨L', ?_, hnd', fun a ha => ?_, fun j hj => ?_, fun j hj => ?_, fun i j hij hi => ?_, ?_⟩
  · have e : (((g.set "chead" 0 (g "cnext" t)).set "cnext" t 0).set "cfree" 0 (g "cfree" 0 - 1))
        "chead" 0 = h' := by simp [Store.set_def, hr']
    rw [e]
    refine hch.congr_on fun a ha b => ?_
    have : a ≠ t := fun e => hnotin (e ▸ ha)
    simp [Nxt, Store.set_def, this]
  · simpa [Store.set_def] using h.born a (by rw [hL]; exact List.mem_cons_of_mem _ ha)
  · by_cases hjk : j = k
    · subst hjk; simp only [upd_same]; simpa [Store.set_def] using h.born t hin
    · rw [hV j hjk] at hj ⊢; simpa [Store.set_def] using h.heldB j hj
  · by_cases hjk : j = k
    · subst hjk; simpa using hnotin
    · rw [hV j hjk] at hj ⊢
      exact fun hm => h.heldNL j hj (by rw [hL]; exact List.mem_cons_of_mem _ hm)
  · by_cases hik : i = k
    · subst hik
      have hjk : j ≠ i := fun e => hij e.symm
      rw [hV j hjk]; simp only [upd_same]
      intro e
      by_cases hj0 : V j = 0
      · exact ht (e.trans hj0)
      · exact h.heldNL j hj0 (e ▸ hin)
    · rw [hV i hik] at hi ⊢
      by_cases hjk : j = k
      · subst hjk; simp only [upd_same]
        exact fun e => h.heldNL i hi (e ▸ hin)
      · rw [hV j hjk]; exact h.apart i j hij hi
  · have := h.cnt; rw [hL] at this
    simp [Store.set_def, this]

theorem Stable.held_born {n : Nat} {g : Store} {V : Fin n → Nat} (h : Stable g V) (j : Fin n)
    (hj : V j ≠ 0) : g "born" (V j) = 1 := by
  obtain ⟨L, h⟩ := h
  exact h.heldB j hj

theorem Stable.head_born {n : Nat} {g : Store} {V : Fin n → Nat} (h : Stable g V)
    (h0 : g "chead" 0 ≠ 0) : g "born" (g "chead" 0) = 1 := by
  obtain ⟨L, h⟩ := h
  exact h.born _ (h.ch.head_mem h0)

end Threads.Alloc
