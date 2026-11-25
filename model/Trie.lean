-- Copyright 2026 Pebblebed Management Company, LLC.

/-!
# model/Trie.lean

A check over a listing, for the kernel, without the walk to each
index (HACKING.md, "Slow step theorems": a check the kernel runs is
quadratic if it indexes a list).

A check of a program's text that `decide +kernel` runs instruction by
instruction (`simOK` against a specification, a footprint's discipline)
is written `(List.range' lo n).all fun p => match L[p]? with ...`, and
inside it a table is read at `p`, at `p + 1` and at a branch's target
(`phiTable.getD p`). The kernel reaches `L[p]?` by `p` steps down the
list, each some dozens of reductions: over a listing of 2457
instructions that is three quarters of the time of the first descriptor
table's refinement check and nearly all of its x86-TSO check (PLAN.md,
X7). Two remedies, neither changing what is checked:

* `seqAll f lo L'`: the check run down the list, an instruction a
  step. `all_range'_seq` says a chunk's check by index is `seqAll`
  over the chunk cut out of the listing (`(L.drop lo).take n`: one
  walk a chunk);
* `Tr`: a table as a binary trie, read in as many steps as the
  index has bits. `Tr.holds t 0 L` is the kernel's check, down the
  list once, that the trie has `L`'s elements at `L`'s indices, and
  `Tr.idx_eq` then gives `t.idx n i = L[i]?` at every `i`. A module
  rewrites its table to the trie before the kernel evaluates
  (files/fdg_cinv.lean: `rmap_eq`), and its definitions stay as they
  are. `#eval IO.println (Tr.ofList L).src` prints the trie of a
  list of numbers, to paste.
-/

namespace Model

/-- A table as a binary trie: the root is index 0, the left subtree
the odd indices, the right the even ones above 0, each halved. -/
inductive Tr (α : Type) where
  | nil : Tr α
  | node (v : Option α) (l r : Tr α) : Tr α

namespace Tr
variable {α : Type}

instance : Inhabited (Tr α) := ⟨.nil⟩

def get : Tr α → Nat → Option α
  | .nil, _ => none
  | .node v l r, i =>
    if i = 0 then v else if (i - 1) % 2 = 0 then l.get ((i - 1) / 2) else r.get ((i - 1) / 2)

/-- The trie has the list's elements from index `i` on. -/
def holds [DecidableEq α] (t : Tr α) : Nat → List α → Bool
  | _, [] => true
  | i, a :: r => decide (t.get i = some a) && holds t (i + 1) r

/-- The trie read as a list of length `n`. -/
def idx (t : Tr α) (n i : Nat) : Option α := if i < n then t.get i else none

theorem holds_get [DecidableEq α] {t : Tr α} {L : List α} {j : Nat} (h : t.holds j L = true)
    {i : Nat} {a : α} (hi : L[i]? = some a) : t.get (j + i) = some a := by
  induction L generalizing j i with
  | nil => simp at hi
  | cons b r ih =>
    simp only [holds, Bool.and_eq_true, decide_eq_true_eq] at h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      rw [← hi]; exact h.1
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi
      have := ih h.2 hi
      rwa [Nat.add_assoc, Nat.add_comm 1 i] at this

/-- **The trie is the list.** -/
theorem idx_eq [DecidableEq α] {t : Tr α} {L : List α} {n : Nat} (h : t.holds 0 L = true)
    (hn : L.length = n) (i : Nat) : t.idx n i = L[i]? := by
  unfold idx
  by_cases hi : i < n
  · simp only [hi, ite_true]
    have hl : i < L.length := by omega
    have := holds_get h (List.getElem?_eq_getElem hl)
    rw [Nat.zero_add] at this
    rw [this, List.getElem?_eq_getElem hl]
  · simp only [hi, ite_false]
    exact (List.getElem?_eq_none (by omega)).symm

/-- The trie of a list, for printing. -/
partial def ofList (L : Array α) : Tr α :=
  let rec go (i : Nat) (step : Nat) : Tr α :=
    if i < L.size then .node L[i]? (go (i + step) (2 * step)) (go (i + 2 * step) (2 * step))
    else .nil
  go 0 1

/-- The trie as Lean source. -/
def src : Tr Nat → String
  | .nil => ".nil"
  | .node (some v) .nil .nil => s!"(.node (some {v}) .nil .nil)"
  | .node v l r => s!"(.node ({repr v}) {l.src} {r.src})"

end Tr

/-- A check run down a list, an element a step, from index `lo`. -/
def seqAll {α : Type} (f : Nat → α → Bool) : Nat → List α → Bool
  | _, [] => true
  | p, a :: r => f p a && seqAll f (p + 1) r

theorem seqAll_get {α : Type} {f : Nat → α → Bool} {L : List α} {lo : Nat}
    (h : seqAll f lo L = true) {i : Nat} {a : α} (hi : L[i]? = some a) : f (lo + i) a = true := by
  induction L generalizing lo i with
  | nil => simp at hi
  | cons b r ih =>
    simp only [seqAll, Bool.and_eq_true] at h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      rw [← hi]; exact h.1
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi
      have := ih h.2 hi
      rwa [Nat.add_assoc, Nat.add_comm 1 i] at this

/-- **A chunk's check by index is the check down the chunk.** If the
check passes down `(L.drop lo).take n`, it passes at every index of
`List.range' lo n`: `g` is the check at an index (a `match` on
`L[p]?` that is `f p a` at an element and `true` past the end). -/
theorem all_range'_seq {α : Type} {f : Nat → α → Bool} {g : Nat → Bool} {L : List α} {lo n : Nat}
    (hg : ∀ p a, L[p]? = some a → g p = f p a) (hnone : ∀ p, L[p]? = none → g p = true)
    (h : seqAll f lo ((L.drop lo).take n) = true) : (List.range' lo n).all g = true := by
  rw [List.all_eq_true]
  intro p hp
  obtain ⟨h1, h2⟩ := List.mem_range'_1.1 hp
  cases hc : L[p]? with
  | none => exact hnone p hc
  | some a =>
    rw [hg p a hc]
    have e : ((L.drop lo).take n)[p - lo]? = some a := by
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop]
      rw [show lo + (p - lo) = p by omega]; exact hc
    have := seqAll_get h e
    rwa [show lo + (p - lo) = p by omega] at this

end Model
