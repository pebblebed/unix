-- Copyright 2026 Pebblebed Management Company, LLC.
import files.naming
import files.path_run

/-!
# files/walk_text.lean

Between a path's bytes in memory and files/naming.lean's lists: what
files/path_run.lean's theorems ask of the bytes at a cursor (so many
that are no slash, then so many slashes) in terms of the list that
is there (`Str`), and the walk's function unfolded one turn of its
loop at a time (`walkZ_end`, `walkZ_pop`, and `walkZ_long` to
`walkZ_push` for a component, by what it meets; `walkZ_last` for the
component a walk to the parent does not step).
-/

set_option warningAsError true

namespace Files.Walk
open Model Files.Naming

/-- The bytes at `p` are the list, none of them NUL, and then a NUL. -/
def Str (g : Store) : Nat → List Nat → Prop
  | p, [] => g "pbyte" p = 0
  | p, b :: t => g "pbyte" p = b ∧ b ≠ 0 ∧ Str g (p + 1) t

/-- The same text in a memory with the same bytes. -/
theorem Str.congr {g g' : Store} (h : ∀ i, g' "pbyte" i = g "pbyte" i) :
    ∀ {p : Nat} {s : List Nat}, Str g p s → Str g' p s
  | _, [], hs => by simpa [Str, h] using hs
  | _, _ :: _, hs => ⟨by rw [h]; exact hs.1, hs.2.1, Str.congr h hs.2.2⟩

theorem Str.nil_iff {g : Store} {p : Nat} {s : List Nat} (h : Str g p s) : g "pbyte" p = 0 ↔ s = [] := by
  cases s with
  | nil => simpa [Str] using h
  | cons b t => simp [h.1, h.2.1]

/-- The slashes at a cursor. -/
theorem Str.slashes {g : Store} : ∀ {p : Nat} {s : List Nat}, Str g p s →
    ∃ k, (∀ j, j < k → g "pbyte" (p + j) = 47) ∧ g "pbyte" (p + k) ≠ 47 ∧ Str g (p + k) (skip s) ∧
      (k = 0 ↔ s.head? ≠ some 47)
  | p, [], h => ⟨0, by simp, by simpa [Str] using (show g "pbyte" p ≠ 47 by simp [Str] at h; simp [h]),
      by simpa [skip] using h, by simp⟩
  | p, b :: t, h => by
    by_cases hb : b = 47
    · obtain ⟨k, h1, h2, h3, _⟩ := Str.slashes h.2.2
      refine ⟨k + 1, fun j hj => ?_, ?_, ?_, by simp [hb]⟩
      · cases j with
        | zero => simpa [hb] using h.1
        | succ j => have := h1 j (by omega); rwa [Nat.add_assoc, Nat.add_comm 1 j] at this
      · rwa [Nat.add_assoc, Nat.add_comm 1 k] at h2
      · simpa [skip, hb, Nat.add_assoc, Nat.add_comm 1 k] using h3
    · exact ⟨0, by simp, by simpa [h.1] using hb, by simpa [skip, hb] using h, by simp [hb]⟩

/-- The component at a cursor. -/
theorem Str.comp {g : Store} : ∀ {p : Nat} {s : List Nat}, Str g p s →
    (∀ j, j < (word s).length → g "pbyte" (p + j) ≠ 0 ∧ g "pbyte" (p + j) ≠ 47) ∧
    (g "pbyte" (p + (word s).length) = 0 ∨ g "pbyte" (p + (word s).length) = 47) ∧
    Str g (p + (word s).length) (afterWord s) ∧
    (∀ j (hj : j < (word s).length), g "pbyte" (p + j) = (word s)[j])
  | p, [], h => ⟨by simp [word], by left; simpa [Str, word] using h, by simpa [word, afterWord] using h,
      by simp [word]⟩
  | p, b :: t, h => by
    by_cases hb : b = 47
    · refine ⟨by simp [word, hb], by right; simpa [word, hb] using h.1, by simpa [word, afterWord, hb] using h,
        by simp [word, hb]⟩
    · obtain ⟨h1, h2, h3, h4⟩ := Str.comp h.2.2
      have hw : word (b :: t) = b :: word t := by simp [word, hb]
      have ha : afterWord (b :: t) = afterWord t := by simp [afterWord, hb]
      rw [hw, ha]
      simp only [List.length_cons]
      refine ⟨fun j hj => ?_, ?_, ?_, fun j hj => ?_⟩
      · cases j with
        | zero => simpa [h.1] using ⟨h.2.1, hb⟩
        | succ j => have := h1 j (by omega); rwa [Nat.add_assoc, Nat.add_comm 1 j] at this
      · rwa [Nat.add_assoc, Nat.add_comm 1] at h2
      · rwa [Nat.add_assoc, Nat.add_comm 1] at h3
      · cases j with
        | zero => simpa using h.1
        | succ j =>
          have := h4 j (by omega)
          rw [Nat.add_assoc, Nat.add_comm 1 j] at this
          simpa using this

theorem afterWord_head (s : List Nat) : afterWord s = [] ∨ ∃ t, afterWord s = 47 :: t := by
  induction s with
  | nil => exact .inl rfl
  | cons b t ih =>
    by_cases hb : b = 47
    · exact .inr ⟨t, by simp [afterWord, hb]⟩
    · simpa [afterWord, hb] using ih

/-- After a component: a slash exactly when the text goes on. -/
theorem Str.after_slash {g : Store} {q : Nat} (s : List Nat) (h : Str g q (afterWord s)) :
    g "pbyte" q = 47 ↔ afterWord s ≠ [] := by
  rcases afterWord_head s with e | ⟨t, e⟩
  · rw [e] at h ⊢; simp [Str] at h; simp [h]
  · rw [e] at h ⊢; simp [h.1]

/-- A buffer with a NUL in it holds a text: the bytes before its first
NUL. So "the path is a string" is "the buffer has a NUL", which is
what a copy that ends the buffer with one leaves. -/
theorem Str.of_nul (g : Store) : ∀ (n p : Nat), (∃ i, i < n ∧ g "pbyte" (p + i) = 0) →
    ∃ s : List Nat, Str g p s ∧ s.length < n
  | 0, _, ⟨_, hi, _⟩ => absurd hi (Nat.not_lt_zero _)
  | n + 1, p, ⟨i, hi, h0⟩ => by
    by_cases hp : g "pbyte" p = 0
    · exact ⟨[], hp, Nat.succ_pos _⟩
    · have hi0 : i ≠ 0 := fun e => hp (by simpa [e] using h0)
      obtain ⟨s, hs, hl⟩ := Str.of_nul g n (p + 1) ⟨i - 1, by omega, by
        have : p + 1 + (i - 1) = p + i := by omega
        rw [this]; exact h0⟩
      exact ⟨g "pbyte" p :: s, ⟨rfl, hp, hs⟩, by simp only [List.length_cons]; omega⟩

/-- The bytes of a name of `n` bytes at `a`. -/
def bytesAt (g : Store) (a : Nat) (n : Nat) : List Nat := (List.range n).map (fun i => g "pbyte" (a + i))

theorem Str.bytes {g : Store} {p : Nat} {s : List Nat} (h : Str g p s) :
    bytesAt g p (word s).length = word s := by
  apply List.ext_getElem
  · simp [bytesAt]
  · intro i h1 h2
    simp only [bytesAt, List.getElem_map, List.getElem_range]
    exact (Str.comp h).2.2.2 i h2

/-- The loop at the end of the path's text with no frame open. -/
theorem walkZ_end (par : Bool) (W : World) (root : Nat) (follow : Bool) (cur nl dir : Nat) :
    walkZ par W root follow cur [] [] nl dir =
      (if dir ≠ 0 ∧ W.isdir cur = false then .error .notdir else .ok cur, []) := by
  rw [walkZ.eq_def]; simp

/-- At the end of a link's text: the frame below. -/
theorem walkZ_pop (par : Bool) (W : World) (root : Nat) (follow : Bool) (cur nl dir : Nat) (r : List Nat)
    (stk : List (List Nat)) :
    walkZ par W root follow cur [] (r :: stk) nl dir = walkZ par W root follow cur r stk nl dir := by
  rw [walkZ.eq_def]; simp

/-! One component of the loop, by what it meets. `hq`: it is not the
path's last component on a walk to the parent, which is not stepped
(`walkZ_last`). -/

theorem walkZ_long (par : Bool) (W : World) (root : Nat) (follow : Bool) (cur nl dir : Nat) {s : List Nat}
    (stk : List (List Nat)) (hs : s ≠ []) (hl : NAME_MAX < (word s).length) :
    walkZ par W root follow cur s stk nl dir =
      (.error (if W.isdir cur = true then .toolong else .notdir), []) := by
  rw [walkZ.eq_def]; simp only [hs, ↓reduceDIte, hl, ↓reduceIte]

theorem walkZ_last (W : World) (root : Nat) (follow : Bool) (cur nl dir : Nat) {s : List Nat}
    (hs : s ≠ []) (hl : ¬ NAME_MAX < (word s).length) (hr : skip (afterWord s) = []) :
    walkZ true W root follow cur s [] nl dir =
      (if W.isdir cur = true then .ok cur else .error .notdir, s) := by
  rw [walkZ.eq_def]; simp only [hs, ↓reduceDIte, hl, ↓reduceIte, hr, and_self]

theorem walkZ_err (par : Bool) (W : World) (root : Nat) (follow : Bool) (cur nl dir : Nat) {s : List Nat}
    (stk : List (List Nat)) (hs : s ≠ []) (hl : ¬ NAME_MAX < (word s).length)
    (hq : ¬ (par = true ∧ stk = [] ∧ skip (afterWord s) = [])) {e : Err}
    (hst : stepL W root cur (word s) = .error e) :
    walkZ par W root follow cur s stk nl dir = (.error e, []) := by
  rw [walkZ.eq_def]; simp only [hs, ↓reduceDIte, hl, ↓reduceIte, hq, hst]

theorem walkZ_none (par : Bool) (W : World) (root : Nat) (follow : Bool) (cur nl dir : Nat) {s : List Nat}
    (stk : List (List Nat)) (hs : s ≠ []) (hl : ¬ NAME_MAX < (word s).length)
    (hq : ¬ (par = true ∧ stk = [] ∧ skip (afterWord s) = [])) {v : Nat}
    (hst : stepL W root cur (word s) = .ok v) (hk : W.link v = none) :
    walkZ par W root follow cur s stk nl dir =
      walkZ par W root follow v (skip (afterWord s)) stk nl (dirAfter s stk dir) := by
  rw [walkZ.eq_def]; simp only [hs, ↓reduceDIte, hl, ↓reduceIte, hq, hst, hk]

theorem walkZ_stay (par : Bool) (W : World) (root : Nat) (follow : Bool) (cur nl dir : Nat) {s : List Nat}
    (stk : List (List Nat)) (hs : s ≠ []) (hl : ¬ NAME_MAX < (word s).length)
    (hq : ¬ (par = true ∧ stk = [] ∧ skip (afterWord s) = [])) {v : Nat} {t : List Nat}
    (hst : stepL W root cur (word s) = .ok v) (hk : W.link v = some t) (hf : ¬ followsAt follow s stk) :
    walkZ par W root follow cur s stk nl dir =
      walkZ par W root follow v (skip (afterWord s)) stk nl (dirAfter s stk dir) := by
  rw [walkZ.eq_def]; simp only [hs, ↓reduceDIte, hl, ↓reduceIte, hq, hst, hk, hf]

theorem walkZ_loop (par : Bool) (W : World) (root : Nat) (follow : Bool) (cur nl dir : Nat) {s : List Nat}
    (stk : List (List Nat)) (hs : s ≠ []) (hl : ¬ NAME_MAX < (word s).length)
    (hq : ¬ (par = true ∧ stk = [] ∧ skip (afterWord s) = [])) {v : Nat} {t : List Nat}
    (hst : stepL W root cur (word s) = .ok v) (hk : W.link v = some t) (hf : followsAt follow s stk)
    (hn : SYMLINK_MAX ≤ nl) : walkZ par W root follow cur s stk nl dir = (.error .loop, []) := by
  rw [walkZ.eq_def]; simp only [hs, ↓reduceDIte, hl, ↓reduceIte, hq, hst, hk, hf, hn]

theorem walkZ_push (par : Bool) (W : World) (root : Nat) (follow : Bool) (cur nl dir : Nat) {s : List Nat}
    (stk : List (List Nat)) (hs : s ≠ []) (hl : ¬ NAME_MAX < (word s).length)
    (hq : ¬ (par = true ∧ stk = [] ∧ skip (afterWord s) = [])) {v : Nat} {t : List Nat}
    (hst : stepL W root cur (word s) = .ok v) (hk : W.link v = some t) (hf : followsAt follow s stk)
    (hn : ¬ SYMLINK_MAX ≤ nl) :
    walkZ par W root follow cur s stk nl dir =
      walkZ par W root follow (if t.head? = some 47 then root else cur) (skip t) (skip (afterWord s) :: stk)
        (nl + 1) (dirAfter s stk dir) := by
  rw [walkZ.eq_def]; simp only [hs, ↓reduceDIte, hl, ↓reduceIte, hq, hst, hk, hf, hn]

end Files.Walk
