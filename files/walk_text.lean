-- Copyright 2026 Pebblebed Management Company, LLC.
import files.naming
import files.path_run

/-!
# files/walk_text.lean

Between a path's bytes in memory and files/naming.lean's lists: what
files/path_run.lean's theorems ask of the bytes at a cursor (so many
that are no slash, then so many slashes) in terms of the list that
is there (`Str`), and the walk's function unfolded one component at a
time whatever its fuel (`loopA_step`).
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

theorem rest_lt (s : List Nat) (h : s ≠ []) : (skip (afterWord s)).length < s.length := by
  obtain ⟨b, t, rfl⟩ := List.exists_cons_of_ne_nil h
  by_cases hb : b = 47
  · have := skip_length t
    simp [afterWord, skip, hb]; omega
  · have := skip_length (afterWord (b :: t))
    have := afterWord_length b t hb
    simp only [List.length_cons]; omega

/-- The walk's loop does not depend on fuel it does not use. -/
theorem walkL_fuel (W : World) (root : Nat) :
    ∀ (n m cur : Nat) (s : List Nat), s.length ≤ n → s.length ≤ m →
      walkL W root (n + 1) cur s = walkL W root (m + 1) cur s := by
  intro n
  induction n with
  | zero =>
    intro m cur s hn _
    have : s = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hn)
    subst this; simp [walkL]
  | succ n ih =>
    intro m cur s hn hm
    by_cases hs : s = []
    · subst hs; simp [walkL]
    have hlt := rest_lt s hs
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [walkL, walkL]
    simp only [hs, ite_false]
    have := fun v => ih m' v (skip (afterWord s)) (by omega) (by omega)
    simp only [this]

/-- The loop from a cursor. -/
def loopA (W : World) (root cur : Nat) (s : List Nat) : Res := walkL W root (s.length + 1) cur s

theorem walkP_loopA (W : World) (root start : Nat) (s : List Nat) :
    walkP W root start s = loopA W root (if s.head? = some 47 then root else start) (skip s) :=
  walkL_fuel W root _ _ _ _ (skip_length s) (Nat.le_refl _)

theorem loopA_nil (W : World) (root cur : Nat) : loopA W root cur [] = .ok cur := by simp [loopA, walkL]

/-- One component of the loop. -/
theorem loopA_step (W : World) (root cur : Nat) (s : List Nat) (hs : s ≠ []) :
    loopA W root cur s =
      if NAME_MAX < (word s).length then .error (if W.isdir cur = true then .toolong else .notdir)
      else
        match stepL W root cur (word s) with
        | .error e => .error e
        | .ok v =>
          if skip (afterWord s) = [] then
            (if afterWord s ≠ [] ∧ W.isdir v = false then .error .notdir else .ok v)
          else loopA W root v (skip (afterWord s)) := by
  have hlt := rest_lt s hs
  obtain ⟨n, hn⟩ : ∃ n, s.length = n + 1 := ⟨s.length - 1, by omega⟩
  unfold loopA
  rw [hn, walkL]
  simp only [hs, ite_false]
  have := fun v => walkL_fuel W root n (skip (afterWord s)).length v (skip (afterWord s)) (by omega)
    (Nat.le_refl _)
  simp only [this]
  rfl

end Files.Walk
