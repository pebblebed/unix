-- Copyright 2026 Pebblebed Management Company, LLC.
import devices.tty.ldisc

/-!
# devices/tty/ldisc_ring.lean

A ring as the list it holds (devices/tty/ldisc.lean, `ringOf`): what
each thing the discipline does to a ring's words does to the list. A
store at the tail's next slot appends; a count one lower drops the
last; a head moved on by `k` with the count `k` lower drops the first
`k`; a store at the head replaces the first. The lemmas are over any
ring size; the discipline's are TTY_INPUT and TTY_LINES. No program is
mentioned here.
-/

set_option warningAsError true

namespace Devices.Tty
open Model

variable {f f' : Nat → Nat} {N h n k : Nat}

@[simp] theorem ringOf_zero : ringOf f N h 0 = [] := by simp [ringOf]

@[simp] theorem ringOf_length : (ringOf f N h n).length = n := by simp [ringOf]

theorem ringOf_succ : ringOf f N h (n + 1) = ringOf f N h n ++ [f ((h + n) % N)] := by
  simp [ringOf, List.range_succ]

theorem ringOf_congr (hf : ∀ i, i < n → f' ((h + i) % N) = f ((h + i) % N)) :
    ringOf f' N h n = ringOf f N h n := by
  unfold ringOf
  apply List.map_congr_left
  intro i hi
  exact hf i (List.mem_range.1 hi)

/-- Two slots of a ring less than its size apart are two slots. -/
theorem mod_shift_ne {i : Nat} (hi : i < n) (hn : n < N) : (h + i) % N ≠ (h + n) % N := by
  intro e
  have hN : 0 < N := by omega
  have e2 : (h + n) % N = ((h + i) % N + (n - i)) % N := by
    rw [Nat.mod_add_mod]; congr 1; omega
  have hr : (h + i) % N < N := Nat.mod_lt _ hN
  have key : ∀ r d, r < N → 0 < d → d < N → (r + d) % N ≠ r := by
    intro r d hr hd hdN e
    by_cases hlt : r + d < N
    · rw [Nat.mod_eq_of_lt hlt] at e; omega
    · have e3 : (r + d) % N = r + d - N := by
        rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)
      omega
  exact key _ (n - i) hr (by omega) (by omega) (by rw [← e2]; exact e.symm)

/-- A store at the slot after the tail appends. -/
theorem ringOf_push {v : Nat} (hn : n < N) (hv : f' ((h + n) % N) = v)
    (hf : ∀ i, i ≠ (h + n) % N → f' i = f i) :
    ringOf f' N h (n + 1) = ringOf f N h n ++ [v] := by
  rw [ringOf_succ, hv, ringOf_congr (f := f)]
  intro i hi
  exact hf _ (mod_shift_ne hi hn)

theorem ringOf_take (hk : k ≤ n) : (ringOf f N h n).take k = ringOf f N h k := by
  induction n with
  | zero =>
    have : k = 0 := by omega
    subst this; simp
  | succ n ih =>
    by_cases hkn : k ≤ n
    · rw [ringOf_succ, List.take_append_of_le_length (by simpa using hkn), ih hkn]
    · have : k = n + 1 := by omega
      subst this
      exact List.take_of_length_le (by simp)

theorem ringOf_dropLast : (ringOf f N h n).dropLast = ringOf f N h (n - 1) := by
  cases n with
  | zero => simp
  | succ n => rw [ringOf_succ]; simp

theorem ringOf_getLastD {d : Nat} (hn : 0 < n) :
    (ringOf f N h n).getLastD d = f ((h + n - 1) % N) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [ringOf_succ, List.getLastD_concat]
    congr 2

theorem ringOf_split (hk : k ≤ n) :
    ringOf f N h n = ringOf f N h k ++ ringOf f N ((h + k) % N) (n - k) := by
  induction n with
  | zero =>
    have : k = 0 := by omega
    subst this; simp
  | succ n ih =>
    by_cases hkn : k ≤ n
    · have e : n + 1 - k = (n - k) + 1 := by omega
      rw [ringOf_succ, ih hkn, e, ringOf_succ, List.append_assoc, Nat.mod_add_mod]
      have e2 : h + k + (n - k) = h + n := by omega
      rw [e2]
    · have : k = n + 1 := by omega
      subst this; simp

/-- The head moved on by `k`, the count `k` lower: the first `k`
dropped. -/
theorem ringOf_drop (hk : k ≤ n) :
    (ringOf f N h n).drop k = ringOf f N ((h + k) % N) (n - k) := by
  have e := ringOf_split (f := f) (N := N) (h := h) hk
  rw [e, List.drop_left' (by simp)]

theorem ringOf_cons (hn : 0 < n) (hh : h < N) :
    ringOf f N h n = f h :: ringOf f N ((h + 1) % N) (n - 1) := by
  have e := ringOf_split (f := f) (N := N) (h := h) (k := 1) hn
  rw [e]
  simp [ringOf_succ, Nat.mod_eq_of_lt hh]

/-- A store at the head replaces the first. -/
theorem ringOf_set_head {v : Nat} (hn : 0 < n) (hnN : n ≤ N) (hh : h < N) (hv : f' h = v)
    (hf : ∀ i, i ≠ h → f' i = f i) :
    ringOf f' N h n = v :: ringOf f N ((h + 1) % N) (n - 1) := by
  rw [ringOf_cons hn hh, hv, ringOf_congr (f := f)]
  intro i hi
  apply hf
  rw [Nat.mod_add_mod]
  have := mod_shift_ne (h := h) (N := N) (i := 0) (n := 1 + i) (by omega) (by omega)
  simp only [Nat.add_zero, Nat.mod_eq_of_lt hh] at this
  intro e
  exact this (by rw [← Nat.add_assoc]; exact e.symm)

/-! ## Memory after a store -/

/-- A store to another array, or to a scalar, leaves an array as it
was. -/
theorem set_other {g : Store} {name x : String} {idx v : Nat} (hne : x ≠ name) :
    (g.set name idx v) x = g x := by
  funext i; simp [Store.set_def, hne]

theorem set_same {g : Store} {name : String} {idx v : Nat} :
    (g.set name idx v) name = fun i => if i = idx then v else g name i := by
  funext i; simp [Store.set_def]

/-- The log with one more token. -/
theorem log_push {o o' : Nat → Nat} {m v : Nat} (hv : o' m = v) (ho : ∀ i, i ≠ m → o' i = o i) :
    (List.range (m + 1)).map o' = (List.range m).map o ++ [v] := by
  rw [List.range_succ, List.map_append]
  simp only [List.map_cons, List.map_nil, hv]
  congr 1
  apply List.map_congr_left
  intro i hi
  exact ho i (by have := List.mem_range.1 hi; omega)

end Devices.Tty
