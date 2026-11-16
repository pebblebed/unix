-- Copyright 2026 Pebblebed Management Company, LLC.
import files.mtabd_thm
import model.Frame

/-!
# files/mtabd_lin.lean

The walk's unlocked question answers for the table at one instant.

`mount_covering(w)` (files/mtab.c) reads each record's `covered` word
once, in the list's order, with no lock, while mounts and unmounts on
other CPUs go on. Of every run of files/mtabd.lean's program from a
state its invariant holds of:

* `mcov_step`: an instruction changes at most one record's `covered`
  word, and only from NULL or to NULL (`mount_add`'s last exchange,
  `mount_remove`'s first: nothing moves a mount from one vnode to
  another in one step).
* `scan_none`: if every record the scan read did not cover `w` when
  it was read, then at some instant between its first read and its
  last none of them covered `w`: the answer NULL is the table's at
  that instant. The argument: while some record covers `w` it is the
  only one (`Tab.uq`), and it stays the one until its word is
  cleared, which is an instant at which nothing covers `w`; so either
  such an instant came, or the record that covered `w` at the first
  read still does at the last and was never read, and is then none of
  the list's.
* `scan_some`: a record read covering `w` is the one record that
  covers `w` at that instant.

`mount_rooted_at(dir)` needs no such argument: it reads one word that
changes, the record's root, once (`dir`'s `mnt` is written by
nothing). These are about the words' history, not about
files/mtab.c's text: that its loads are those reads, in the list's
order, is files/mtab.lean's statement, read.
-/

set_option warningAsError true

namespace Files.Mtabd
open Model

variable {n : Nat}

/-- The instruction at `p` writes no word of `w`. -/
def keeps (w : String) (p : Nat) : Bool := ((prog[p]?).map (Instr.keepsW w)).getD true

set_option maxRecDepth 100000 in
/-- Two instructions write a `covered` word. -/
theorem mcov_tab : (List.range 239).all (fun p => p == 163 || p == 209 || keeps "mcov" p) = true := by
  unfold keeps; rw [prog_eq]; decide +kernel

theorem prog_length : prog.length = 239 := by rw [prog_eq]; rfl

set_option maxRecDepth 100000 in
/-- A step changes at most one record's `covered` word, and only from
NULL or to NULL. -/
theorem mcov_step {s : Sys n} (h : Inv s) (k : Fin n) (v : Nat) :
    ∃ m, (∀ m', m' ≠ m → (step prog s k v).g "mcov" m' = s.g "mcov" m') ∧
      ((step prog s k v).g "mcov" m = s.g "mcov" m ∨ s.g "mcov" m = 0 ∨ (step prog s k v).g "mcov" m = 0) := by
  by_cases hp : (s.cpu k).pc = 163
  · refine ⟨(s.cpu k).l "m", fun m' hm' => ?_, .inr (.inl ((h.cpu k).a5 hp).2)⟩
    step_simp hp prog_eq
    simp [Store.set_def, hm']
  by_cases hp2 : (s.cpu k).pc = 209
  · refine ⟨(s.cpu k).l "m", fun m' hm' => ?_, .inr (.inr ?_)⟩
    · step_simp hp2 prog_eq
      simp [Store.set_def, hm']
    · step_simp hp2 prog_eq
      simp [Store.set_def]
  · have hk : ∀ x, (step prog s k v).g "mcov" x = s.g "mcov" x := fun x => by
      refine step_keepsW (fun ins hins => ?_) x
      have hlt : (s.cpu k).pc < 239 := by
        refine Classical.byContradiction fun hge => ?_
        have : prog[(s.cpu k).pc]? = none := List.getElem?_eq_none (by rw [prog_length]; omega)
        rw [this] at hins; cases hins
      have ht := List.all_eq_true.1 mcov_tab (s.cpu k).pc (List.mem_range.2 hlt)
      simp only [Bool.or_eq_true, beq_iff_eq, hp, hp2, false_or] at ht
      simpa [keeps, hins] using ht
    exact ⟨0, fun m' _ => hk m', .inl (hk 0)⟩

/-- The `covered` words through time: at each instant at most one
record covers a vnode, and a step changes at most one record's word,
from NULL or to NULL. -/
structure Hist (G : Nat → Nat → Nat) : Prop where
  uq : ∀ t m1 m2, G t m1 = G t m2 → G t m1 ≠ 0 → m1 = m2
  one : ∀ t, ∃ m, (∀ m', m' ≠ m → G (t + 1) m' = G t m') ∧
    (G (t + 1) m = G t m ∨ G t m = 0 ∨ G (t + 1) m = 0)

variable {G : Nat → Nat → Nat}

/-- The record that covers `w` at `a` covers it `d` steps on, or at
an instant between nothing covers `w`. -/
theorem Hist.between (h : Hist G) {w : Nat} (hw : w ≠ 0) {c : Nat} : ∀ (d a : Nat), G a c = w →
    (∃ t, a ≤ t ∧ t ≤ a + d ∧ ∀ m, G t m ≠ w) ∨ G (a + d) c = w
  | 0, _, hc => .inr hc
  | d + 1, a, hc => by
    rcases h.between hw d a hc with ⟨t, h1, h2, h3⟩ | hc'
    · exact .inl ⟨t, h1, by omega, h3⟩
    · obtain ⟨m, hoth, hm⟩ := h.one (a + d)
      by_cases e : c = m
      · subst e
        rcases hm with e1 | e1 | e1
        · right; show G (a + d + 1) c = w; rw [e1]; exact hc'
        · exact absurd (e1.symm.trans hc') (Ne.symm hw)
        · left
          refine ⟨a + d + 1, by omega, by omega, fun m' hm' => ?_⟩
          by_cases e2 : m' = c
          · subst e2; rw [e1] at hm'; exact hw hm'.symm
          · rw [hoth m' e2] at hm'
            exact e2 (h.uq (a + d) m' c (by rw [hm', hc']) (by rw [hm']; exact hw))
      · right; show G (a + d + 1) c = w; rw [hoth c e]; exact hc'

/-- A scan that reads record `r i` at instant `τ i`, the instants in
order, and finds none of `r 0 .. r n` covering `w`: at some instant
between its first read and its last, none of them covers `w`. -/
theorem Hist.scan_none (h : Hist G) {w : Nat} (hw : w ≠ 0) (r τ : Nat → Nat) (n : Nat)
    (hmono : ∀ i, τ i ≤ τ (i + 1)) (hread : ∀ i, i ≤ n → G (τ i) (r i) ≠ w) :
    ∃ t, τ 0 ≤ t ∧ t ≤ τ n ∧ ∀ i, i ≤ n → G t (r i) ≠ w := by
  have mono0 : ∀ i, τ 0 ≤ τ i := fun i => by
    induction i with
    | zero => exact Nat.le_refl _
    | succ i ih => exact Nat.le_trans ih (hmono i)
  have key : ∀ i, i ≤ n →
      (∃ t, τ 0 ≤ t ∧ t ≤ τ i ∧ ∀ m, G t m ≠ w) ∨ (∃ c, G (τ i) c = w ∧ ∀ j, j ≤ i → r j ≠ c) := by
    intro i
    induction i with
    | zero =>
      intro _
      by_cases hc : ∃ c, G (τ 0) c = w
      · obtain ⟨c, hc⟩ := hc
        refine .inr ⟨c, hc, fun j hj e => ?_⟩
        have j0 : j = 0 := by omega
        subst j0
        exact hread 0 (by omega) (e ▸ hc)
      · exact .inl ⟨τ 0, Nat.le_refl _, Nat.le_refl _, fun m hm => hc ⟨m, hm⟩⟩
    | succ i ih =>
      intro hi
      rcases ih (by omega) with ⟨t, h1, h2, h3⟩ | ⟨c, hc, hne⟩
      · exact .inl ⟨t, h1, Nat.le_trans h2 (hmono i), h3⟩
      · have hd : τ i + (τ (i + 1) - τ i) = τ (i + 1) := by have := hmono i; omega
        rcases h.between hw (τ (i + 1) - τ i) (τ i) hc with ⟨t, h1, h2, h3⟩ | hc'
        · exact .inl ⟨t, Nat.le_trans (mono0 i) h1, by omega, h3⟩
        · rw [hd] at hc'
          refine .inr ⟨c, hc', fun j hj e => ?_⟩
          by_cases hj' : j ≤ i
          · exact hne j hj' e
          · have j1 : j = i + 1 := by omega
            subst j1
            exact hread (i + 1) hi (e ▸ hc')
  rcases key n (Nat.le_refl _) with ⟨t, h1, h2, h3⟩ | ⟨c, hc, hne⟩
  · exact ⟨t, h1, h2, fun i _ => h3 (r i)⟩
  · exact ⟨τ n, mono0 n, Nat.le_refl _, fun i hi e =>
      hne i hi (h.uq (τ n) (r i) c (by rw [e, hc]) (by rw [e]; exact hw))⟩

/-- A record read covering `w` is the one that covers `w` then. -/
theorem Hist.scan_some (h : Hist G) {w : Nat} (hw : w ≠ 0) {t m : Nat} (hm : G t m = w) (m' : Nat)
    (hm' : G t m' = w) : m' = m :=
  h.uq t m' m (by rw [hm', hm]) (by rw [hm']; exact hw)

/-- A run: the states an interleaving passes through, a step an
instant. -/
def IsRun (S : Nat → Sys n) : Prop := ∀ t, ∃ k v, S (t + 1) = step prog (S t) k v

theorem run_inv {S : Nat → Sys n} (hr : IsRun S) (h0 : Inv (S 0)) : ∀ t, Inv (S t)
  | 0 => h0
  | t + 1 => by
    obtain ⟨k, v, e⟩ := hr t
    rw [e]; exact Inv_step _ k v (run_inv hr h0 t)

/-- The `covered` words of a run of the program are such a history. -/
theorem run_hist {S : Nat → Sys n} (hr : IsRun S) (h0 : Inv (S 0)) :
    Hist (fun t m => (S t).g "mcov" m) where
  uq := fun t m1 m2 he hm => (run_inv hr h0 t).tab.uq m1 m2 he hm
  one := fun t => by
    obtain ⟨k, v, e⟩ := hr t
    simp only [e]
    exact mcov_step (run_inv hr h0 t) k v

/-- `mount_covering`'s NULL, of a run of the program: the records
`r 0 .. r n` each read at its instant not covering `w`, the instants
in order; at an instant between the first and the last none of them
covers `w`. -/
theorem covering_none {S : Nat → Sys n} (hr : IsRun S) (h0 : Inv (S 0)) {w : Nat} (hw : w ≠ 0)
    (r τ : Nat → Nat) (m : Nat) (hmono : ∀ i, τ i ≤ τ (i + 1))
    (hread : ∀ i, i ≤ m → (S (τ i)).g "mcov" (r i) ≠ w) :
    ∃ t, τ 0 ≤ t ∧ t ≤ τ m ∧ ∀ i, i ≤ m → (S t).g "mcov" (r i) ≠ w :=
  (run_hist hr h0).scan_none hw r τ m hmono hread

/-- info: 'Files.Mtabd.covering_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms covering_none

end Files.Mtabd
