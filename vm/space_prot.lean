-- Copyright 2026 Pebblebed Management Company, LLC.
import vm.tlb

/-!
# vm/space_prot.lean

The HAL's permission encoding of a user page and the model's `Perm`
(vm/tlb.lean). `space_word(f, prot)` (vm/space_prims.h) makes the
entry word of frame `f` for `prot`, one of `SPACE_PROT_R` (0),
`SPACE_PROT_W` (1), `SPACE_PROT_X` (2) or the two of W and X, which it
refuses (W^X); this module is its meaning in the model's terms, so the
relation between the two no longer rests on the trusted primitive's
description alone.

The model's `Perm` of a present entry is what the page walker allows
beyond reading: a write iff the RW bit is set, an instruction fetch iff
the NX bit is clear (a present user entry, P and US set, is always
readable). `permOfWord` is that reading of a word; `permOfProt` is the
reading of a code. `permOfWord_wordOf` says the word `space_word` makes
for a code allows exactly the code's `Perm`; `protOfWord_wordOf` that
the decoder `space_prot` (vm/space.c's `space_query`, the same bits)
returns the code; `le_iff` and `takes_right_iff` that the test
`old != SPACE_PROT_R && old != prot` of the emitted `space_protect` is
exactly "the change takes a right away" (`¬ Perm.le`), the condition
under which tlb.lean's `narrow` and its unmap protocol are needed; and
`wx` that no code `space_word` accepts is both writable and executable.

Assumed, as everywhere in the model: the encoding of the bits is
arch/x86_64/hal/mmu.h's (PTE_P bit 0, PTE_RW bit 1, PTE_US bit 2,
PTE_NX bit 63) and the walker's reading of them is the architecture's;
a frame's physical address has bits 0 to 11 and bit 63 clear.
-/

set_option warningAsError true
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace VM.Prot

/-- The codes of space.h. -/
def PROT_R : Nat := 0
def PROT_W : Nat := 1
def PROT_X : Nat := 2

/-- The model's permission of a code: writable iff the W bit, executable
iff the X bit. -/
def permOfProt (c : Nat) : Perm := ⟨c % 2 == 1, c / 2 % 2 == 1⟩

/-- A present user entry word as `space_word` makes it: the frame's
address, P, US, RW for W, NX unless X. -/
def wordOf (a prot : Nat) : Nat :=
  a ||| 1 ||| 4 ||| (if prot % 2 = 1 then 2 else 0) ||| (if prot / 2 % 2 = 1 then 0 else 2 ^ 63)

/-- What the page walker allows of a present user word beyond reading:
a write iff RW, a fetch iff not NX. -/
def permOfWord (w : Nat) : Perm := ⟨w.testBit 1, !w.testBit 63⟩

/-- The code of a present word, as `space_query` decodes it:
`(RW ? W : 0) | (NX ? 0 : X)`. -/
def protOfWord (w : Nat) : Nat := (if w.testBit 1 then 1 else 0) + (if w.testBit 63 then 0 else 2)

/-- The frame address: no flag bit set. -/
structure Addr (a : Nat) : Prop where
  rw : a.testBit 1 = false
  nx : a.testBit 63 = false

theorem permOfProt_zero : permOfProt PROT_R = Perm.ro := rfl
theorem permOfProt_w : permOfProt PROT_W = Perm.rw := rfl
theorem permOfProt_x : permOfProt PROT_X = Perm.rx := rfl

theorem ro_le (p : Perm) : Perm.le Perm.ro p :=
  ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩

/-! The bits of the flag constants. -/
theorem tb1_1 : Nat.testBit 1 1 = false := by decide
theorem tb4_1 : Nat.testBit 4 1 = false := by decide
theorem tb2_1 : Nat.testBit 2 1 = true := by decide
theorem tbN_1 : Nat.testBit 9223372036854775808 1 = false := by decide
theorem tb1_63 : Nat.testBit 1 63 = false := by decide
theorem tb4_63 : Nat.testBit 4 63 = false := by decide
theorem tb2_63 : Nat.testBit 2 63 = false := by decide
theorem tbN_63 : Nat.testBit 9223372036854775808 63 = true := by decide
theorem tb0_1 : Nat.testBit 0 1 = false := by decide
theorem tb0_63 : Nat.testBit 0 63 = false := by decide

/-- W^X: no accepted code allows both. -/
theorem wx (c : Nat) (h : c < 3) : ¬ ((permOfProt c).w = true ∧ (permOfProt c).x = true) := by
  have : c = 0 ∨ c = 1 ∨ c = 2 := by omega
  rcases this with rfl | rfl | rfl <;> simp [permOfProt]

/-- The word `space_word` makes allows exactly the code's permission. -/
theorem permOfWord_wordOf (a prot : Nat) (ha : Addr a) (hp : prot < 3) :
    permOfWord (wordOf a prot) = permOfProt prot := by
  have : prot = 0 ∨ prot = 1 ∨ prot = 2 := by omega
  rcases this with rfl | rfl | rfl <;>
    simp [permOfWord, wordOf, permOfProt, Nat.testBit_or, tb1_1, tb4_1, tb2_1, tbN_1, tb1_63, tb4_63, tb2_63, tbN_63, tb0_1, tb0_63, ha.rw, ha.nx]

/-- The decoder inverts the encoder on the accepted codes. -/
theorem protOfWord_wordOf (a prot : Nat) (ha : Addr a) (hp : prot < 3) :
    protOfWord (wordOf a prot) = prot := by
  have : prot = 0 ∨ prot = 1 ∨ prot = 2 := by omega
  rcases this with rfl | rfl | rfl <;>
    simp [protOfWord, wordOf, Nat.testBit_or, tb1_1, tb4_1, tb2_1, tbN_1, tb1_63, tb4_63, tb2_63, tbN_63, tb0_1, tb0_63, ha.rw, ha.nx]

/-- Between accepted codes, `old` allows nothing `new` does not iff it
is read-only or is `new`. -/
theorem le_iff (c d : Nat) (hc : c < 3) (hd : d < 3) :
    Perm.le (permOfProt c) (permOfProt d) ↔ (c = PROT_R ∨ c = d) := by
  have h1 : c = 0 ∨ c = 1 ∨ c = 2 := by omega
  have h2 : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;>
    simp [Perm.le, permOfProt, PROT_R]

/-- The test of `space_protect`: the change from `old` to `prot` takes a
right away exactly when `old != SPACE_PROT_R && old != prot`. -/
theorem takes_right_iff (c d : Nat) (hc : c < 3) (hd : d < 3) :
    ¬ Perm.le (permOfProt c) (permOfProt d) ↔ (c ≠ PROT_R ∧ c ≠ d) := by
  rw [le_iff c d hc hd]; omega

/-- info: 'VM.Prot.permOfWord_wordOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms permOfWord_wordOf

end VM.Prot
