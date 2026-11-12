-- Copyright 2026 Pebblebed Management Company, LLC.
import vm.tlb

/-!
# vm/space_prot.lean

The HAL's permission encoding of a user page and the model's `Perm`
(vm/tlb.lean). `space_word(f, prot)` (vm/space_prims.h) makes the
entry word of frame `f` for `prot`, one of `SPACE_PROT_R` (0),
`SPACE_PROT_W` (1), `SPACE_PROT_X` (2), `SPACE_PROT_NONE` (4, the
page kept with no access: P clear, the software bit KEPT set, the
frame still named; PLAN.md decision 14), `SPACE_PROT_COW` (8, a page
that is read-only to the walker and carries the software bit COW: its
frame may be shared with another space, and a write fault on it is
answered with a private copy, PLAN.md item 9) or the two of W and X,
which it refuses (W^X); this module is its meaning in the model's terms, so
the relation between the two no longer rests on the trusted
primitive's description alone.

The model's `Perm` of an entry is what the page walker allows: nothing
when P is clear, else reading, a write iff the RW bit is set, an
instruction fetch iff the NX bit is clear. `permOfWord` is that reading of a word; `permOfProt` is the
reading of a code. `permOfWord_wordOf` says the word `space_word` makes
for a code allows exactly the code's `Perm`; `protOfWord_wordOf` that
the decoder `space_prot` (vm/space.c's `space_query`, the same bits)
returns the code; `le_iff` and `takes_right_iff` that the test
`old != prot && old != NONE && (old != R || prot == NONE) && (old !=
COW || prot == NONE)` of the emitted `space_protect` is exactly "the change takes a right away" (`¬ Perm.le`), the condition
under which tlb.lean's `narrow` and its unmap protocol are needed;
`floor_le` that the narrowing's first store (NONE for NONE, else
read-only) is a narrowing; and `wx` that no code `space_word` accepts
is both writable and executable.

Assumed, as everywhere in the model: the encoding of the bits is
arch/x86_64/hal/mmu.h's (PTE_P bit 0, PTE_RW bit 1, PTE_US bit 2,
PTE_KEPT bit 9, PTE_COW bit 10, PTE_NX bit 63) and the walker's reading of them is the
architecture's; a frame's physical address has bits 0 to 11 and bit
63 clear.
-/

set_option warningAsError true
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace VM.Prot

/-- The codes of space.h. `PROT_NONE` is the page kept with no access:
the word has P clear and the software bit `KEPT` (bit 9, ignored by
the walker) set, so the frame stays named and the entry is still a
mapping to unmap and destroy. -/
def PROT_R : Nat := 0
def PROT_W : Nat := 1
def PROT_X : Nat := 2
def PROT_NONE : Nat := 4
/-- Copy-on-write: read-only to the walker, the software bit `COW`
(bit 10, ignored by the walker) set. -/
def PROT_COW : Nat := 8
/-- The accepted codes: below five and not three (W and X), or
copy-on-write. -/
def Code (c : Nat) : Prop := (c < 5 ∧ c ≠ 3) ∨ c = 8

theorem Code.cases {c : Nat} (h : Code c) : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 4 ∨ c = 8 := by
  unfold Code at h; omega

/-- The model's permission of a code: writable iff the W bit,
executable iff the X bit, readable unless the NONE bit; the COW bit
is the walker's read-only. -/
def permOfProt (c : Nat) : Perm := ⟨c % 2 == 1, c / 2 % 2 == 1, c / 4 % 2 == 0⟩

/-- The user entry word as `space_word` makes it: for NONE the frame's
address with KEPT; for COW the read-only word with COW; otherwise the
address, P, US, RW for W, NX unless X. -/
def wordOf (a prot : Nat) : Nat :=
  if prot = PROT_NONE then a ||| 2 ^ 9
  else if prot = PROT_COW then a ||| 1 ||| 4 ||| 2 ^ 10 ||| 2 ^ 63
  else a ||| 1 ||| 4 ||| (if prot % 2 = 1 then 2 else 0) ||| (if prot / 2 % 2 = 1 then 0 else 2 ^ 63)

/-- What the page walker allows of a user word: nothing when P is
clear; otherwise reading, a write iff RW, a fetch iff not NX. -/
def permOfWord (w : Nat) : Perm :=
  ⟨w.testBit 0 && w.testBit 1, w.testBit 0 && !w.testBit 63, w.testBit 0⟩

/-- The code of a mapped word, as `space_prot` decodes it: NONE when P
is clear, COW when the COW bit is set, else `(RW ? W : 0) | (NX ? 0 :
X)`. -/
def protOfWord (w : Nat) : Nat :=
  if w.testBit 0 then
    (if w.testBit 10 then PROT_COW
     else (if w.testBit 1 then 1 else 0) + (if w.testBit 63 then 0 else 2))
  else PROT_NONE

/-- The frame address: no flag bit set. -/
structure Addr (a : Nat) : Prop where
  p : a.testBit 0 = false
  rw : a.testBit 1 = false
  kept : a.testBit 9 = false
  cow : a.testBit 10 = false
  nx : a.testBit 63 = false

theorem permOfProt_zero : permOfProt PROT_R = Perm.ro := rfl
theorem permOfProt_w : permOfProt PROT_W = Perm.rw := rfl
theorem permOfProt_x : permOfProt PROT_X = Perm.rx := rfl
theorem permOfProt_none : permOfProt PROT_NONE = Perm.none := rfl
theorem permOfProt_cow : permOfProt PROT_COW = Perm.ro := rfl

/-- Read-only allows nothing a readable permission does not. -/
theorem ro_le (p : Perm) (hr : p.r = true) : Perm.le Perm.ro p :=
  ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => hr⟩

theorem ro_le_prot (c : Nat) (hc : Code c) (hne : c ≠ PROT_NONE) : Perm.le Perm.ro (permOfProt c) := by
  apply ro_le
  have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 8 := by unfold Code PROT_NONE at *; omega
  rcases this with rfl | rfl | rfl | rfl <;> rfl

/-! The bits of the flag constants: 1 (P), 4 (US), 2 (RW), 2^9 (KEPT),
2^63 (NX) and 0 at bits 0, 1, 9 and 63. -/
theorem tb1_0 : Nat.testBit 1 0 = true := by decide
theorem tb1_1 : Nat.testBit 1 1 = false := by decide
theorem tb1_9 : Nat.testBit 1 9 = false := by decide
theorem tb1_63 : Nat.testBit 1 63 = false := by decide
theorem tb4_0 : Nat.testBit 4 0 = false := by decide
theorem tb4_1 : Nat.testBit 4 1 = false := by decide
theorem tb4_9 : Nat.testBit 4 9 = false := by decide
theorem tb4_63 : Nat.testBit 4 63 = false := by decide
theorem tb2_0 : Nat.testBit 2 0 = false := by decide
theorem tb2_1 : Nat.testBit 2 1 = true := by decide
theorem tb2_9 : Nat.testBit 2 9 = false := by decide
theorem tb2_63 : Nat.testBit 2 63 = false := by decide
theorem tbK_0 : Nat.testBit 512 0 = false := by decide
theorem tbK_1 : Nat.testBit 512 1 = false := by decide
theorem tbK_9 : Nat.testBit 512 9 = true := by decide
theorem tbK_63 : Nat.testBit 512 63 = false := by decide
theorem tbN_0 : Nat.testBit 9223372036854775808 0 = false := by decide
theorem tbN_1 : Nat.testBit 9223372036854775808 1 = false := by decide
theorem tbN_9 : Nat.testBit 9223372036854775808 9 = false := by decide
theorem tbN_63 : Nat.testBit 9223372036854775808 63 = true := by decide
theorem tb1_10 : Nat.testBit 1 10 = false := by decide
theorem tb4_10 : Nat.testBit 4 10 = false := by decide
theorem tb2_10 : Nat.testBit 2 10 = false := by decide
theorem tbK_10 : Nat.testBit 512 10 = false := by decide
theorem tbN_10 : Nat.testBit 9223372036854775808 10 = false := by decide
theorem tb0_10 : Nat.testBit 0 10 = false := by decide
theorem tbC_0 : Nat.testBit 1024 0 = false := by decide
theorem tbC_1 : Nat.testBit 1024 1 = false := by decide
theorem tbC_9 : Nat.testBit 1024 9 = false := by decide
theorem tbC_10 : Nat.testBit 1024 10 = true := by decide
theorem tbC_63 : Nat.testBit 1024 63 = false := by decide
theorem tb0_0 : Nat.testBit 0 0 = false := by decide
theorem tb0_1 : Nat.testBit 0 1 = false := by decide
theorem tb0_9 : Nat.testBit 0 9 = false := by decide
theorem tb0_63 : Nat.testBit 0 63 = false := by decide

/-- The frame address's bits as `simp` wants them. -/
theorem addr_bits (a : Nat) (ha : Addr a) : a % 2 = 0 := by
  have h := ha.p; simp [Nat.testBit_zero] at h; omega

/-- W^X: no accepted code allows both. -/
theorem wx (c : Nat) (h : Code c) : ¬ ((permOfProt c).w = true ∧ (permOfProt c).x = true) := by
  rcases h.cases with rfl | rfl | rfl | rfl | rfl <;> simp [permOfProt]

/-- A code's permission is readable iff the code is not NONE. -/
theorem r_iff (c : Nat) (h : Code c) : (permOfProt c).r = true ↔ c ≠ PROT_NONE := by
  rcases h.cases with rfl | rfl | rfl | rfl | rfl <;> simp [permOfProt, PROT_NONE]

/-- The word `space_word` makes allows exactly the code's permission. -/
theorem permOfWord_wordOf (a prot : Nat) (ha : Addr a) (hp : Code prot) :
    permOfWord (wordOf a prot) = permOfProt prot := by
  have hp0 := addr_bits a ha
  rcases hp.cases with rfl | rfl | rfl | rfl | rfl <;>
    simp [permOfWord, wordOf, permOfProt, PROT_NONE, PROT_COW, Nat.testBit_or, tb1_10, tb4_10, tb2_10, tbK_10, tbN_10, tb0_10, tbC_0, tbC_1, tbC_9, tbC_10, tbC_63, ha.cow, tb1_0, tb1_1, tb1_9, tb1_63, tb4_0, tb4_1, tb4_9, tb4_63, tb2_0, tb2_1, tb2_9, tb2_63, tbK_0, tbK_1, tbK_9, tbK_63, tbN_0, tbN_1, tbN_9, tbN_63, tb0_0, tb0_1, tb0_9, tb0_63, ha.p, ha.rw, ha.kept, ha.nx, hp0]

/-- The decoder inverts the encoder on the accepted codes. -/
theorem protOfWord_wordOf (a prot : Nat) (ha : Addr a) (hp : Code prot) :
    protOfWord (wordOf a prot) = prot := by
  have hp0 := addr_bits a ha
  rcases hp.cases with rfl | rfl | rfl | rfl | rfl <;>
    simp [protOfWord, wordOf, PROT_NONE, PROT_COW, Nat.testBit_or, tb1_10, tb4_10, tb2_10, tbK_10, tbN_10, tb0_10, tbC_0, tbC_1, tbC_9, tbC_10, tbC_63, ha.cow, tb1_0, tb1_1, tb1_9, tb1_63, tb4_0, tb4_1, tb4_9, tb4_63, tb2_0, tb2_1, tb2_9, tb2_63, tbK_0, tbK_1, tbK_9, tbK_63, tbN_0, tbN_1, tbN_9, tbN_63, tb0_0, tb0_1, tb0_9, tb0_63, ha.p, ha.rw, ha.kept, ha.nx, hp0]

/-- Between accepted codes, `c` allows nothing `d` does not iff it is
`d`, or NONE, or read-only (R or COW) with `d` not NONE. -/
theorem le_iff (c d : Nat) (hc : Code c) (hd : Code d) :
    Perm.le (permOfProt c) (permOfProt d) ↔
      (c = d ∨ c = PROT_NONE ∨ ((c = PROT_R ∨ c = PROT_COW) ∧ d ≠ PROT_NONE)) := by
  have h1 := hc.cases
  have h2 := hd.cases
  rcases h1 with rfl | rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl | rfl <;>
    simp [Perm.le, permOfProt, PROT_R, PROT_NONE, PROT_COW]

/-- The test of `space_protect`: the change from `old` to `prot` takes a
right away exactly when `old != prot && old != NONE && ((old != R &&
old != COW) || prot == NONE)`, which the emitted test writes as `old
!= prot && old != NONE && (old != R || prot == NONE) && (old != COW ||
prot == NONE)` (`takes_right_iff'`). -/
theorem takes_right_iff (c d : Nat) (hc : Code c) (hd : Code d) :
    ¬ Perm.le (permOfProt c) (permOfProt d) ↔
      (c ≠ d ∧ c ≠ PROT_NONE ∧ ((c ≠ PROT_R ∧ c ≠ PROT_COW) ∨ d = PROT_NONE)) := by
  rw [le_iff c d hc hd]; unfold PROT_R PROT_NONE PROT_COW; omega

/-- The same test as the emitted C writes it, a conjunction. -/
theorem takes_right_iff' (c d : Nat) (hc : Code c) (hd : Code d) :
    ¬ Perm.le (permOfProt c) (permOfProt d) ↔
      ((c ≠ d ∧ c ≠ PROT_NONE) ∧ ((c ≠ PROT_R ∨ d = PROT_NONE) ∧ (c ≠ PROT_COW ∨ d = PROT_NONE))) := by
  rw [takes_right_iff c d hc hd]; unfold PROT_R PROT_NONE PROT_COW; omega

/-- The narrowing's first store, `prot - prot % 4`: NONE for NONE,
COW for COW, read-only otherwise; it allows nothing `old` does when `old` takes a
right away from `prot`. -/
theorem floor_le (c d : Nat) (hc : Code c) (hd : Code d) (h : ¬ Perm.le (permOfProt c) (permOfProt d)) :
    Perm.le (permOfProt (d - d % 4)) (permOfProt c) := by
  rw [takes_right_iff c d hc hd] at h
  have h1 := hc.cases
  have h2 := hd.cases
  unfold PROT_R PROT_NONE PROT_COW at h
  rcases h1 with rfl | rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl | rfl <;>
    simp_all [Perm.le, permOfProt]

/-- The same from the branch's weaker fact, that `old` is not NONE. -/
theorem floor_le' (c d : Nat) (hc : Code c) (hd : Code d) (h4 : c ≠ PROT_NONE) :
    Perm.le (permOfProt (d - d % 4)) (permOfProt c) := by
  have h1 := hc.cases
  have h2 := hd.cases
  unfold PROT_NONE at h4
  rcases h1 with rfl | rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl | rfl <;>
    simp_all [Perm.le, permOfProt]

/-- The floor of an accepted code is one: R, NONE or COW. -/
theorem floor_code (d : Nat) (hd : Code d) : d - d % 4 = 0 ∨ d - d % 4 = 4 ∨ d - d % 4 = 8 := by
  rcases hd.cases with rfl | rfl | rfl | rfl | rfl <;> simp

/-- Copy-on-write and read-only are the same permission: a change
between them, either way, takes no right and gives none. -/
theorem cow_ro : permOfProt PROT_COW = permOfProt PROT_R := rfl

/-- info: 'VM.Prot.permOfWord_wordOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms permOfWord_wordOf

end VM.Prot
