-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Tactics
import model.Clause
import memory_management.boot_alloc

/-!
# memory_management/boot_alloc_inv.lean

The boot allocator's invariant, its step theorem and the theorems
(the program and what it assumes: boot_alloc.lean). One CPU, so the
invariant is an assertion at each pc: `I pc l g`, one clause per
fact, each guarded by the pcs it holds at. The clauses are also
data (model/Clause.lean; the section and the windows are written by
memory_management/boot_alloc_regen.py from this file's text): at
each pc the kernel checks which clauses the step cannot change and
`I.carry` carries them, so a pc names only the clauses in force
there, runs the instruction (`bexec`) and proves the clauses the
check excepts: unchanged, or arithmetic (`bclose`), or by hand where
it is a new fact about the regions, the bump or the freed pages.

The numbers are the model's: FRAME_SIZE 4096, BOOT_LOW_MEMORY and
KERNEL_LMA 1048576, BOOT_MAP_LIMIT 549755813888, BOOT_MAX_REGIONS 32.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false

namespace MemoryManagement.Boot
open Model

/-! ## Memory, by word -/

theorem set_name_ne (g : Store) (w w' : String) (i x : Nat) (h : w' ≠ w) :
    Store.set g w i x w' = g w' := by
  funext j; simp [Store.set, h]

theorem set_name_eq (g : Store) (w : String) (i x : Nat) :
    Store.set g w i x w = fun j => if j = i then x else g w j := by
  funext j; simp [Store.set]

/-! ## The regions -/

/-- The first `N` regions: each non-empty, page-aligned, inside
[BOOT_LOW_MEMORY, BOOT_MAP_LIMIT) and below `mx`; no two overlapping;
none meeting the module `[ms, me)`; at most BOOT_MAX_REGIONS. -/
structure Regs (rs re : Nat → Nat) (mx ms me N : Nat) : Prop where
  ok : ∀ j, j < N → rs j < re j ∧ rs j % 4096 = 0 ∧ re j % 4096 = 0 ∧ 1048576 ≤ rs j ∧
    re j ≤ 549755813888 ∧ re j ≤ mx
  apart : ∀ i j, i < N → j < N → i ≠ j → re i ≤ rs j ∨ re j ≤ rs i
  mod : ms < me → ∀ j, j < N → re j ≤ ms ∨ me ≤ rs j
  cap : N ≤ 32

theorem Regs.zero {rs re : Nat → Nat} {mx ms me : Nat} : Regs rs re mx ms me 0 :=
  ⟨fun j hj => absurd hj (Nat.not_lt_zero j), fun i j hi => absurd hi (Nat.not_lt_zero i),
   fun _ j hj => absurd hj (Nat.not_lt_zero j), Nat.zero_le _⟩

/-- Stores above the count, and a larger `mx`, leave the regions. -/
theorem Regs.frame {rs re rs' re' : Nat → Nat} {mx mx' ms me N : Nat} (h : Regs rs re mx ms me N)
    (h1 : ∀ j, j < N → rs' j = rs j) (h2 : ∀ j, j < N → re' j = re j) (h3 : mx ≤ mx') :
    Regs rs' re' mx' ms me N where
  ok j hj := by have := h.ok j hj; rw [h1 j hj, h2 j hj]; omega
  apart i j hi hj hij := by have := h.apart i j hi hj hij; rw [h1 i hi, h2 i hi, h1 j hj, h2 j hj]; exact this
  mod hm j hj := by have := h.mod hm j hj; rw [h1 j hj, h2 j hj]; exact this
  cap := h.cap

/-- One more region. -/
theorem Regs.push {rs re : Nat → Nat} {mx ms me n : Nat} (h : Regs rs re mx ms me n) (hn : n < 32)
    (hok : rs n < re n ∧ rs n % 4096 = 0 ∧ re n % 4096 = 0 ∧ 1048576 ≤ rs n ∧
      re n ≤ 549755813888 ∧ re n ≤ mx)
    (hap : ∀ j, j < n → re j ≤ rs n ∨ re n ≤ rs j) (hmod : ms < me → re n ≤ ms ∨ me ≤ rs n) :
    Regs rs re mx ms me (n + 1) where
  ok j hj := by
    by_cases e : j = n
    · subst e; exact hok
    · exact h.ok j (by omega)
  apart i j hi hj hij := by
    by_cases ei : i = n
    · subst ei; have := hap j (by omega); omega
    · by_cases ej : j = n
      · subst ej; have := hap i (by omega); omega
      · exact h.apart i j (by omega) (by omega) hij
  mod hm j hj := by
    by_cases e : j = n
    · subst e; exact hmod hm
    · exact h.mod hm j (by omega)
  cap := by omega

/-! ## The bump -/

/-- Once it has a limit the bump is at or above KERNEL_LMA,
page-aligned, and inside one region up to that region's end. -/
def BumpOK (rs re : Nat → Nat) (N bn bl : Nat) : Prop :=
  bl ≠ 0 → 1048576 ≤ bn ∧ bn % 4096 = 0 ∧ ∃ j, j < N ∧ rs j ≤ bn ∧ bn ≤ re j ∧ re j = bl

/-! ## The freed pages -/

/-- In one of the first `i` regions. -/
def Rj (rs re : Nat → Nat) (i q : Nat) : Prop := ∃ j, j < i ∧ rs j ≤ q ∧ q < re j

/-- The pages freed are exactly the page-aligned addresses of `R`
outside [KERNEL_LMA, bn), each once. -/
def Fr (fd : Nat → Nat) (bn : Nat) (R : Nat → Prop) : Prop :=
  ∀ q, ((q % 4096 = 0 ∧ ¬(1048576 ≤ q ∧ q < bn) ∧ R q) → fd q = 1) ∧
    (¬(q % 4096 = 0 ∧ ¬(1048576 ≤ q ∧ q < bn) ∧ R q) → fd q = 0)

theorem Fr.congr {fd : Nat → Nat} {bn : Nat} {R R' : Nat → Prop} (h : Fr fd bn R)
    (hR : ∀ q, q % 4096 = 0 → (R' q ↔ R q)) : Fr fd bn R' := by
  intro q
  by_cases ha : q % 4096 = 0
  · have := h q; rw [hR q ha]; exact this
  · exact ⟨fun hh => absurd hh.1 ha, fun _ => (h q).2 (fun hh => ha hh.1)⟩

theorem Fr.zero {fd : Nat → Nat} {bn : Nat} {R : Nat → Prop} (h : ∀ q, fd q = 0)
    (hR : ∀ q, ¬ R q) : Fr fd bn R :=
  fun q => ⟨fun hh => absurd hh.2.2 (hR q), fun _ => h q⟩

/-- One more page freed: `p`, which was not. -/
theorem Fr.free {fd : Nat → Nat} {bn p : Nat} {R R' : Nat → Prop} (h : Fr fd bn R)
    (hp : p % 4096 = 0) (hc : p < 1048576 ∨ bn ≤ p) (hnp : ¬ R p)
    (hR : ∀ q, q % 4096 = 0 → (R' q ↔ R q ∨ q = p)) :
    Fr (fun q => if q = p then fd p + 1 else fd q) bn R' := by
  intro q
  by_cases e : q = p
  · subst e
    simp only [↓reduceIte]
    have h0 := (h q).2 (fun hh => hnp hh.2.2)
    exact ⟨fun _ => by omega, fun hh => absurd ⟨hp, by omega, (hR q hp).2 (Or.inr rfl)⟩ hh⟩
  · simp only [e, ↓reduceIte]
    by_cases ha : q % 4096 = 0
    · have := h q
      rw [hR q ha]
      simp only [e, or_false]
      exact this
    · exact ⟨fun hh => absurd hh.1 ha, fun _ => (h q).2 (fun hh => ha hh.1)⟩

/-- A page already counted or kept: the range grows by a page that
is not to be freed. -/
theorem Fr.skip {fd : Nat → Nat} {bn p : Nat} {R R' : Nat → Prop} (h : Fr fd bn R)
    (hc : 1048576 ≤ p ∧ p < bn) (hR : ∀ q, q % 4096 = 0 → (R' q ↔ R q ∨ q = p)) : Fr fd bn R' := by
  intro q
  by_cases ha : q % 4096 = 0
  · have := h q
    rw [hR q ha]
    by_cases e : q = p
    · subst e
      exact ⟨fun hh => absurd hc hh.2.1, fun _ => this.2 (fun hh => hh.2.1 hc)⟩
    · simp only [e, or_false]; exact this
  · exact ⟨fun hh => absurd hh.1 ha, fun _ => (h q).2 (fun hh => ha hh.1)⟩

theorem Rj_succ {rs re : Nat → Nat} {i q : Nat} :
    Rj rs re (i + 1) q ↔ Rj rs re i q ∨ (rs i ≤ q ∧ q < re i) := by
  constructor
  · rintro ⟨j, hj, h1, h2⟩
    by_cases e : j = i
    · subst e; exact Or.inr ⟨h1, h2⟩
    · exact Or.inl ⟨j, by omega, h1, h2⟩
  · rintro (⟨j, hj, h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨j, by omega, h1, h2⟩
    · exact ⟨i, by omega, h1, h2⟩

/-- A range of page-aligned addresses grows by one page. -/
theorem grow {A : Prop} {q p r : Nat} (hq : q % 4096 = 0) (hp : p % 4096 = 0) (hr : r ≤ p) :
    (A ∨ (r ≤ q ∧ q < p + 4096)) ↔ ((A ∨ (r ≤ q ∧ q < p)) ∨ q = p) := by
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl (Or.inl h)
    · by_cases e : q = p
      · exact Or.inr e
      · exact Or.inl (Or.inr ⟨h1, by omega⟩)
  · rintro ((h | ⟨h1, h2⟩) | e)
    · exact Or.inl h
    · exact Or.inr ⟨h1, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩

/-! ## The program by pc

One lemma per instruction (generated from `prog_eq`). -/

set_option maxRecDepth 8000

theorem at_0 : prog[0]? = some (.choose "s" (.lit 18446744073709547520)) := by rw [prog_eq]; rfl
theorem at_1 : prog[1]? = some (.choose "e" (.lit 18446744073709547520)) := by rw [prog_eq]; rfl
theorem at_2 : prog[2]? = some (.assign "r" (.mod (.var "s") (.sym "FRAME_SIZE" 4096))) := by rw [prog_eq]; rfl
theorem at_3 : prog[3]? = some (.store (Ref.scalar "ms") (.sub (.var "s") (.var "r"))) := by rw [prog_eq]; rfl
theorem at_4 : prog[4]? = some (.assign "e" (.add (.var "e") (.sym "BOOT_FRAME_MASK" 4095))) := by rw [prog_eq]; rfl
theorem at_5 : prog[5]? = some (.assign "r" (.mod (.var "e") (.sym "FRAME_SIZE" 4096))) := by rw [prog_eq]; rfl
theorem at_6 : prog[6]? = some (.store (Ref.scalar "me") (.sub (.var "e") (.var "r"))) := by rw [prog_eq]; rfl
theorem at_7 : prog[7]? = some (.choose "go" (.lit 2)) := by rw [prog_eq]; rfl
theorem at_8 : prog[8]? = some (.br (.ne (.var "go") (.lit 0)) 121) := by rw [prog_eq]; rfl
theorem at_9 : prog[9]? = some (.choose "st" (.lit 18446744073709547520)) := by rw [prog_eq]; rfl
theorem at_10 : prog[10]? = some (.choose "en" (.lit 18446744073709547520)) := by rw [prog_eq]; rfl
theorem at_11 : prog[11]? = some (.assign "st" (.add (.var "st") (.sym "BOOT_FRAME_MASK" 4095))) := by rw [prog_eq]; rfl
theorem at_12 : prog[12]? = some (.assign "r" (.mod (.var "st") (.sym "FRAME_SIZE" 4096))) := by rw [prog_eq]; rfl
theorem at_13 : prog[13]? = some (.assign "st" (.sub (.var "st") (.var "r"))) := by rw [prog_eq]; rfl
theorem at_14 : prog[14]? = some (.assign "r" (.mod (.var "en") (.sym "FRAME_SIZE" 4096))) := by rw [prog_eq]; rfl
theorem at_15 : prog[15]? = some (.assign "en" (.sub (.var "en") (.var "r"))) := by rw [prog_eq]; rfl
theorem at_16 : prog[16]? = some (.br (.lt (.var "st") (.sym "BOOT_LOW_MEMORY" 1048576)) 19) := by rw [prog_eq]; rfl
theorem at_17 : prog[17]? = some (.assign "st" (.sym "BOOT_LOW_MEMORY" 1048576)) := by rw [prog_eq]; rfl
theorem at_18 : prog[18]? = some (.jmp 19) := by rw [prog_eq]; rfl
theorem at_19 : prog[19]? = some (.br (.lt (.sym "BOOT_MAP_LIMIT" 549755813888) (.var "en")) 22) := by rw [prog_eq]; rfl
theorem at_20 : prog[20]? = some (.assign "en" (.sym "BOOT_MAP_LIMIT" 549755813888)) := by rw [prog_eq]; rfl
theorem at_21 : prog[21]? = some (.jmp 22) := by rw [prog_eq]; rfl
theorem at_22 : prog[22]? = some (.load "m0" (Ref.scalar "ms")) := by rw [prog_eq]; rfl
theorem at_23 : prog[23]? = some (.load "m1" (Ref.scalar "me")) := by rw [prog_eq]; rfl
theorem at_24 : prog[24]? = some (.br (.and (.lt (.var "m0") (.var "m1")) (.and (.lt (.var "st") (.var "m1")) (.lt (.var "m0") (.var "en")))) 88) := by rw [prog_eq]; rfl
theorem at_25 : prog[25]? = some (.assign "a" (.var "st")) := by rw [prog_eq]; rfl
theorem at_26 : prog[26]? = some (.assign "b" (.var "m0")) := by rw [prog_eq]; rfl
theorem at_27 : prog[27]? = some (.br (.lt (.var "a") (.var "b")) 56) := by rw [prog_eq]; rfl
theorem at_28 : prog[28]? = some (.assign "ov" (.lit 0)) := by rw [prog_eq]; rfl
theorem at_29 : prog[29]? = some (.assign "i" (.lit 0)) := by rw [prog_eq]; rfl
theorem at_30 : prog[30]? = some (.load "n" (Ref.scalar "nreg")) := by rw [prog_eq]; rfl
theorem at_31 : prog[31]? = some (.br (.lt (.var "i") (.var "n")) 39) := by rw [prog_eq]; rfl
theorem at_32 : prog[32]? = some (.load "s" (Ref.at "rs" (.var "i"))) := by rw [prog_eq]; rfl
theorem at_33 : prog[33]? = some (.load "e" (Ref.at "re" (.var "i"))) := by rw [prog_eq]; rfl
theorem at_34 : prog[34]? = some (.br (.and (.lt (.var "a") (.var "e")) (.lt (.var "s") (.var "b"))) 37) := by rw [prog_eq]; rfl
theorem at_35 : prog[35]? = some (.assign "ov" (.lit 1)) := by rw [prog_eq]; rfl
theorem at_36 : prog[36]? = some (.jmp 37) := by rw [prog_eq]; rfl
theorem at_37 : prog[37]? = some (.assign "i" (.add (.var "i") (.lit 1))) := by rw [prog_eq]; rfl
theorem at_38 : prog[38]? = some (.jmp 31) := by rw [prog_eq]; rfl
theorem at_39 : prog[39]? = some (.br (.ne (.var "ov") (.lit 0)) 42) := by rw [prog_eq]; rfl
theorem at_40 : prog[40]? = some (.prim "boot_region_overlap") := by rw [prog_eq]; rfl
theorem at_41 : prog[41]? = some (.jmp 55) := by rw [prog_eq]; rfl
theorem at_42 : prog[42]? = some (.br (.eq (.var "n") (.sym "BOOT_MAX_REGIONS" 32)) 45) := by rw [prog_eq]; rfl
theorem at_43 : prog[43]? = some (.prim "boot_region_full") := by rw [prog_eq]; rfl
theorem at_44 : prog[44]? = some (.jmp 55) := by rw [prog_eq]; rfl
theorem at_45 : prog[45]? = some (.store (Ref.at "rs" (.var "n")) (.var "a")) := by rw [prog_eq]; rfl
theorem at_46 : prog[46]? = some (.store (Ref.at "re" (.var "n")) (.var "b")) := by rw [prog_eq]; rfl
theorem at_47 : prog[47]? = some (.assign "d" (.sub (.var "b") (.var "a"))) := by rw [prog_eq]; rfl
theorem at_48 : prog[48]? = some (.load "tt" (Ref.scalar "total")) := by rw [prog_eq]; rfl
theorem at_49 : prog[49]? = some (.store (Ref.scalar "total") (.add (.var "tt") (.var "d"))) := by rw [prog_eq]; rfl
theorem at_50 : prog[50]? = some (.load "mx" (Ref.scalar "maxend")) := by rw [prog_eq]; rfl
theorem at_51 : prog[51]? = some (.br (.lt (.var "mx") (.var "b")) 54) := by rw [prog_eq]; rfl
theorem at_52 : prog[52]? = some (.store (Ref.scalar "maxend") (.var "b")) := by rw [prog_eq]; rfl
theorem at_53 : prog[53]? = some (.jmp 54) := by rw [prog_eq]; rfl
theorem at_54 : prog[54]? = some (.store (Ref.scalar "nreg") (.add (.var "n") (.lit 1))) := by rw [prog_eq]; rfl
theorem at_55 : prog[55]? = some (.jmp 56) := by rw [prog_eq]; rfl
theorem at_56 : prog[56]? = some (.assign "a" (.var "m1")) := by rw [prog_eq]; rfl
theorem at_57 : prog[57]? = some (.assign "b" (.var "en")) := by rw [prog_eq]; rfl
theorem at_58 : prog[58]? = some (.br (.lt (.var "a") (.var "b")) 87) := by rw [prog_eq]; rfl
theorem at_59 : prog[59]? = some (.assign "ov" (.lit 0)) := by rw [prog_eq]; rfl
theorem at_60 : prog[60]? = some (.assign "i" (.lit 0)) := by rw [prog_eq]; rfl
theorem at_61 : prog[61]? = some (.load "n" (Ref.scalar "nreg")) := by rw [prog_eq]; rfl
theorem at_62 : prog[62]? = some (.br (.lt (.var "i") (.var "n")) 70) := by rw [prog_eq]; rfl
theorem at_63 : prog[63]? = some (.load "s" (Ref.at "rs" (.var "i"))) := by rw [prog_eq]; rfl
theorem at_64 : prog[64]? = some (.load "e" (Ref.at "re" (.var "i"))) := by rw [prog_eq]; rfl
theorem at_65 : prog[65]? = some (.br (.and (.lt (.var "a") (.var "e")) (.lt (.var "s") (.var "b"))) 68) := by rw [prog_eq]; rfl
theorem at_66 : prog[66]? = some (.assign "ov" (.lit 1)) := by rw [prog_eq]; rfl
theorem at_67 : prog[67]? = some (.jmp 68) := by rw [prog_eq]; rfl
theorem at_68 : prog[68]? = some (.assign "i" (.add (.var "i") (.lit 1))) := by rw [prog_eq]; rfl
theorem at_69 : prog[69]? = some (.jmp 62) := by rw [prog_eq]; rfl
theorem at_70 : prog[70]? = some (.br (.ne (.var "ov") (.lit 0)) 73) := by rw [prog_eq]; rfl
theorem at_71 : prog[71]? = some (.prim "boot_region_overlap") := by rw [prog_eq]; rfl
theorem at_72 : prog[72]? = some (.jmp 86) := by rw [prog_eq]; rfl
theorem at_73 : prog[73]? = some (.br (.eq (.var "n") (.sym "BOOT_MAX_REGIONS" 32)) 76) := by rw [prog_eq]; rfl
theorem at_74 : prog[74]? = some (.prim "boot_region_full") := by rw [prog_eq]; rfl
theorem at_75 : prog[75]? = some (.jmp 86) := by rw [prog_eq]; rfl
theorem at_76 : prog[76]? = some (.store (Ref.at "rs" (.var "n")) (.var "a")) := by rw [prog_eq]; rfl
theorem at_77 : prog[77]? = some (.store (Ref.at "re" (.var "n")) (.var "b")) := by rw [prog_eq]; rfl
theorem at_78 : prog[78]? = some (.assign "d" (.sub (.var "b") (.var "a"))) := by rw [prog_eq]; rfl
theorem at_79 : prog[79]? = some (.load "tt" (Ref.scalar "total")) := by rw [prog_eq]; rfl
theorem at_80 : prog[80]? = some (.store (Ref.scalar "total") (.add (.var "tt") (.var "d"))) := by rw [prog_eq]; rfl
theorem at_81 : prog[81]? = some (.load "mx" (Ref.scalar "maxend")) := by rw [prog_eq]; rfl
theorem at_82 : prog[82]? = some (.br (.lt (.var "mx") (.var "b")) 85) := by rw [prog_eq]; rfl
theorem at_83 : prog[83]? = some (.store (Ref.scalar "maxend") (.var "b")) := by rw [prog_eq]; rfl
theorem at_84 : prog[84]? = some (.jmp 85) := by rw [prog_eq]; rfl
theorem at_85 : prog[85]? = some (.store (Ref.scalar "nreg") (.add (.var "n") (.lit 1))) := by rw [prog_eq]; rfl
theorem at_86 : prog[86]? = some (.jmp 87) := by rw [prog_eq]; rfl
theorem at_87 : prog[87]? = some (.jmp 119) := by rw [prog_eq]; rfl
theorem at_88 : prog[88]? = some (.assign "a" (.var "st")) := by rw [prog_eq]; rfl
theorem at_89 : prog[89]? = some (.assign "b" (.var "en")) := by rw [prog_eq]; rfl
theorem at_90 : prog[90]? = some (.br (.lt (.var "a") (.var "b")) 119) := by rw [prog_eq]; rfl
theorem at_91 : prog[91]? = some (.assign "ov" (.lit 0)) := by rw [prog_eq]; rfl
theorem at_92 : prog[92]? = some (.assign "i" (.lit 0)) := by rw [prog_eq]; rfl
theorem at_93 : prog[93]? = some (.load "n" (Ref.scalar "nreg")) := by rw [prog_eq]; rfl
theorem at_94 : prog[94]? = some (.br (.lt (.var "i") (.var "n")) 102) := by rw [prog_eq]; rfl
theorem at_95 : prog[95]? = some (.load "s" (Ref.at "rs" (.var "i"))) := by rw [prog_eq]; rfl
theorem at_96 : prog[96]? = some (.load "e" (Ref.at "re" (.var "i"))) := by rw [prog_eq]; rfl
theorem at_97 : prog[97]? = some (.br (.and (.lt (.var "a") (.var "e")) (.lt (.var "s") (.var "b"))) 100) := by rw [prog_eq]; rfl
theorem at_98 : prog[98]? = some (.assign "ov" (.lit 1)) := by rw [prog_eq]; rfl
theorem at_99 : prog[99]? = some (.jmp 100) := by rw [prog_eq]; rfl
theorem at_100 : prog[100]? = some (.assign "i" (.add (.var "i") (.lit 1))) := by rw [prog_eq]; rfl
theorem at_101 : prog[101]? = some (.jmp 94) := by rw [prog_eq]; rfl
theorem at_102 : prog[102]? = some (.br (.ne (.var "ov") (.lit 0)) 105) := by rw [prog_eq]; rfl
theorem at_103 : prog[103]? = some (.prim "boot_region_overlap") := by rw [prog_eq]; rfl
theorem at_104 : prog[104]? = some (.jmp 118) := by rw [prog_eq]; rfl
theorem at_105 : prog[105]? = some (.br (.eq (.var "n") (.sym "BOOT_MAX_REGIONS" 32)) 108) := by rw [prog_eq]; rfl
theorem at_106 : prog[106]? = some (.prim "boot_region_full") := by rw [prog_eq]; rfl
theorem at_107 : prog[107]? = some (.jmp 118) := by rw [prog_eq]; rfl
theorem at_108 : prog[108]? = some (.store (Ref.at "rs" (.var "n")) (.var "a")) := by rw [prog_eq]; rfl
theorem at_109 : prog[109]? = some (.store (Ref.at "re" (.var "n")) (.var "b")) := by rw [prog_eq]; rfl
theorem at_110 : prog[110]? = some (.assign "d" (.sub (.var "b") (.var "a"))) := by rw [prog_eq]; rfl
theorem at_111 : prog[111]? = some (.load "tt" (Ref.scalar "total")) := by rw [prog_eq]; rfl
theorem at_112 : prog[112]? = some (.store (Ref.scalar "total") (.add (.var "tt") (.var "d"))) := by rw [prog_eq]; rfl
theorem at_113 : prog[113]? = some (.load "mx" (Ref.scalar "maxend")) := by rw [prog_eq]; rfl
theorem at_114 : prog[114]? = some (.br (.lt (.var "mx") (.var "b")) 117) := by rw [prog_eq]; rfl
theorem at_115 : prog[115]? = some (.store (Ref.scalar "maxend") (.var "b")) := by rw [prog_eq]; rfl
theorem at_116 : prog[116]? = some (.jmp 117) := by rw [prog_eq]; rfl
theorem at_117 : prog[117]? = some (.store (Ref.scalar "nreg") (.add (.var "n") (.lit 1))) := by rw [prog_eq]; rfl
theorem at_118 : prog[118]? = some (.jmp 119) := by rw [prog_eq]; rfl
theorem at_119 : prog[119]? = some (.choose "go" (.lit 2)) := by rw [prog_eq]; rfl
theorem at_120 : prog[120]? = some (.jmp 8) := by rw [prog_eq]; rfl
theorem at_121 : prog[121]? = some (.choose "x" (.lit 4503599627370496)) := by rw [prog_eq]; rfl
theorem at_122 : prog[122]? = some (.assign "ke" (.add (.sym "KERNEL_LMA" 1048576) (.mul (.var "x") (.sym "FRAME_SIZE" 4096)))) := by rw [prog_eq]; rfl
theorem at_123 : prog[123]? = some (.assign "i" (.lit 0)) := by rw [prog_eq]; rfl
theorem at_124 : prog[124]? = some (.load "n" (Ref.scalar "nreg")) := by rw [prog_eq]; rfl
theorem at_125 : prog[125]? = some (.br (.lt (.var "i") (.var "n")) 134) := by rw [prog_eq]; rfl
theorem at_126 : prog[126]? = some (.load "s" (Ref.at "rs" (.var "i"))) := by rw [prog_eq]; rfl
theorem at_127 : prog[127]? = some (.load "e" (Ref.at "re" (.var "i"))) := by rw [prog_eq]; rfl
theorem at_128 : prog[128]? = some (.br (.and (.or (.lt (.var "s") (.sym "KERNEL_LMA" 1048576)) (.eq (.var "s") (.sym "KERNEL_LMA" 1048576))) (.or (.lt (.var "ke") (.var "e")) (.eq (.var "ke") (.var "e")))) 132) := by rw [prog_eq]; rfl
theorem at_129 : prog[129]? = some (.store (Ref.scalar "bnext") (.var "ke")) := by rw [prog_eq]; rfl
theorem at_130 : prog[130]? = some (.store (Ref.scalar "blimit") (.var "e")) := by rw [prog_eq]; rfl
theorem at_131 : prog[131]? = some (.jmp 132) := by rw [prog_eq]; rfl
theorem at_132 : prog[132]? = some (.assign "i" (.add (.var "i") (.lit 1))) := by rw [prog_eq]; rfl
theorem at_133 : prog[133]? = some (.jmp 125) := by rw [prog_eq]; rfl
theorem at_134 : prog[134]? = some (.load "m0" (Ref.scalar "ms")) := by rw [prog_eq]; rfl
theorem at_135 : prog[135]? = some (.load "m1" (Ref.scalar "me")) := by rw [prog_eq]; rfl
theorem at_136 : prog[136]? = some (.load "bl" (Ref.scalar "blimit")) := by rw [prog_eq]; rfl
theorem at_137 : prog[137]? = some (.br (.and (.lt (.var "m0") (.var "m1")) (.eq (.var "bl") (.var "m0"))) 149) := by rw [prog_eq]; rfl
theorem at_138 : prog[138]? = some (.assign "i" (.lit 0)) := by rw [prog_eq]; rfl
theorem at_139 : prog[139]? = some (.br (.lt (.var "i") (.var "n")) 148) := by rw [prog_eq]; rfl
theorem at_140 : prog[140]? = some (.load "s" (Ref.at "rs" (.var "i"))) := by rw [prog_eq]; rfl
theorem at_141 : prog[141]? = some (.br (.eq (.var "s") (.var "m1")) 146) := by rw [prog_eq]; rfl
theorem at_142 : prog[142]? = some (.load "e" (Ref.at "re" (.var "i"))) := by rw [prog_eq]; rfl
theorem at_143 : prog[143]? = some (.store (Ref.scalar "bnext") (.var "m1")) := by rw [prog_eq]; rfl
theorem at_144 : prog[144]? = some (.store (Ref.scalar "blimit") (.var "e")) := by rw [prog_eq]; rfl
theorem at_145 : prog[145]? = some (.jmp 146) := by rw [prog_eq]; rfl
theorem at_146 : prog[146]? = some (.assign "i" (.add (.var "i") (.lit 1))) := by rw [prog_eq]; rfl
theorem at_147 : prog[147]? = some (.jmp 139) := by rw [prog_eq]; rfl
theorem at_148 : prog[148]? = some (.jmp 149) := by rw [prog_eq]; rfl
theorem at_149 : prog[149]? = some (.load "bl" (Ref.scalar "blimit")) := by rw [prog_eq]; rfl
theorem at_150 : prog[150]? = some (.br (.eq (.var "bl") (.lit 0)) 153) := by rw [prog_eq]; rfl
theorem at_151 : prog[151]? = some (.prim "boot_no_image_region") := by rw [prog_eq]; rfl
theorem at_152 : prog[152]? = some (.jmp 153) := by rw [prog_eq]; rfl
theorem at_153 : prog[153]? = some (.load "bl" (Ref.scalar "blimit")) := by rw [prog_eq]; rfl
theorem at_154 : prog[154]? = some (.br (.eq (.var "bl") (.lit 0)) 158) := by rw [prog_eq]; rfl
theorem at_155 : prog[155]? = some (.br .tt 157) := by rw [prog_eq]; rfl
theorem at_156 : prog[156]? = some (.jmp 155) := by rw [prog_eq]; rfl
theorem at_157 : prog[157]? = some (.jmp 204) := by rw [prog_eq]; rfl
theorem at_158 : prog[158]? = some (.choose "go" (.lit 2)) := by rw [prog_eq]; rfl
theorem at_159 : prog[159]? = some (.br (.ne (.var "go") (.lit 0)) 173) := by rw [prog_eq]; rfl
theorem at_160 : prog[160]? = some (.choose "np" (.lit 4503599627370496)) := by rw [prog_eq]; rfl
theorem at_161 : prog[161]? = some (.load "bn" (Ref.scalar "bnext")) := by rw [prog_eq]; rfl
theorem at_162 : prog[162]? = some (.load "bl" (Ref.scalar "blimit")) := by rw [prog_eq]; rfl
theorem at_163 : prog[163]? = some (.assign "p" (.lit 0)) := by rw [prog_eq]; rfl
theorem at_164 : prog[164]? = some (.assign "w" (.mul (.var "np") (.sym "FRAME_SIZE" 4096))) := by rw [prog_eq]; rfl
theorem at_165 : prog[165]? = some (.br (.lt (.var "bl") (.add (.var "bn") (.var "w"))) 168) := by rw [prog_eq]; rfl
theorem at_166 : prog[166]? = some (.prim "boot_out_of_pages") := by rw [prog_eq]; rfl
theorem at_167 : prog[167]? = some (.jmp 170) := by rw [prog_eq]; rfl
theorem at_168 : prog[168]? = some (.store (Ref.scalar "bnext") (.add (.var "bn") (.var "w"))) := by rw [prog_eq]; rfl
theorem at_169 : prog[169]? = some (.assign "p" (.var "bn")) := by rw [prog_eq]; rfl
theorem at_170 : prog[170]? = some (.label "got") := by rw [prog_eq]; rfl
theorem at_171 : prog[171]? = some (.choose "go" (.lit 2)) := by rw [prog_eq]; rfl
theorem at_172 : prog[172]? = some (.jmp 159) := by rw [prog_eq]; rfl
theorem at_173 : prog[173]? = some (.assign "fr" (.lit 0)) := by rw [prog_eq]; rfl
theorem at_174 : prog[174]? = some (.assign "i" (.lit 0)) := by rw [prog_eq]; rfl
theorem at_175 : prog[175]? = some (.load "n" (Ref.scalar "nreg")) := by rw [prog_eq]; rfl
theorem at_176 : prog[176]? = some (.load "bn" (Ref.scalar "bnext")) := by rw [prog_eq]; rfl
theorem at_177 : prog[177]? = some (.br (.lt (.var "i") (.var "n")) 189) := by rw [prog_eq]; rfl
theorem at_178 : prog[178]? = some (.load "p" (Ref.at "rs" (.var "i"))) := by rw [prog_eq]; rfl
theorem at_179 : prog[179]? = some (.load "e" (Ref.at "re" (.var "i"))) := by rw [prog_eq]; rfl
theorem at_180 : prog[180]? = some (.br (.lt (.var "p") (.var "e")) 187) := by rw [prog_eq]; rfl
theorem at_181 : prog[181]? = some (.br (.or (.lt (.var "p") (.sym "KERNEL_LMA" 1048576)) (.or (.lt (.var "bn") (.var "p")) (.eq (.var "bn") (.var "p")))) 185) := by rw [prog_eq]; rfl
theorem at_182 : prog[182]? = some (.fetchAdd "_" (Ref.at "freed" (.var "p")) (.lit 1)) := by rw [prog_eq]; rfl
theorem at_183 : prog[183]? = some (.assign "fr" (.add (.var "fr") (.lit 1))) := by rw [prog_eq]; rfl
theorem at_184 : prog[184]? = some (.jmp 185) := by rw [prog_eq]; rfl
theorem at_185 : prog[185]? = some (.assign "p" (.add (.var "p") (.sym "FRAME_SIZE" 4096))) := by rw [prog_eq]; rfl
theorem at_186 : prog[186]? = some (.jmp 180) := by rw [prog_eq]; rfl
theorem at_187 : prog[187]? = some (.assign "i" (.add (.var "i") (.lit 1))) := by rw [prog_eq]; rfl
theorem at_188 : prog[188]? = some (.jmp 177) := by rw [prog_eq]; rfl
theorem at_189 : prog[189]? = some (.store (Ref.scalar "blimit") (.var "bn")) := by rw [prog_eq]; rfl
theorem at_190 : prog[190]? = some (.label "released") := by rw [prog_eq]; rfl
theorem at_191 : prog[191]? = some (.br .tt 204) := by rw [prog_eq]; rfl
theorem at_192 : prog[192]? = some (.choose "np" (.lit 4503599627370496)) := by rw [prog_eq]; rfl
theorem at_193 : prog[193]? = some (.load "bn" (Ref.scalar "bnext")) := by rw [prog_eq]; rfl
theorem at_194 : prog[194]? = some (.load "bl" (Ref.scalar "blimit")) := by rw [prog_eq]; rfl
theorem at_195 : prog[195]? = some (.assign "p" (.lit 0)) := by rw [prog_eq]; rfl
theorem at_196 : prog[196]? = some (.assign "w" (.mul (.var "np") (.sym "FRAME_SIZE" 4096))) := by rw [prog_eq]; rfl
theorem at_197 : prog[197]? = some (.br (.lt (.var "bl") (.add (.var "bn") (.var "w"))) 200) := by rw [prog_eq]; rfl
theorem at_198 : prog[198]? = some (.prim "boot_out_of_pages") := by rw [prog_eq]; rfl
theorem at_199 : prog[199]? = some (.jmp 202) := by rw [prog_eq]; rfl
theorem at_200 : prog[200]? = some (.store (Ref.scalar "bnext") (.add (.var "bn") (.var "w"))) := by rw [prog_eq]; rfl
theorem at_201 : prog[201]? = some (.assign "p" (.var "bn")) := by rw [prog_eq]; rfl
theorem at_202 : prog[202]? = some (.label "late") := by rw [prog_eq]; rfl
theorem at_203 : prog[203]? = some (.jmp 191) := by rw [prog_eq]; rfl

/-! ## The invariant

One clause per fact, each guarded by the pcs it holds at; `pc`, `l`
and `g` are the one CPU's program counter and locals and the memory. -/

structure I (pc : Nat) (l : String → Nat) (g : Store) : Prop where
  regs : Regs (g "rs") (g "re") (g "maxend" 0) (g "ms" 0) (g "me" 0) (g "nreg" 0)
  n0 : pc ≤ 6 → g "nreg" 0 = 0
  alms : 4 ≤ pc → g "ms" 0 % 4096 = 0
  alme : 7 ≤ pc → g "me" 0 % 4096 = 0
  r3 : pc = 3 → l "r" = l "s" % 4096
  r6 : pc = 6 → l "r" = l "e" % 4096
  r13 : pc = 13 → l "r" = l "st" % 4096
  alst : 14 ≤ pc ∧ pc ≤ 118 → l "st" % 4096 = 0
  r15 : pc = 15 → l "r" = l "en" % 4096
  alen : 16 ≤ pc ∧ pc ≤ 118 → l "en" % 4096 = 0
  lost : 18 ≤ pc ∧ pc ≤ 118 → 1048576 ≤ l "st"
  hien : 21 ≤ pc ∧ pc ≤ 118 → l "en" ≤ 549755813888
  m0 : 23 ≤ pc ∧ pc ≤ 118 → l "m0" = g "ms" 0
  m1 : 24 ≤ pc ∧ pc ≤ 118 → l "m1" = g "me" 0
  cut : 25 ≤ pc ∧ pc ≤ 87 → l "m0" < l "m1" ∧ l "st" < l "m1" ∧ l "m0" < l "en"
  whole : 88 ≤ pc ∧ pc ≤ 118 → ¬(l "m0" < l "m1" ∧ l "st" < l "m1" ∧ l "m0" < l "en")
  a1 : 26 ≤ pc ∧ pc ≤ 55 → l "a" = l "st"
  b1 : 27 ≤ pc ∧ pc ≤ 55 → l "b" = l "m0"
  a2 : 57 ≤ pc ∧ pc ≤ 86 → l "a" = l "m1"
  b2 : 58 ≤ pc ∧ pc ≤ 86 → l "b" = l "en"
  a3 : 89 ≤ pc ∧ pc ≤ 118 → l "a" = l "st"
  b3 : 90 ≤ pc ∧ pc ≤ 118 → l "b" = l "en"
  plt : ((28 ≤ pc ∧ pc ≤ 54) ∨ (59 ≤ pc ∧ pc ≤ 85) ∨ (91 ≤ pc ∧ pc ≤ 117)) → l "a" < l "b"
  pn : ((31 ≤ pc ∧ pc ≤ 54) ∨ (62 ≤ pc ∧ pc ≤ 85) ∨ (94 ≤ pc ∧ pc ≤ 117)) → l "n" = g "nreg" 0
  pi0 : ((30 ≤ pc ∧ pc ≤ 30) ∨ (61 ≤ pc ∧ pc ≤ 61) ∨ (93 ≤ pc ∧ pc ≤ 93)) → l "i" = 0
  pil : ((31 ≤ pc ∧ pc ≤ 38) ∨ (62 ≤ pc ∧ pc ≤ 69) ∨ (94 ≤ pc ∧ pc ≤ 101)) → l "i" ≤ l "n"
  pap : (((31 ≤ pc ∧ pc ≤ 35) ∨ (62 ≤ pc ∧ pc ≤ 66) ∨ (94 ≤ pc ∧ pc ≤ 98)) ∨ ((38 ≤ pc ∧ pc ≤ 38) ∨ (69 ≤ pc ∧ pc ≤ 69) ∨ (101 ≤ pc ∧ pc ≤ 101))) → l "ov" = 0 → ∀ j, j < l "i" → g "re" j ≤ l "a" ∨ l "b" ≤ g "rs" j
  pin : ((32 ≤ pc ∧ pc ≤ 37) ∨ (63 ≤ pc ∧ pc ≤ 68) ∨ (95 ≤ pc ∧ pc ≤ 100)) → l "i" < l "n"
  ps : ((33 ≤ pc ∧ pc ≤ 35) ∨ (64 ≤ pc ∧ pc ≤ 66) ∨ (96 ≤ pc ∧ pc ≤ 98)) → l "s" = g "rs" (l "i")
  pe : ((34 ≤ pc ∧ pc ≤ 35) ∨ (65 ≤ pc ∧ pc ≤ 66) ∨ (97 ≤ pc ∧ pc ≤ 98)) → l "e" = g "re" (l "i")
  pov : ((36 ≤ pc ∧ pc ≤ 36) ∨ (67 ≤ pc ∧ pc ≤ 67) ∨ (99 ≤ pc ∧ pc ≤ 99)) → l "ov" ≠ 0
  pap1 : ((37 ≤ pc ∧ pc ≤ 37) ∨ (68 ≤ pc ∧ pc ≤ 68) ∨ (100 ≤ pc ∧ pc ≤ 100)) → l "ov" = 0 → ∀ j, j < l "i" + 1 → g "re" j ≤ l "a" ∨ l "b" ≤ g "rs" j
  papn : ((39 ≤ pc ∧ pc ≤ 54) ∨ (70 ≤ pc ∧ pc ≤ 85) ∨ (102 ≤ pc ∧ pc ≤ 117)) → l "ov" = 0 → ∀ j, j < l "n" → g "re" j ≤ l "a" ∨ l "b" ≤ g "rs" j
  pov0 : ((42 ≤ pc ∧ pc ≤ 54) ∨ (73 ≤ pc ∧ pc ≤ 85) ∨ (105 ≤ pc ∧ pc ≤ 117)) → l "ov" = 0
  pfull : ((45 ≤ pc ∧ pc ≤ 54) ∨ (76 ≤ pc ∧ pc ≤ 85) ∨ (108 ≤ pc ∧ pc ≤ 117)) → l "n" < 32
  prs : ((46 ≤ pc ∧ pc ≤ 54) ∨ (77 ≤ pc ∧ pc ≤ 85) ∨ (109 ≤ pc ∧ pc ≤ 117)) → g "rs" (l "n") = l "a"
  pre : ((47 ≤ pc ∧ pc ≤ 54) ∨ (78 ≤ pc ∧ pc ≤ 85) ∨ (110 ≤ pc ∧ pc ≤ 117)) → g "re" (l "n") = l "b"
  pmx : ((51 ≤ pc ∧ pc ≤ 52) ∨ (82 ≤ pc ∧ pc ≤ 83) ∨ (114 ≤ pc ∧ pc ≤ 115)) → l "mx" = g "maxend" 0
  pmxlt : ((52 ≤ pc ∧ pc ≤ 52) ∨ (83 ≤ pc ∧ pc ≤ 83) ∨ (115 ≤ pc ∧ pc ≤ 115)) → l "mx" < l "b"
  pmxb : ((53 ≤ pc ∧ pc ≤ 54) ∨ (84 ≤ pc ∧ pc ≤ 85) ∨ (116 ≤ pc ∧ pc ≤ 117)) → l "b" ≤ g "maxend" 0
  n157 : pc = 157 → False
  zb : pc ≤ 123 → g "blimit" 0 = 0 ∧ g "bnext" 0 = 0
  ke : 123 ≤ pc ∧ pc ≤ 153 → l "ke" % 4096 = 0 ∧ 1048576 ≤ l "ke"
  bok : 123 ≤ pc ∧ pc ≤ 189 ∧ pc ≠ 130 ∧ pc ≠ 144 → BumpOK (g "rs") (g "re") (g "nreg" 0) (g "bnext" 0) (g "blimit" 0)
  bn_ : 125 ≤ pc ∧ pc ≤ 148 → l "n" = g "nreg" 0
  bi : (126 ≤ pc ∧ pc ≤ 132) ∨ (140 ≤ pc ∧ pc ≤ 146) → l "i" < l "n"
  bs : (127 ≤ pc ∧ pc ≤ 131) ∨ (141 ≤ pc ∧ pc ≤ 145) → l "s" = g "rs" (l "i")
  be : (128 ≤ pc ∧ pc ≤ 131) ∨ (143 ≤ pc ∧ pc ≤ 145) → l "e" = g "re" (l "i")
  bc : 129 ≤ pc ∧ pc ≤ 130 → l "s" ≤ 1048576 ∧ l "ke" ≤ l "e"
  b130 : pc = 130 → g "bnext" 0 = l "ke"
  bm1 : 136 ≤ pc ∧ pc ≤ 148 → l "m1" = g "me" 0
  bsm : 142 ≤ pc ∧ pc ≤ 144 → l "s" = l "m1"
  b144 : pc = 144 → g "bnext" 0 = l "m1"
  bl154 : pc = 154 → l "bl" = g "blimit" 0
  live : 158 ≤ pc ∧ pc ≤ 189 → g "blimit" 0 ≠ 0
  abn : (162 ≤ pc ∧ pc ≤ 168) ∨ (194 ≤ pc ∧ pc ≤ 200) → l "bn" = g "bnext" 0
  abl : (163 ≤ pc ∧ pc ≤ 168) ∨ (195 ≤ pc ∧ pc ≤ 200) → l "bl" = g "blimit" 0
  aw : (165 ≤ pc ∧ pc ≤ 168) ∨ (197 ≤ pc ∧ pc ≤ 200) → l "w" = l "np" * 4096
  afit : pc = 168 ∨ pc = 200 → l "bn" + l "w" ≤ l "bl"
  fz : pc ≤ 176 → ∀ q, g "freed" q = 0
  ri0 : 175 ≤ pc ∧ pc ≤ 176 → l "i" = 0
  rn : 176 ≤ pc ∧ pc ≤ 189 → l "n" = g "nreg" 0
  rbn : 177 ≤ pc ∧ pc ≤ 189 → l "bn" = g "bnext" 0
  rile : pc = 177 ∨ pc = 188 → l "i" ≤ l "n"
  rilt : 178 ≤ pc ∧ pc ≤ 187 → l "i" < l "n"
  rfr : (177 ≤ pc ∧ pc ≤ 179) ∨ pc = 188 → Fr (g "freed") (l "bn") (Rj (g "rs") (g "re") (l "i"))
  rp179 : pc = 179 → l "p" = g "rs" (l "i")
  re_ : 180 ≤ pc ∧ pc ≤ 186 → l "e" = g "re" (l "i")
  rp : 180 ≤ pc ∧ pc ≤ 186 → l "p" % 4096 = 0 ∧ g "rs" (l "i") ≤ l "p"
  rple : pc = 180 ∨ pc = 186 → l "p" ≤ l "e"
  rplt : 181 ≤ pc ∧ pc ≤ 185 → l "p" < l "e"
  rcond : pc = 182 → l "p" < 1048576 ∨ l "bn" ≤ l "p"
  rfrp : (180 ≤ pc ∧ pc ≤ 182) ∨ pc = 186 → Fr (g "freed") (l "bn") (fun q => Rj (g "rs") (g "re") (l "i") q ∨ (g "rs" (l "i") ≤ q ∧ q < l "p"))
  rfrq : 183 ≤ pc ∧ pc ≤ 185 → Fr (g "freed") (l "bn") (fun q => Rj (g "rs") (g "re") (l "i") q ∨ (g "rs" (l "i") ≤ q ∧ q < l "p" + 4096))
  rfr1 : pc = 187 → Fr (g "freed") (l "bn") (Rj (g "rs") (g "re") (l "i" + 1))
  rfrn : pc = 189 → Fr (g "freed") (l "bn") (Rj (g "rs") (g "re") (l "n"))
  closed : 190 ≤ pc → g "blimit" 0 = g "bnext" 0 ∧ Fr (g "freed") (g "bnext" 0) (Rj (g "rs") (g "re") (g "nreg" 0))


/-- The invariant: the assertion at the one CPU's pc. -/
def Inv (s : Sys 1) : Prop := I (s.cpu 0).pc (s.cpu 0).l s.g

-- BEGIN boot_alloc_regen.py: data
/-! ## The invariant as data

Generated by memory_management/boot_alloc_regen.py from `I`
and the program: each clause a `Cl` (model/Clause.lean), tied to
its field by `I.all` and `I.of_all`. `I.carry` is
`AllCl.carry` for `I`: a step carries the clauses the kernel's
check passes, and the excepted ones are what a pc proves. -/

def C_regs : Cl :=
  ⟨.pc (fun _ => True) (fun _ => inferInstance),
   [], ["maxend", "me", "ms", "nreg", "re", "rs"], fun g c => Regs (g "rs") (g "re") (g "maxend" 0) (g "ms" 0) (g "me" 0) (g "nreg" 0),
   fun g g' c c' hg hl hid h => by simpa only [hg "maxend" (by simp), hg "me" (by simp), hg "ms" (by simp), hg "nreg" (by simp), hg "re" (by simp), hg "rs" (by simp)] using h⟩

def C_n0 : Cl :=
  ⟨.pc (fun pc => pc ≤ 6) (fun _ => inferInstance),
   [], ["nreg"], fun g c => g "nreg" 0 = 0,
   fun g g' c c' hg hl hid h => by simpa only [hg "nreg" (by simp)] using h⟩

def C_alms : Cl :=
  ⟨.pc (fun pc => 4 ≤ pc) (fun _ => inferInstance),
   [], ["ms"], fun g c => g "ms" 0 % 4096 = 0,
   fun g g' c c' hg hl hid h => by simpa only [hg "ms" (by simp)] using h⟩

def C_alme : Cl :=
  ⟨.pc (fun pc => 7 ≤ pc) (fun _ => inferInstance),
   [], ["me"], fun g c => g "me" 0 % 4096 = 0,
   fun g g' c c' hg hl hid h => by simpa only [hg "me" (by simp)] using h⟩

def C_r3 : Cl :=
  ⟨.pc (fun pc => pc = 3) (fun _ => inferInstance),
   ["r", "s"], [], fun g c => c.l "r" = c.l "s" % 4096,
   fun g g' c c' hg hl hid h => by simpa only [hl "r" (by simp), hl "s" (by simp)] using h⟩

def C_r6 : Cl :=
  ⟨.pc (fun pc => pc = 6) (fun _ => inferInstance),
   ["e", "r"], [], fun g c => c.l "r" = c.l "e" % 4096,
   fun g g' c c' hg hl hid h => by simpa only [hl "e" (by simp), hl "r" (by simp)] using h⟩

def C_r13 : Cl :=
  ⟨.pc (fun pc => pc = 13) (fun _ => inferInstance),
   ["r", "st"], [], fun g c => c.l "r" = c.l "st" % 4096,
   fun g g' c c' hg hl hid h => by simpa only [hl "r" (by simp), hl "st" (by simp)] using h⟩

def C_alst : Cl :=
  ⟨.pc (fun pc => 14 ≤ pc ∧ pc ≤ 118) (fun _ => inferInstance),
   ["st"], [], fun g c => c.l "st" % 4096 = 0,
   fun g g' c c' hg hl hid h => by simpa only [hl "st" (by simp)] using h⟩

def C_r15 : Cl :=
  ⟨.pc (fun pc => pc = 15) (fun _ => inferInstance),
   ["en", "r"], [], fun g c => c.l "r" = c.l "en" % 4096,
   fun g g' c c' hg hl hid h => by simpa only [hl "en" (by simp), hl "r" (by simp)] using h⟩

def C_alen : Cl :=
  ⟨.pc (fun pc => 16 ≤ pc ∧ pc ≤ 118) (fun _ => inferInstance),
   ["en"], [], fun g c => c.l "en" % 4096 = 0,
   fun g g' c c' hg hl hid h => by simpa only [hl "en" (by simp)] using h⟩

def C_lost : Cl :=
  ⟨.pc (fun pc => 18 ≤ pc ∧ pc ≤ 118) (fun _ => inferInstance),
   ["st"], [], fun g c => 1048576 ≤ c.l "st",
   fun g g' c c' hg hl hid h => by simpa only [hl "st" (by simp)] using h⟩

def C_hien : Cl :=
  ⟨.pc (fun pc => 21 ≤ pc ∧ pc ≤ 118) (fun _ => inferInstance),
   ["en"], [], fun g c => c.l "en" ≤ 549755813888,
   fun g g' c c' hg hl hid h => by simpa only [hl "en" (by simp)] using h⟩

def C_m0 : Cl :=
  ⟨.pc (fun pc => 23 ≤ pc ∧ pc ≤ 118) (fun _ => inferInstance),
   ["m0"], ["ms"], fun g c => c.l "m0" = g "ms" 0,
   fun g g' c c' hg hl hid h => by simpa only [hg "ms" (by simp), hl "m0" (by simp)] using h⟩

def C_m1 : Cl :=
  ⟨.pc (fun pc => 24 ≤ pc ∧ pc ≤ 118) (fun _ => inferInstance),
   ["m1"], ["me"], fun g c => c.l "m1" = g "me" 0,
   fun g g' c c' hg hl hid h => by simpa only [hg "me" (by simp), hl "m1" (by simp)] using h⟩

def C_cut : Cl :=
  ⟨.pc (fun pc => 25 ≤ pc ∧ pc ≤ 87) (fun _ => inferInstance),
   ["en", "m0", "m1", "st"], [], fun g c => c.l "m0" < c.l "m1" ∧ c.l "st" < c.l "m1" ∧ c.l "m0" < c.l "en",
   fun g g' c c' hg hl hid h => by simpa only [hl "en" (by simp), hl "m0" (by simp), hl "m1" (by simp), hl "st" (by simp)] using h⟩

def C_whole : Cl :=
  ⟨.pc (fun pc => 88 ≤ pc ∧ pc ≤ 118) (fun _ => inferInstance),
   ["en", "m0", "m1", "st"], [], fun g c => ¬(c.l "m0" < c.l "m1" ∧ c.l "st" < c.l "m1" ∧ c.l "m0" < c.l "en"),
   fun g g' c c' hg hl hid h => by simpa only [hl "en" (by simp), hl "m0" (by simp), hl "m1" (by simp), hl "st" (by simp)] using h⟩

def C_a1 : Cl :=
  ⟨.pc (fun pc => 26 ≤ pc ∧ pc ≤ 55) (fun _ => inferInstance),
   ["a", "st"], [], fun g c => c.l "a" = c.l "st",
   fun g g' c c' hg hl hid h => by simpa only [hl "a" (by simp), hl "st" (by simp)] using h⟩

def C_b1 : Cl :=
  ⟨.pc (fun pc => 27 ≤ pc ∧ pc ≤ 55) (fun _ => inferInstance),
   ["b", "m0"], [], fun g c => c.l "b" = c.l "m0",
   fun g g' c c' hg hl hid h => by simpa only [hl "b" (by simp), hl "m0" (by simp)] using h⟩

def C_a2 : Cl :=
  ⟨.pc (fun pc => 57 ≤ pc ∧ pc ≤ 86) (fun _ => inferInstance),
   ["a", "m1"], [], fun g c => c.l "a" = c.l "m1",
   fun g g' c c' hg hl hid h => by simpa only [hl "a" (by simp), hl "m1" (by simp)] using h⟩

def C_b2 : Cl :=
  ⟨.pc (fun pc => 58 ≤ pc ∧ pc ≤ 86) (fun _ => inferInstance),
   ["b", "en"], [], fun g c => c.l "b" = c.l "en",
   fun g g' c c' hg hl hid h => by simpa only [hl "b" (by simp), hl "en" (by simp)] using h⟩

def C_a3 : Cl :=
  ⟨.pc (fun pc => 89 ≤ pc ∧ pc ≤ 118) (fun _ => inferInstance),
   ["a", "st"], [], fun g c => c.l "a" = c.l "st",
   fun g g' c c' hg hl hid h => by simpa only [hl "a" (by simp), hl "st" (by simp)] using h⟩

def C_b3 : Cl :=
  ⟨.pc (fun pc => 90 ≤ pc ∧ pc ≤ 118) (fun _ => inferInstance),
   ["b", "en"], [], fun g c => c.l "b" = c.l "en",
   fun g g' c c' hg hl hid h => by simpa only [hl "b" (by simp), hl "en" (by simp)] using h⟩

def C_plt : Cl :=
  ⟨.pc (fun pc => ((28 ≤ pc ∧ pc ≤ 54) ∨ (59 ≤ pc ∧ pc ≤ 85) ∨ (91 ≤ pc ∧ pc ≤ 117))) (fun _ => inferInstance),
   ["a", "b"], [], fun g c => c.l "a" < c.l "b",
   fun g g' c c' hg hl hid h => by simpa only [hl "a" (by simp), hl "b" (by simp)] using h⟩

def C_pn : Cl :=
  ⟨.pc (fun pc => ((31 ≤ pc ∧ pc ≤ 54) ∨ (62 ≤ pc ∧ pc ≤ 85) ∨ (94 ≤ pc ∧ pc ≤ 117))) (fun _ => inferInstance),
   ["n"], ["nreg"], fun g c => c.l "n" = g "nreg" 0,
   fun g g' c c' hg hl hid h => by simpa only [hg "nreg" (by simp), hl "n" (by simp)] using h⟩

def C_pi0 : Cl :=
  ⟨.pc (fun pc => ((30 ≤ pc ∧ pc ≤ 30) ∨ (61 ≤ pc ∧ pc ≤ 61) ∨ (93 ≤ pc ∧ pc ≤ 93))) (fun _ => inferInstance),
   ["i"], [], fun g c => c.l "i" = 0,
   fun g g' c c' hg hl hid h => by simpa only [hl "i" (by simp)] using h⟩

def C_pil : Cl :=
  ⟨.pc (fun pc => ((31 ≤ pc ∧ pc ≤ 38) ∨ (62 ≤ pc ∧ pc ≤ 69) ∨ (94 ≤ pc ∧ pc ≤ 101))) (fun _ => inferInstance),
   ["i", "n"], [], fun g c => c.l "i" ≤ c.l "n",
   fun g g' c c' hg hl hid h => by simpa only [hl "i" (by simp), hl "n" (by simp)] using h⟩

def C_pap : Cl :=
  ⟨.pc (fun pc => (((31 ≤ pc ∧ pc ≤ 35) ∨ (62 ≤ pc ∧ pc ≤ 66) ∨ (94 ≤ pc ∧ pc ≤ 98)) ∨ ((38 ≤ pc ∧ pc ≤ 38) ∨ (69 ≤ pc ∧ pc ≤ 69) ∨ (101 ≤ pc ∧ pc ≤ 101)))) (fun _ => inferInstance),
   ["a", "b", "i", "ov"], ["re", "rs"], fun g c => c.l "ov" = 0 → ∀ j, j < c.l "i" → g "re" j ≤ c.l "a" ∨ c.l "b" ≤ g "rs" j,
   fun g g' c c' hg hl hid h => by simpa only [hg "re" (by simp), hg "rs" (by simp), hl "a" (by simp), hl "b" (by simp), hl "i" (by simp), hl "ov" (by simp)] using h⟩

def C_pin : Cl :=
  ⟨.pc (fun pc => ((32 ≤ pc ∧ pc ≤ 37) ∨ (63 ≤ pc ∧ pc ≤ 68) ∨ (95 ≤ pc ∧ pc ≤ 100))) (fun _ => inferInstance),
   ["i", "n"], [], fun g c => c.l "i" < c.l "n",
   fun g g' c c' hg hl hid h => by simpa only [hl "i" (by simp), hl "n" (by simp)] using h⟩

def C_ps : Cl :=
  ⟨.pc (fun pc => ((33 ≤ pc ∧ pc ≤ 35) ∨ (64 ≤ pc ∧ pc ≤ 66) ∨ (96 ≤ pc ∧ pc ≤ 98))) (fun _ => inferInstance),
   ["i", "s"], ["rs"], fun g c => c.l "s" = g "rs" (c.l "i"),
   fun g g' c c' hg hl hid h => by simpa only [hg "rs" (by simp), hl "i" (by simp), hl "s" (by simp)] using h⟩

def C_pe : Cl :=
  ⟨.pc (fun pc => ((34 ≤ pc ∧ pc ≤ 35) ∨ (65 ≤ pc ∧ pc ≤ 66) ∨ (97 ≤ pc ∧ pc ≤ 98))) (fun _ => inferInstance),
   ["e", "i"], ["re"], fun g c => c.l "e" = g "re" (c.l "i"),
   fun g g' c c' hg hl hid h => by simpa only [hg "re" (by simp), hl "e" (by simp), hl "i" (by simp)] using h⟩

def C_pov : Cl :=
  ⟨.pc (fun pc => ((36 ≤ pc ∧ pc ≤ 36) ∨ (67 ≤ pc ∧ pc ≤ 67) ∨ (99 ≤ pc ∧ pc ≤ 99))) (fun _ => inferInstance),
   ["ov"], [], fun g c => c.l "ov" ≠ 0,
   fun g g' c c' hg hl hid h => by simpa only [hl "ov" (by simp)] using h⟩

def C_pap1 : Cl :=
  ⟨.pc (fun pc => ((37 ≤ pc ∧ pc ≤ 37) ∨ (68 ≤ pc ∧ pc ≤ 68) ∨ (100 ≤ pc ∧ pc ≤ 100))) (fun _ => inferInstance),
   ["a", "b", "i", "ov"], ["re", "rs"], fun g c => c.l "ov" = 0 → ∀ j, j < c.l "i" + 1 → g "re" j ≤ c.l "a" ∨ c.l "b" ≤ g "rs" j,
   fun g g' c c' hg hl hid h => by simpa only [hg "re" (by simp), hg "rs" (by simp), hl "a" (by simp), hl "b" (by simp), hl "i" (by simp), hl "ov" (by simp)] using h⟩

def C_papn : Cl :=
  ⟨.pc (fun pc => ((39 ≤ pc ∧ pc ≤ 54) ∨ (70 ≤ pc ∧ pc ≤ 85) ∨ (102 ≤ pc ∧ pc ≤ 117))) (fun _ => inferInstance),
   ["a", "b", "n", "ov"], ["re", "rs"], fun g c => c.l "ov" = 0 → ∀ j, j < c.l "n" → g "re" j ≤ c.l "a" ∨ c.l "b" ≤ g "rs" j,
   fun g g' c c' hg hl hid h => by simpa only [hg "re" (by simp), hg "rs" (by simp), hl "a" (by simp), hl "b" (by simp), hl "n" (by simp), hl "ov" (by simp)] using h⟩

def C_pov0 : Cl :=
  ⟨.pc (fun pc => ((42 ≤ pc ∧ pc ≤ 54) ∨ (73 ≤ pc ∧ pc ≤ 85) ∨ (105 ≤ pc ∧ pc ≤ 117))) (fun _ => inferInstance),
   ["ov"], [], fun g c => c.l "ov" = 0,
   fun g g' c c' hg hl hid h => by simpa only [hl "ov" (by simp)] using h⟩

def C_pfull : Cl :=
  ⟨.pc (fun pc => ((45 ≤ pc ∧ pc ≤ 54) ∨ (76 ≤ pc ∧ pc ≤ 85) ∨ (108 ≤ pc ∧ pc ≤ 117))) (fun _ => inferInstance),
   ["n"], [], fun g c => c.l "n" < 32,
   fun g g' c c' hg hl hid h => by simpa only [hl "n" (by simp)] using h⟩

def C_prs : Cl :=
  ⟨.pc (fun pc => ((46 ≤ pc ∧ pc ≤ 54) ∨ (77 ≤ pc ∧ pc ≤ 85) ∨ (109 ≤ pc ∧ pc ≤ 117))) (fun _ => inferInstance),
   ["a", "n"], ["rs"], fun g c => g "rs" (c.l "n") = c.l "a",
   fun g g' c c' hg hl hid h => by simpa only [hg "rs" (by simp), hl "a" (by simp), hl "n" (by simp)] using h⟩

def C_pre : Cl :=
  ⟨.pc (fun pc => ((47 ≤ pc ∧ pc ≤ 54) ∨ (78 ≤ pc ∧ pc ≤ 85) ∨ (110 ≤ pc ∧ pc ≤ 117))) (fun _ => inferInstance),
   ["b", "n"], ["re"], fun g c => g "re" (c.l "n") = c.l "b",
   fun g g' c c' hg hl hid h => by simpa only [hg "re" (by simp), hl "b" (by simp), hl "n" (by simp)] using h⟩

def C_pmx : Cl :=
  ⟨.pc (fun pc => ((51 ≤ pc ∧ pc ≤ 52) ∨ (82 ≤ pc ∧ pc ≤ 83) ∨ (114 ≤ pc ∧ pc ≤ 115))) (fun _ => inferInstance),
   ["mx"], ["maxend"], fun g c => c.l "mx" = g "maxend" 0,
   fun g g' c c' hg hl hid h => by simpa only [hg "maxend" (by simp), hl "mx" (by simp)] using h⟩

def C_pmxlt : Cl :=
  ⟨.pc (fun pc => ((52 ≤ pc ∧ pc ≤ 52) ∨ (83 ≤ pc ∧ pc ≤ 83) ∨ (115 ≤ pc ∧ pc ≤ 115))) (fun _ => inferInstance),
   ["b", "mx"], [], fun g c => c.l "mx" < c.l "b",
   fun g g' c c' hg hl hid h => by simpa only [hl "b" (by simp), hl "mx" (by simp)] using h⟩

def C_pmxb : Cl :=
  ⟨.pc (fun pc => ((53 ≤ pc ∧ pc ≤ 54) ∨ (84 ≤ pc ∧ pc ≤ 85) ∨ (116 ≤ pc ∧ pc ≤ 117))) (fun _ => inferInstance),
   ["b"], ["maxend"], fun g c => c.l "b" ≤ g "maxend" 0,
   fun g g' c c' hg hl hid h => by simpa only [hg "maxend" (by simp), hl "b" (by simp)] using h⟩

def C_n157 : Cl :=
  ⟨.pc (fun pc => pc = 157) (fun _ => inferInstance),
   [], [], fun g c => False,
   fun _ _ _ _ _ _ _ h => h⟩

def C_zb : Cl :=
  ⟨.pc (fun pc => pc ≤ 123) (fun _ => inferInstance),
   [], ["blimit", "bnext"], fun g c => g "blimit" 0 = 0 ∧ g "bnext" 0 = 0,
   fun g g' c c' hg hl hid h => by simpa only [hg "blimit" (by simp), hg "bnext" (by simp)] using h⟩

def C_ke : Cl :=
  ⟨.pc (fun pc => 123 ≤ pc ∧ pc ≤ 153) (fun _ => inferInstance),
   ["ke"], [], fun g c => c.l "ke" % 4096 = 0 ∧ 1048576 ≤ c.l "ke",
   fun g g' c c' hg hl hid h => by simpa only [hl "ke" (by simp)] using h⟩

def C_bok : Cl :=
  ⟨.pc (fun pc => 123 ≤ pc ∧ pc ≤ 189 ∧ pc ≠ 130 ∧ pc ≠ 144) (fun _ => inferInstance),
   [], ["blimit", "bnext", "nreg", "re", "rs"], fun g c => BumpOK (g "rs") (g "re") (g "nreg" 0) (g "bnext" 0) (g "blimit" 0),
   fun g g' c c' hg hl hid h => by simpa only [hg "blimit" (by simp), hg "bnext" (by simp), hg "nreg" (by simp), hg "re" (by simp), hg "rs" (by simp)] using h⟩

def C_bn_ : Cl :=
  ⟨.pc (fun pc => 125 ≤ pc ∧ pc ≤ 148) (fun _ => inferInstance),
   ["n"], ["nreg"], fun g c => c.l "n" = g "nreg" 0,
   fun g g' c c' hg hl hid h => by simpa only [hg "nreg" (by simp), hl "n" (by simp)] using h⟩

def C_bi : Cl :=
  ⟨.pc (fun pc => (126 ≤ pc ∧ pc ≤ 132) ∨ (140 ≤ pc ∧ pc ≤ 146)) (fun _ => inferInstance),
   ["i", "n"], [], fun g c => c.l "i" < c.l "n",
   fun g g' c c' hg hl hid h => by simpa only [hl "i" (by simp), hl "n" (by simp)] using h⟩

def C_bs : Cl :=
  ⟨.pc (fun pc => (127 ≤ pc ∧ pc ≤ 131) ∨ (141 ≤ pc ∧ pc ≤ 145)) (fun _ => inferInstance),
   ["i", "s"], ["rs"], fun g c => c.l "s" = g "rs" (c.l "i"),
   fun g g' c c' hg hl hid h => by simpa only [hg "rs" (by simp), hl "i" (by simp), hl "s" (by simp)] using h⟩

def C_be : Cl :=
  ⟨.pc (fun pc => (128 ≤ pc ∧ pc ≤ 131) ∨ (143 ≤ pc ∧ pc ≤ 145)) (fun _ => inferInstance),
   ["e", "i"], ["re"], fun g c => c.l "e" = g "re" (c.l "i"),
   fun g g' c c' hg hl hid h => by simpa only [hg "re" (by simp), hl "e" (by simp), hl "i" (by simp)] using h⟩

def C_bc : Cl :=
  ⟨.pc (fun pc => 129 ≤ pc ∧ pc ≤ 130) (fun _ => inferInstance),
   ["e", "ke", "s"], [], fun g c => c.l "s" ≤ 1048576 ∧ c.l "ke" ≤ c.l "e",
   fun g g' c c' hg hl hid h => by simpa only [hl "e" (by simp), hl "ke" (by simp), hl "s" (by simp)] using h⟩

def C_b130 : Cl :=
  ⟨.pc (fun pc => pc = 130) (fun _ => inferInstance),
   ["ke"], ["bnext"], fun g c => g "bnext" 0 = c.l "ke",
   fun g g' c c' hg hl hid h => by simpa only [hg "bnext" (by simp), hl "ke" (by simp)] using h⟩

def C_bm1 : Cl :=
  ⟨.pc (fun pc => 136 ≤ pc ∧ pc ≤ 148) (fun _ => inferInstance),
   ["m1"], ["me"], fun g c => c.l "m1" = g "me" 0,
   fun g g' c c' hg hl hid h => by simpa only [hg "me" (by simp), hl "m1" (by simp)] using h⟩

def C_bsm : Cl :=
  ⟨.pc (fun pc => 142 ≤ pc ∧ pc ≤ 144) (fun _ => inferInstance),
   ["m1", "s"], [], fun g c => c.l "s" = c.l "m1",
   fun g g' c c' hg hl hid h => by simpa only [hl "m1" (by simp), hl "s" (by simp)] using h⟩

def C_b144 : Cl :=
  ⟨.pc (fun pc => pc = 144) (fun _ => inferInstance),
   ["m1"], ["bnext"], fun g c => g "bnext" 0 = c.l "m1",
   fun g g' c c' hg hl hid h => by simpa only [hg "bnext" (by simp), hl "m1" (by simp)] using h⟩

def C_bl154 : Cl :=
  ⟨.pc (fun pc => pc = 154) (fun _ => inferInstance),
   ["bl"], ["blimit"], fun g c => c.l "bl" = g "blimit" 0,
   fun g g' c c' hg hl hid h => by simpa only [hg "blimit" (by simp), hl "bl" (by simp)] using h⟩

def C_live : Cl :=
  ⟨.pc (fun pc => 158 ≤ pc ∧ pc ≤ 189) (fun _ => inferInstance),
   [], ["blimit"], fun g c => g "blimit" 0 ≠ 0,
   fun g g' c c' hg hl hid h => by simpa only [hg "blimit" (by simp)] using h⟩

def C_abn : Cl :=
  ⟨.pc (fun pc => (162 ≤ pc ∧ pc ≤ 168) ∨ (194 ≤ pc ∧ pc ≤ 200)) (fun _ => inferInstance),
   ["bn"], ["bnext"], fun g c => c.l "bn" = g "bnext" 0,
   fun g g' c c' hg hl hid h => by simpa only [hg "bnext" (by simp), hl "bn" (by simp)] using h⟩

def C_abl : Cl :=
  ⟨.pc (fun pc => (163 ≤ pc ∧ pc ≤ 168) ∨ (195 ≤ pc ∧ pc ≤ 200)) (fun _ => inferInstance),
   ["bl"], ["blimit"], fun g c => c.l "bl" = g "blimit" 0,
   fun g g' c c' hg hl hid h => by simpa only [hg "blimit" (by simp), hl "bl" (by simp)] using h⟩

def C_aw : Cl :=
  ⟨.pc (fun pc => (165 ≤ pc ∧ pc ≤ 168) ∨ (197 ≤ pc ∧ pc ≤ 200)) (fun _ => inferInstance),
   ["np", "w"], [], fun g c => c.l "w" = c.l "np" * 4096,
   fun g g' c c' hg hl hid h => by simpa only [hl "np" (by simp), hl "w" (by simp)] using h⟩

def C_afit : Cl :=
  ⟨.pc (fun pc => pc = 168 ∨ pc = 200) (fun _ => inferInstance),
   ["bl", "bn", "w"], [], fun g c => c.l "bn" + c.l "w" ≤ c.l "bl",
   fun g g' c c' hg hl hid h => by simpa only [hl "bl" (by simp), hl "bn" (by simp), hl "w" (by simp)] using h⟩

def C_fz : Cl :=
  ⟨.pc (fun pc => pc ≤ 176) (fun _ => inferInstance),
   [], ["freed"], fun g c => ∀ q, g "freed" q = 0,
   fun g g' c c' hg hl hid h => by simpa only [hg "freed" (by simp)] using h⟩

def C_ri0 : Cl :=
  ⟨.pc (fun pc => 175 ≤ pc ∧ pc ≤ 176) (fun _ => inferInstance),
   ["i"], [], fun g c => c.l "i" = 0,
   fun g g' c c' hg hl hid h => by simpa only [hl "i" (by simp)] using h⟩

def C_rn : Cl :=
  ⟨.pc (fun pc => 176 ≤ pc ∧ pc ≤ 189) (fun _ => inferInstance),
   ["n"], ["nreg"], fun g c => c.l "n" = g "nreg" 0,
   fun g g' c c' hg hl hid h => by simpa only [hg "nreg" (by simp), hl "n" (by simp)] using h⟩

def C_rbn : Cl :=
  ⟨.pc (fun pc => 177 ≤ pc ∧ pc ≤ 189) (fun _ => inferInstance),
   ["bn"], ["bnext"], fun g c => c.l "bn" = g "bnext" 0,
   fun g g' c c' hg hl hid h => by simpa only [hg "bnext" (by simp), hl "bn" (by simp)] using h⟩

def C_rile : Cl :=
  ⟨.pc (fun pc => pc = 177 ∨ pc = 188) (fun _ => inferInstance),
   ["i", "n"], [], fun g c => c.l "i" ≤ c.l "n",
   fun g g' c c' hg hl hid h => by simpa only [hl "i" (by simp), hl "n" (by simp)] using h⟩

def C_rilt : Cl :=
  ⟨.pc (fun pc => 178 ≤ pc ∧ pc ≤ 187) (fun _ => inferInstance),
   ["i", "n"], [], fun g c => c.l "i" < c.l "n",
   fun g g' c c' hg hl hid h => by simpa only [hl "i" (by simp), hl "n" (by simp)] using h⟩

def C_rfr : Cl :=
  ⟨.pc (fun pc => (177 ≤ pc ∧ pc ≤ 179) ∨ pc = 188) (fun _ => inferInstance),
   ["bn", "i"], ["freed", "re", "rs"], fun g c => Fr (g "freed") (c.l "bn") (Rj (g "rs") (g "re") (c.l "i")),
   fun g g' c c' hg hl hid h => by simpa only [hg "freed" (by simp), hg "re" (by simp), hg "rs" (by simp), hl "bn" (by simp), hl "i" (by simp)] using h⟩

def C_rp179 : Cl :=
  ⟨.pc (fun pc => pc = 179) (fun _ => inferInstance),
   ["i", "p"], ["rs"], fun g c => c.l "p" = g "rs" (c.l "i"),
   fun g g' c c' hg hl hid h => by simpa only [hg "rs" (by simp), hl "i" (by simp), hl "p" (by simp)] using h⟩

def C_re_ : Cl :=
  ⟨.pc (fun pc => 180 ≤ pc ∧ pc ≤ 186) (fun _ => inferInstance),
   ["e", "i"], ["re"], fun g c => c.l "e" = g "re" (c.l "i"),
   fun g g' c c' hg hl hid h => by simpa only [hg "re" (by simp), hl "e" (by simp), hl "i" (by simp)] using h⟩

def C_rp : Cl :=
  ⟨.pc (fun pc => 180 ≤ pc ∧ pc ≤ 186) (fun _ => inferInstance),
   ["i", "p"], ["rs"], fun g c => c.l "p" % 4096 = 0 ∧ g "rs" (c.l "i") ≤ c.l "p",
   fun g g' c c' hg hl hid h => by simpa only [hg "rs" (by simp), hl "i" (by simp), hl "p" (by simp)] using h⟩

def C_rple : Cl :=
  ⟨.pc (fun pc => pc = 180 ∨ pc = 186) (fun _ => inferInstance),
   ["e", "p"], [], fun g c => c.l "p" ≤ c.l "e",
   fun g g' c c' hg hl hid h => by simpa only [hl "e" (by simp), hl "p" (by simp)] using h⟩

def C_rplt : Cl :=
  ⟨.pc (fun pc => 181 ≤ pc ∧ pc ≤ 185) (fun _ => inferInstance),
   ["e", "p"], [], fun g c => c.l "p" < c.l "e",
   fun g g' c c' hg hl hid h => by simpa only [hl "e" (by simp), hl "p" (by simp)] using h⟩

def C_rcond : Cl :=
  ⟨.pc (fun pc => pc = 182) (fun _ => inferInstance),
   ["bn", "p"], [], fun g c => c.l "p" < 1048576 ∨ c.l "bn" ≤ c.l "p",
   fun g g' c c' hg hl hid h => by simpa only [hl "bn" (by simp), hl "p" (by simp)] using h⟩

def C_rfrp : Cl :=
  ⟨.pc (fun pc => (180 ≤ pc ∧ pc ≤ 182) ∨ pc = 186) (fun _ => inferInstance),
   ["bn", "i", "p"], ["freed", "re", "rs"], fun g c => Fr (g "freed") (c.l "bn") (fun q => Rj (g "rs") (g "re") (c.l "i") q ∨ (g "rs" (c.l "i") ≤ q ∧ q < c.l "p")),
   fun g g' c c' hg hl hid h => by simpa only [hg "freed" (by simp), hg "re" (by simp), hg "rs" (by simp), hl "bn" (by simp), hl "i" (by simp), hl "p" (by simp)] using h⟩

def C_rfrq : Cl :=
  ⟨.pc (fun pc => 183 ≤ pc ∧ pc ≤ 185) (fun _ => inferInstance),
   ["bn", "i", "p"], ["freed", "re", "rs"], fun g c => Fr (g "freed") (c.l "bn") (fun q => Rj (g "rs") (g "re") (c.l "i") q ∨ (g "rs" (c.l "i") ≤ q ∧ q < c.l "p" + 4096)),
   fun g g' c c' hg hl hid h => by simpa only [hg "freed" (by simp), hg "re" (by simp), hg "rs" (by simp), hl "bn" (by simp), hl "i" (by simp), hl "p" (by simp)] using h⟩

def C_rfr1 : Cl :=
  ⟨.pc (fun pc => pc = 187) (fun _ => inferInstance),
   ["bn", "i"], ["freed", "re", "rs"], fun g c => Fr (g "freed") (c.l "bn") (Rj (g "rs") (g "re") (c.l "i" + 1)),
   fun g g' c c' hg hl hid h => by simpa only [hg "freed" (by simp), hg "re" (by simp), hg "rs" (by simp), hl "bn" (by simp), hl "i" (by simp)] using h⟩

def C_rfrn : Cl :=
  ⟨.pc (fun pc => pc = 189) (fun _ => inferInstance),
   ["bn", "n"], ["freed", "re", "rs"], fun g c => Fr (g "freed") (c.l "bn") (Rj (g "rs") (g "re") (c.l "n")),
   fun g g' c c' hg hl hid h => by simpa only [hg "freed" (by simp), hg "re" (by simp), hg "rs" (by simp), hl "bn" (by simp), hl "n" (by simp)] using h⟩

def C_closed : Cl :=
  ⟨.pc (fun pc => 190 ≤ pc) (fun _ => inferInstance),
   [], ["blimit", "bnext", "freed", "nreg", "re", "rs"], fun g c => g "blimit" 0 = g "bnext" 0 ∧ Fr (g "freed") (g "bnext" 0) (Rj (g "rs") (g "re") (g "nreg" 0)),
   fun g g' c c' hg hl hid h => by simpa only [hg "blimit" (by simp), hg "bnext" (by simp), hg "freed" (by simp), hg "nreg" (by simp), hg "re" (by simp), hg "rs" (by simp)] using h⟩

def bCl : List Cl :=
  [C_regs, C_n0, C_alms, C_alme, C_r3, C_r6, C_r13, C_alst, C_r15, C_alen, C_lost, C_hien, C_m0, C_m1, C_cut, C_whole, C_a1, C_b1, C_a2, C_b2, C_a3, C_b3, C_plt, C_pn, C_pi0, C_pil, C_pap, C_pin, C_ps, C_pe, C_pov, C_pap1, C_papn, C_pov0, C_pfull, C_prs, C_pre, C_pmx, C_pmxlt, C_pmxb, C_n157, C_zb, C_ke, C_bok, C_bn_, C_bi, C_bs, C_be, C_bc, C_b130, C_bm1, C_bsm, C_b144, C_bl154, C_live, C_abn, C_abl, C_aw, C_afit, C_fz, C_ri0, C_rn, C_rbn, C_rile, C_rilt, C_rfr, C_rp179, C_re_, C_rp, C_rple, C_rplt, C_rcond, C_rfrp, C_rfrq, C_rfr1, C_rfrn, C_closed]

theorem ob_regs (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 0 = (True → Regs (g "rs") (g "re") (g "maxend" 0) (g "ms" 0) (g "me" 0) (g "nreg" 0)) := rfl

theorem ob_n0 (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 1 = (pc ≤ 6 → g "nreg" 0 = 0) := rfl

theorem ob_alms (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 2 = (4 ≤ pc → g "ms" 0 % 4096 = 0) := rfl

theorem ob_alme (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 3 = (7 ≤ pc → g "me" 0 % 4096 = 0) := rfl

theorem ob_r3 (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 4 = (pc = 3 → l "r" = l "s" % 4096) := rfl

theorem ob_r6 (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 5 = (pc = 6 → l "r" = l "e" % 4096) := rfl

theorem ob_r13 (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 6 = (pc = 13 → l "r" = l "st" % 4096) := rfl

theorem ob_alst (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 7 = (14 ≤ pc ∧ pc ≤ 118 → l "st" % 4096 = 0) := rfl

theorem ob_r15 (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 8 = (pc = 15 → l "r" = l "en" % 4096) := rfl

theorem ob_alen (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 9 = (16 ≤ pc ∧ pc ≤ 118 → l "en" % 4096 = 0) := rfl

theorem ob_lost (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 10 = (18 ≤ pc ∧ pc ≤ 118 → 1048576 ≤ l "st") := rfl

theorem ob_hien (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 11 = (21 ≤ pc ∧ pc ≤ 118 → l "en" ≤ 549755813888) := rfl

theorem ob_m0 (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 12 = (23 ≤ pc ∧ pc ≤ 118 → l "m0" = g "ms" 0) := rfl

theorem ob_m1 (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 13 = (24 ≤ pc ∧ pc ≤ 118 → l "m1" = g "me" 0) := rfl

theorem ob_cut (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 14 = (25 ≤ pc ∧ pc ≤ 87 → l "m0" < l "m1" ∧ l "st" < l "m1" ∧ l "m0" < l "en") := rfl

theorem ob_whole (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 15 = (88 ≤ pc ∧ pc ≤ 118 → ¬(l "m0" < l "m1" ∧ l "st" < l "m1" ∧ l "m0" < l "en")) := rfl

theorem ob_a1 (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 16 = (26 ≤ pc ∧ pc ≤ 55 → l "a" = l "st") := rfl

theorem ob_b1 (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 17 = (27 ≤ pc ∧ pc ≤ 55 → l "b" = l "m0") := rfl

theorem ob_a2 (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 18 = (57 ≤ pc ∧ pc ≤ 86 → l "a" = l "m1") := rfl

theorem ob_b2 (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 19 = (58 ≤ pc ∧ pc ≤ 86 → l "b" = l "en") := rfl

theorem ob_a3 (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 20 = (89 ≤ pc ∧ pc ≤ 118 → l "a" = l "st") := rfl

theorem ob_b3 (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 21 = (90 ≤ pc ∧ pc ≤ 118 → l "b" = l "en") := rfl

theorem ob_plt (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 22 = (((28 ≤ pc ∧ pc ≤ 54) ∨ (59 ≤ pc ∧ pc ≤ 85) ∨ (91 ≤ pc ∧ pc ≤ 117)) → l "a" < l "b") := rfl

theorem ob_pn (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 23 = (((31 ≤ pc ∧ pc ≤ 54) ∨ (62 ≤ pc ∧ pc ≤ 85) ∨ (94 ≤ pc ∧ pc ≤ 117)) → l "n" = g "nreg" 0) := rfl

theorem ob_pi0 (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 24 = (((30 ≤ pc ∧ pc ≤ 30) ∨ (61 ≤ pc ∧ pc ≤ 61) ∨ (93 ≤ pc ∧ pc ≤ 93)) → l "i" = 0) := rfl

theorem ob_pil (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 25 = (((31 ≤ pc ∧ pc ≤ 38) ∨ (62 ≤ pc ∧ pc ≤ 69) ∨ (94 ≤ pc ∧ pc ≤ 101)) → l "i" ≤ l "n") := rfl

theorem ob_pap (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 26 = ((((31 ≤ pc ∧ pc ≤ 35) ∨ (62 ≤ pc ∧ pc ≤ 66) ∨ (94 ≤ pc ∧ pc ≤ 98)) ∨ ((38 ≤ pc ∧ pc ≤ 38) ∨ (69 ≤ pc ∧ pc ≤ 69) ∨ (101 ≤ pc ∧ pc ≤ 101))) → l "ov" = 0 → ∀ j, j < l "i" → g "re" j ≤ l "a" ∨ l "b" ≤ g "rs" j) := rfl

theorem ob_pin (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 27 = (((32 ≤ pc ∧ pc ≤ 37) ∨ (63 ≤ pc ∧ pc ≤ 68) ∨ (95 ≤ pc ∧ pc ≤ 100)) → l "i" < l "n") := rfl

theorem ob_ps (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 28 = (((33 ≤ pc ∧ pc ≤ 35) ∨ (64 ≤ pc ∧ pc ≤ 66) ∨ (96 ≤ pc ∧ pc ≤ 98)) → l "s" = g "rs" (l "i")) := rfl

theorem ob_pe (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 29 = (((34 ≤ pc ∧ pc ≤ 35) ∨ (65 ≤ pc ∧ pc ≤ 66) ∨ (97 ≤ pc ∧ pc ≤ 98)) → l "e" = g "re" (l "i")) := rfl

theorem ob_pov (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 30 = (((36 ≤ pc ∧ pc ≤ 36) ∨ (67 ≤ pc ∧ pc ≤ 67) ∨ (99 ≤ pc ∧ pc ≤ 99)) → l "ov" ≠ 0) := rfl

theorem ob_pap1 (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 31 = (((37 ≤ pc ∧ pc ≤ 37) ∨ (68 ≤ pc ∧ pc ≤ 68) ∨ (100 ≤ pc ∧ pc ≤ 100)) → l "ov" = 0 → ∀ j, j < l "i" + 1 → g "re" j ≤ l "a" ∨ l "b" ≤ g "rs" j) := rfl

theorem ob_papn (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 32 = (((39 ≤ pc ∧ pc ≤ 54) ∨ (70 ≤ pc ∧ pc ≤ 85) ∨ (102 ≤ pc ∧ pc ≤ 117)) → l "ov" = 0 → ∀ j, j < l "n" → g "re" j ≤ l "a" ∨ l "b" ≤ g "rs" j) := rfl

theorem ob_pov0 (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 33 = (((42 ≤ pc ∧ pc ≤ 54) ∨ (73 ≤ pc ∧ pc ≤ 85) ∨ (105 ≤ pc ∧ pc ≤ 117)) → l "ov" = 0) := rfl

theorem ob_pfull (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 34 = (((45 ≤ pc ∧ pc ≤ 54) ∨ (76 ≤ pc ∧ pc ≤ 85) ∨ (108 ≤ pc ∧ pc ≤ 117)) → l "n" < 32) := rfl

theorem ob_prs (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 35 = (((46 ≤ pc ∧ pc ≤ 54) ∨ (77 ≤ pc ∧ pc ≤ 85) ∨ (109 ≤ pc ∧ pc ≤ 117)) → g "rs" (l "n") = l "a") := rfl

theorem ob_pre (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 36 = (((47 ≤ pc ∧ pc ≤ 54) ∨ (78 ≤ pc ∧ pc ≤ 85) ∨ (110 ≤ pc ∧ pc ≤ 117)) → g "re" (l "n") = l "b") := rfl

theorem ob_pmx (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 37 = (((51 ≤ pc ∧ pc ≤ 52) ∨ (82 ≤ pc ∧ pc ≤ 83) ∨ (114 ≤ pc ∧ pc ≤ 115)) → l "mx" = g "maxend" 0) := rfl

theorem ob_pmxlt (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 38 = (((52 ≤ pc ∧ pc ≤ 52) ∨ (83 ≤ pc ∧ pc ≤ 83) ∨ (115 ≤ pc ∧ pc ≤ 115)) → l "mx" < l "b") := rfl

theorem ob_pmxb (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 39 = (((53 ≤ pc ∧ pc ≤ 54) ∨ (84 ≤ pc ∧ pc ≤ 85) ∨ (116 ≤ pc ∧ pc ≤ 117)) → l "b" ≤ g "maxend" 0) := rfl

theorem ob_n157 (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 40 = (pc = 157 → False) := rfl

theorem ob_zb (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 41 = (pc ≤ 123 → g "blimit" 0 = 0 ∧ g "bnext" 0 = 0) := rfl

theorem ob_ke (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 42 = (123 ≤ pc ∧ pc ≤ 153 → l "ke" % 4096 = 0 ∧ 1048576 ≤ l "ke") := rfl

theorem ob_bok (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 43 = (123 ≤ pc ∧ pc ≤ 189 ∧ pc ≠ 130 ∧ pc ≠ 144 → BumpOK (g "rs") (g "re") (g "nreg" 0) (g "bnext" 0) (g "blimit" 0)) := rfl

theorem ob_bn_ (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 44 = (125 ≤ pc ∧ pc ≤ 148 → l "n" = g "nreg" 0) := rfl

theorem ob_bi (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 45 = ((126 ≤ pc ∧ pc ≤ 132) ∨ (140 ≤ pc ∧ pc ≤ 146) → l "i" < l "n") := rfl

theorem ob_bs (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 46 = ((127 ≤ pc ∧ pc ≤ 131) ∨ (141 ≤ pc ∧ pc ≤ 145) → l "s" = g "rs" (l "i")) := rfl

theorem ob_be (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 47 = ((128 ≤ pc ∧ pc ≤ 131) ∨ (143 ≤ pc ∧ pc ≤ 145) → l "e" = g "re" (l "i")) := rfl

theorem ob_bc (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 48 = (129 ≤ pc ∧ pc ≤ 130 → l "s" ≤ 1048576 ∧ l "ke" ≤ l "e") := rfl

theorem ob_b130 (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 49 = (pc = 130 → g "bnext" 0 = l "ke") := rfl

theorem ob_bm1 (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 50 = (136 ≤ pc ∧ pc ≤ 148 → l "m1" = g "me" 0) := rfl

theorem ob_bsm (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 51 = (142 ≤ pc ∧ pc ≤ 144 → l "s" = l "m1") := rfl

theorem ob_b144 (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 52 = (pc = 144 → g "bnext" 0 = l "m1") := rfl

theorem ob_bl154 (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 53 = (pc = 154 → l "bl" = g "blimit" 0) := rfl

theorem ob_live (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 54 = (158 ≤ pc ∧ pc ≤ 189 → g "blimit" 0 ≠ 0) := rfl

theorem ob_abn (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 55 = ((162 ≤ pc ∧ pc ≤ 168) ∨ (194 ≤ pc ∧ pc ≤ 200) → l "bn" = g "bnext" 0) := rfl

theorem ob_abl (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 56 = ((163 ≤ pc ∧ pc ≤ 168) ∨ (195 ≤ pc ∧ pc ≤ 200) → l "bl" = g "blimit" 0) := rfl

theorem ob_aw (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 57 = ((165 ≤ pc ∧ pc ≤ 168) ∨ (197 ≤ pc ∧ pc ≤ 200) → l "w" = l "np" * 4096) := rfl

theorem ob_afit (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 58 = (pc = 168 ∨ pc = 200 → l "bn" + l "w" ≤ l "bl") := rfl

theorem ob_fz (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 59 = (pc ≤ 176 → ∀ q, g "freed" q = 0) := rfl

theorem ob_ri0 (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 60 = (175 ≤ pc ∧ pc ≤ 176 → l "i" = 0) := rfl

theorem ob_rn (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 61 = (176 ≤ pc ∧ pc ≤ 189 → l "n" = g "nreg" 0) := rfl

theorem ob_rbn (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 62 = (177 ≤ pc ∧ pc ≤ 189 → l "bn" = g "bnext" 0) := rfl

theorem ob_rile (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 63 = (pc = 177 ∨ pc = 188 → l "i" ≤ l "n") := rfl

theorem ob_rilt (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 64 = (178 ≤ pc ∧ pc ≤ 187 → l "i" < l "n") := rfl

theorem ob_rfr (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 65 = ((177 ≤ pc ∧ pc ≤ 179) ∨ pc = 188 → Fr (g "freed") (l "bn") (Rj (g "rs") (g "re") (l "i"))) := rfl

theorem ob_rp179 (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 66 = (pc = 179 → l "p" = g "rs" (l "i")) := rfl

theorem ob_re_ (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 67 = (180 ≤ pc ∧ pc ≤ 186 → l "e" = g "re" (l "i")) := rfl

theorem ob_rp (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 68 = (180 ≤ pc ∧ pc ≤ 186 → l "p" % 4096 = 0 ∧ g "rs" (l "i") ≤ l "p") := rfl

theorem ob_rple (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 69 = (pc = 180 ∨ pc = 186 → l "p" ≤ l "e") := rfl

theorem ob_rplt (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 70 = (181 ≤ pc ∧ pc ≤ 185 → l "p" < l "e") := rfl

theorem ob_rcond (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 71 = (pc = 182 → l "p" < 1048576 ∨ l "bn" ≤ l "p") := rfl

theorem ob_rfrp (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 72 = ((180 ≤ pc ∧ pc ≤ 182) ∨ pc = 186 → Fr (g "freed") (l "bn") (fun q => Rj (g "rs") (g "re") (l "i") q ∨ (g "rs" (l "i") ≤ q ∧ q < l "p"))) := rfl

theorem ob_rfrq (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 73 = (183 ≤ pc ∧ pc ≤ 185 → Fr (g "freed") (l "bn") (fun q => Rj (g "rs") (g "re") (l "i") q ∨ (g "rs" (l "i") ≤ q ∧ q < l "p" + 4096))) := rfl

theorem ob_rfr1 (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 74 = (pc = 187 → Fr (g "freed") (l "bn") (Rj (g "rs") (g "re") (l "i" + 1))) := rfl

theorem ob_rfrn (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 75 = (pc = 189 → Fr (g "freed") (l "bn") (Rj (g "rs") (g "re") (l "n"))) := rfl

theorem ob_closed (g : Store) (pc : Nat) (l : String → Nat) :
    OblAt g ⟨pc, 0, l⟩ bCl 76 = (190 ≤ pc → g "blimit" 0 = g "bnext" 0 ∧ Fr (g "freed") (g "bnext" 0) (Rj (g "rs") (g "re") (g "nreg" 0))) := rfl

theorem I.all {pc : Nat} {l : String → Nat} {g : Store} (h : I pc l g) :
    AllCl g ⟨pc, 0, l⟩ bCl :=
  ⟨fun _ => h.regs, h.n0, h.alms, h.alme, h.r3, h.r6, h.r13, h.alst, h.r15, h.alen, h.lost, h.hien, h.m0, h.m1, h.cut, h.whole, h.a1, h.b1, h.a2, h.b2, h.a3, h.b3, h.plt, h.pn, h.pi0, h.pil, h.pap, h.pin, h.ps, h.pe, h.pov, h.pap1, h.papn, h.pov0, h.pfull, h.prs, h.pre, h.pmx, h.pmxlt, h.pmxb, h.n157, h.zb, h.ke, h.bok, h.bn_, h.bi, h.bs, h.be, h.bc, h.b130, h.bm1, h.bsm, h.b144, h.bl154, h.live, h.abn, h.abl, h.aw, h.afit, h.fz, h.ri0, h.rn, h.rbn, h.rile, h.rilt, h.rfr, h.rp179, h.re_, h.rp, h.rple, h.rplt, h.rcond, h.rfrp, h.rfrq, h.rfr1, h.rfrn, h.closed, trivial⟩

theorem I.of_all {pc : Nat} {l : String → Nat} {g : Store}
    (h : AllCl g ⟨pc, 0, l⟩ bCl) : I pc l g := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37, a38, a39, a40, a41, a42, a43, a44, a45, a46, a47, a48, a49, a50, a51, a52, a53, a54, a55, a56, a57, a58, a59, a60, a61, a62, a63, a64, a65, a66, a67, a68, a69, a70, a71, a72, a73, a74, a75, a76, _⟩ := h
  exact ⟨a0 trivial, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37, a38, a39, a40, a41, a42, a43, a44, a45, a46, a47, a48, a49, a50, a51, a52, a53, a54, a55, a56, a57, a58, a59, a60, a61, a62, a63, a64, a65, a66, a67, a68, a69, a70, a71, a72, a73, a74, a75, a76⟩

/-- The clauses carried: after a step from `p` to `q` that assigns
at most `x` and stores to at most `w`, the clauses the check
passes hold as they did; the excepted ones are the goals. -/
theorem I.carry {p q : Nat} {l l' : String → Nat} {g g' : Store}
    {x w : Option String} {ex : List Nat}
    (hk : carryOK p q x w ex 0 bCl = true) (h : I p l g)
    (hg : ∀ u, w ≠ some u → g' u = g u) (hl : ∀ y, x ≠ some y → l' y = l y)
    (hex : Obls g' ⟨q, 0, l'⟩ bCl ex) : I q l' g' :=
  I.of_all (AllCl.carry ex bCl h.all rfl rfl hg hl rfl hk hex)

-- END boot_alloc_regen.py: data


theorem eval_tt (c : Cpu) : Cond.eval c .tt = true := rfl

/-- The step at the pc `hp` names: the instruction looked up and run,
its expressions not yet evaluated (a branch is split first, so that
its test becomes a proposition before `Expr.eval` is unfolded under
a `Decidable` instance). -/
macro "bexec1 " hp:ident : tactic =>
  `(tactic| (simp only [Inv, step, $hp:ident, execInstr, upd_same, eval_tt, ↓reduceIte,
      at_0, at_1, at_2, at_3, at_4, at_5, at_6, at_7, at_8, at_9, at_10, at_11, at_12, at_13, at_14, at_15, at_16, at_17, at_18, at_19, at_20, at_21, at_22, at_23, at_24, at_25, at_26, at_27, at_28, at_29, at_30, at_31, at_32, at_33, at_34, at_35, at_36, at_37, at_38, at_39, at_40, at_41, at_42, at_43, at_44, at_45, at_46, at_47, at_48, at_49, at_50, at_51, at_52, at_53, at_54, at_55, at_56, at_57, at_58, at_59, at_60, at_61, at_62, at_63, at_64, at_65, at_66, at_67, at_68, at_69, at_70, at_71, at_72, at_73, at_74, at_75, at_76, at_77, at_78, at_79, at_80, at_81, at_82, at_83, at_84, at_85, at_86, at_87, at_88, at_89, at_90, at_91, at_92, at_93, at_94, at_95, at_96, at_97, at_98, at_99, at_100, at_101, at_102, at_103, at_104, at_105, at_106, at_107, at_108, at_109, at_110, at_111, at_112, at_113, at_114, at_115, at_116, at_117, at_118, at_119, at_120, at_121, at_122, at_123, at_124, at_125, at_126, at_127, at_128, at_129, at_130, at_131, at_132, at_133, at_134, at_135, at_136, at_137, at_138, at_139, at_140, at_141, at_142, at_143, at_144, at_145, at_146, at_147, at_148, at_149, at_150, at_151, at_152, at_153, at_154, at_155, at_156, at_157, at_158, at_159, at_160, at_161, at_162, at_163, at_164, at_165, at_166, at_167, at_168, at_169, at_170, at_171, at_172, at_173, at_174, at_175, at_176, at_177, at_178, at_179, at_180, at_181, at_182, at_183, at_184, at_185, at_186, at_187, at_188, at_189, at_190, at_191, at_192, at_193, at_194, at_195, at_196, at_197, at_198, at_199, at_200, at_201, at_202, at_203]))

/-- The expressions of the goal, evaluated. -/
macro "bexec2" : tactic =>
  `(tactic| (try simp only [Expr.eval, Ref.eval_scalar, Ref.scalar_name, Ref.eval_at, Ref.at_name,
      F, FM, LOW, LIM, KL, MAXR]))

set_option hygiene false in
/-- A branch's test `hc`, as a proposition over the locals. -/
macro "btest" : tactic =>
  `(tactic| (
      (try simp only [Cond.eval, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        beq_iff_eq, bne_iff_ne] at hc)
      (try simp only [Expr.eval, F, FM, LOW, LIM, KL, MAXR] at hc)))

set_option hygiene false in
/-- A clause the step excepts, at the new pc: out of force there,
left as it was, or arithmetic from the clauses in force (`hc` the
old clause of the same name, where it was in force). -/
macro "bclose " hc:ident : tactic =>
  `(tactic| first
      | (intro hh; omega)
      | (intro _; simpa [upd_apply, set_name_ne] using $hc:ident)
      | (simpa [upd_apply, set_name_ne] using $hc:ident)
      | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
      | (intro _; simp [upd_apply, set_name_ne]; done))

/-- A branch, both ways. -/
theorem I_ite {b : Bool} {p q : Nat} {l : String → Nat} {g : Store} (h1 : b = true → I p l g)
    (h2 : ¬ b = true → I q l g) : I (if b = true then p else q) l g := by
  by_cases h : b = true
  · simp only [h, ↓reduceIte]; exact h1 h
  · simp only [h, ↓reduceIte]; exact h2 h

-- BEGIN boot_alloc_regen.py: windows
set_option maxHeartbeats 8000000 in
theorem w1 (s : Sys 1) (v : Nat) (h : Inv s) (hlo : 0 ≤ (s.cpu 0).pc) (hhi : (s.cpu 0).pc < 12) :
    Inv (step prog s 0 v) := by
  unfold Inv at h
  pc_cases (s.cpu 0).pc : 0 .. 12 with hp
  · omega
  · have h' : I 0 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 0
    bexec1 hp
    bexec2
    refine I.carry (p := 0) (q := 1) (x := (some "s")) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 1 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 1
    bexec1 hp
    bexec2
    refine I.carry (p := 1) (q := 2) (x := (some "e")) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 2 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 2
    have hregs := h'.regs
    have hn0 := h'.n0 (by decide)
    have hzb := h'.zb (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 2) (q := 3) (x := (some "r")) (w := none) (ex := [4]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
    · rw [ob_r3]
      bclose hr3
  · have h' : I 3 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 3
    have hregs := h'.regs
    have hn0 := h'.n0 (by decide)
    have hr3 := h'.r3 (by decide)
    have hzb := h'.zb (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 3) (q := 4) (x := none) (w := (some "ms")) (ex := [0, 2]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, ?_, trivial⟩
    · rw [ob_regs]
      intro _
      simp [set_name_ne]; rw [hn0]; exact Regs.zero
    · rw [ob_alms]
      bclose halms
  · have h' : I 4 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 4
    bexec1 hp
    bexec2
    refine I.carry (p := 4) (q := 5) (x := (some "e")) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 5 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 5
    have hregs := h'.regs
    have hn0 := h'.n0 (by decide)
    have halms := h'.alms (by decide)
    have hzb := h'.zb (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 5) (q := 6) (x := (some "r")) (w := none) (ex := [5]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
    · rw [ob_r6]
      bclose hr6
  · have h' : I 6 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 6
    have hregs := h'.regs
    have hn0 := h'.n0 (by decide)
    have halms := h'.alms (by decide)
    have hr6 := h'.r6 (by decide)
    have hzb := h'.zb (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 6) (q := 7) (x := none) (w := (some "me")) (ex := [0, 3]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, ?_, trivial⟩
    · rw [ob_regs]
      intro _
      simp [set_name_ne]; rw [hn0]; exact Regs.zero
    · rw [ob_alme]
      bclose halme
  · have h' : I 7 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 7
    bexec1 hp
    bexec2
    refine I.carry (p := 7) (q := 8) (x := (some "go")) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 8 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 8
    bexec1 hp
    refine I_ite ?_ ?_ <;> intro hc <;> btest <;> bexec2
    · refine I.carry (p := 8) (q := 9) (x := none) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
    · refine I.carry (p := 8) (q := 121) (x := none) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 9 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 9
    bexec1 hp
    bexec2
    refine I.carry (p := 9) (q := 10) (x := (some "st")) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 10 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 10
    bexec1 hp
    bexec2
    refine I.carry (p := 10) (q := 11) (x := (some "en")) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 11 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 11
    bexec1 hp
    bexec2
    refine I.carry (p := 11) (q := 12) (x := (some "st")) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · omega

set_option maxHeartbeats 8000000 in
theorem w2 (s : Sys 1) (v : Nat) (h : Inv s) (hlo : 12 ≤ (s.cpu 0).pc) (hhi : (s.cpu 0).pc < 24) :
    Inv (step prog s 0 v) := by
  unfold Inv at h
  pc_cases (s.cpu 0).pc : 12 .. 24 with hp
  · omega
  · have h' : I 12 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 12
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have hzb := h'.zb (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 12) (q := 13) (x := (some "r")) (w := none) (ex := [6]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
    · rw [ob_r13]
      bclose hr13
  · have h' : I 13 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 13
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have hr13 := h'.r13 (by decide)
    have hzb := h'.zb (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 13) (q := 14) (x := (some "st")) (w := none) (ex := [7]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
    · rw [ob_alst]
      bclose halst
  · have h' : I 14 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 14
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have halst := h'.alst (by decide)
    have hzb := h'.zb (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 14) (q := 15) (x := (some "r")) (w := none) (ex := [8]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
    · rw [ob_r15]
      bclose hr15
  · have h' : I 15 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 15
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have halst := h'.alst (by decide)
    have hr15 := h'.r15 (by decide)
    have hzb := h'.zb (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 15) (q := 16) (x := (some "en")) (w := none) (ex := [9]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
    · rw [ob_alen]
      bclose halen
  · have h' : I 16 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 16
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have halst := h'.alst (by decide)
    have halen := h'.alen (by decide)
    have hzb := h'.zb (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    refine I_ite ?_ ?_ <;> intro hc <;> btest <;> bexec2
    · refine I.carry (p := 16) (q := 17) (x := none) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
    · refine I.carry (p := 16) (q := 19) (x := none) (w := none) (ex := [10]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
      · rw [ob_lost]
        bclose hlost
  · have h' : I 17 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 17
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have halst := h'.alst (by decide)
    have halen := h'.alen (by decide)
    have hzb := h'.zb (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 17) (q := 18) (x := (some "st")) (w := none) (ex := [7, 10]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, ?_, trivial⟩
    · rw [ob_alst]
      bclose halst
    · rw [ob_lost]
      bclose hlost
  · have h' : I 18 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 18
    bexec1 hp
    bexec2
    refine I.carry (p := 18) (q := 19) (x := none) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 19 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 19
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have halst := h'.alst (by decide)
    have halen := h'.alen (by decide)
    have hlost := h'.lost (by decide)
    have hzb := h'.zb (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    refine I_ite ?_ ?_ <;> intro hc <;> btest <;> bexec2
    · refine I.carry (p := 19) (q := 20) (x := none) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
    · refine I.carry (p := 19) (q := 22) (x := none) (w := none) (ex := [11]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
      · rw [ob_hien]
        bclose hhien
  · have h' : I 20 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 20
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have halst := h'.alst (by decide)
    have halen := h'.alen (by decide)
    have hlost := h'.lost (by decide)
    have hzb := h'.zb (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 20) (q := 21) (x := (some "en")) (w := none) (ex := [9, 11]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, ?_, trivial⟩
    · rw [ob_alen]
      bclose halen
    · rw [ob_hien]
      bclose hhien
  · have h' : I 21 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 21
    bexec1 hp
    bexec2
    refine I.carry (p := 21) (q := 22) (x := none) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 22 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 22
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have halst := h'.alst (by decide)
    have halen := h'.alen (by decide)
    have hlost := h'.lost (by decide)
    have hhien := h'.hien (by decide)
    have hzb := h'.zb (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 22) (q := 23) (x := (some "m0")) (w := none) (ex := [12]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
    · rw [ob_m0]
      bclose hm0
  · have h' : I 23 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 23
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have halst := h'.alst (by decide)
    have halen := h'.alen (by decide)
    have hlost := h'.lost (by decide)
    have hhien := h'.hien (by decide)
    have hm0 := h'.m0 (by decide)
    have hzb := h'.zb (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 23) (q := 24) (x := (some "m1")) (w := none) (ex := [13]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
    · rw [ob_m1]
      bclose hm1
  · omega

set_option maxHeartbeats 8000000 in
theorem w3 (s : Sys 1) (v : Nat) (h : Inv s) (hlo : 24 ≤ (s.cpu 0).pc) (hhi : (s.cpu 0).pc < 36) :
    Inv (step prog s 0 v) := by
  unfold Inv at h
  pc_cases (s.cpu 0).pc : 24 .. 36 with hp
  · omega
  · have h' : I 24 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 24
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have halst := h'.alst (by decide)
    have halen := h'.alen (by decide)
    have hlost := h'.lost (by decide)
    have hhien := h'.hien (by decide)
    have hm0 := h'.m0 (by decide)
    have hm1 := h'.m1 (by decide)
    have hzb := h'.zb (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    refine I_ite ?_ ?_ <;> intro hc <;> btest <;> bexec2
    · refine I.carry (p := 24) (q := 25) (x := none) (w := none) (ex := [14]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
      · rw [ob_cut]
        bclose hcut
    · refine I.carry (p := 24) (q := 88) (x := none) (w := none) (ex := [15]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
      · rw [ob_whole]
        bclose hwhole
  · have h' : I 25 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 25
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have halst := h'.alst (by decide)
    have halen := h'.alen (by decide)
    have hlost := h'.lost (by decide)
    have hhien := h'.hien (by decide)
    have hm0 := h'.m0 (by decide)
    have hm1 := h'.m1 (by decide)
    have hcut := h'.cut (by decide)
    have hzb := h'.zb (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 25) (q := 26) (x := (some "a")) (w := none) (ex := [16]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
    · rw [ob_a1]
      bclose ha1
  · have h' : I 26 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 26
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have halst := h'.alst (by decide)
    have halen := h'.alen (by decide)
    have hlost := h'.lost (by decide)
    have hhien := h'.hien (by decide)
    have hm0 := h'.m0 (by decide)
    have hm1 := h'.m1 (by decide)
    have hcut := h'.cut (by decide)
    have ha1 := h'.a1 (by decide)
    have hzb := h'.zb (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 26) (q := 27) (x := (some "b")) (w := none) (ex := [17]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
    · rw [ob_b1]
      bclose hb1
  · have h' : I 27 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 27
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have halst := h'.alst (by decide)
    have halen := h'.alen (by decide)
    have hlost := h'.lost (by decide)
    have hhien := h'.hien (by decide)
    have hm0 := h'.m0 (by decide)
    have hm1 := h'.m1 (by decide)
    have hcut := h'.cut (by decide)
    have ha1 := h'.a1 (by decide)
    have hb1 := h'.b1 (by decide)
    have hzb := h'.zb (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    refine I_ite ?_ ?_ <;> intro hc <;> btest <;> bexec2
    · refine I.carry (p := 27) (q := 28) (x := none) (w := none) (ex := [22]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
      · rw [ob_plt]
        bclose hplt
    · refine I.carry (p := 27) (q := 56) (x := none) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 28 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 28
    bexec1 hp
    bexec2
    refine I.carry (p := 28) (q := 29) (x := (some "ov")) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 29 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 29
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have halst := h'.alst (by decide)
    have halen := h'.alen (by decide)
    have hlost := h'.lost (by decide)
    have hhien := h'.hien (by decide)
    have hm0 := h'.m0 (by decide)
    have hm1 := h'.m1 (by decide)
    have hcut := h'.cut (by decide)
    have ha1 := h'.a1 (by decide)
    have hb1 := h'.b1 (by decide)
    have hplt := h'.plt (by decide)
    have hzb := h'.zb (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 29) (q := 30) (x := (some "i")) (w := none) (ex := [24]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
    · rw [ob_pi0]
      bclose hpi0
  · have h' : I 30 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 30
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have halst := h'.alst (by decide)
    have halen := h'.alen (by decide)
    have hlost := h'.lost (by decide)
    have hhien := h'.hien (by decide)
    have hm0 := h'.m0 (by decide)
    have hm1 := h'.m1 (by decide)
    have hcut := h'.cut (by decide)
    have ha1 := h'.a1 (by decide)
    have hb1 := h'.b1 (by decide)
    have hplt := h'.plt (by decide)
    have hpi0 := h'.pi0 (by decide)
    have hzb := h'.zb (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 30) (q := 31) (x := (some "n")) (w := none) (ex := [23, 25, 26]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, ?_, ?_, trivial⟩
    · rw [ob_pn]
      bclose hpn
    · rw [ob_pil]
      bclose hpil
    · rw [ob_pap]
      intro _ _ j hj; simp [upd_apply] at hj; omega
  · have h' : I 31 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 31
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have halst := h'.alst (by decide)
    have halen := h'.alen (by decide)
    have hlost := h'.lost (by decide)
    have hhien := h'.hien (by decide)
    have hm0 := h'.m0 (by decide)
    have hm1 := h'.m1 (by decide)
    have hcut := h'.cut (by decide)
    have ha1 := h'.a1 (by decide)
    have hb1 := h'.b1 (by decide)
    have hplt := h'.plt (by decide)
    have hpn := h'.pn (by decide)
    have hpil := h'.pil (by decide)
    have hpap := h'.pap (by decide)
    have hzb := h'.zb (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    refine I_ite ?_ ?_ <;> intro hc <;> btest <;> bexec2
    · refine I.carry (p := 31) (q := 32) (x := none) (w := none) (ex := [27]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
      · rw [ob_pin]
        bclose hpin
    · refine I.carry (p := 31) (q := 39) (x := none) (w := none) (ex := [32]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
      · rw [ob_papn]
        intro _ ho j hj; exact hpap ho j (by omega)
  · have h' : I 32 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 32
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have halst := h'.alst (by decide)
    have halen := h'.alen (by decide)
    have hlost := h'.lost (by decide)
    have hhien := h'.hien (by decide)
    have hm0 := h'.m0 (by decide)
    have hm1 := h'.m1 (by decide)
    have hcut := h'.cut (by decide)
    have ha1 := h'.a1 (by decide)
    have hb1 := h'.b1 (by decide)
    have hplt := h'.plt (by decide)
    have hpn := h'.pn (by decide)
    have hpil := h'.pil (by decide)
    have hpap := h'.pap (by decide)
    have hpin := h'.pin (by decide)
    have hzb := h'.zb (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 32) (q := 33) (x := (some "s")) (w := none) (ex := [28]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
    · rw [ob_ps]
      bclose hps
  · have h' : I 33 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 33
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have halst := h'.alst (by decide)
    have halen := h'.alen (by decide)
    have hlost := h'.lost (by decide)
    have hhien := h'.hien (by decide)
    have hm0 := h'.m0 (by decide)
    have hm1 := h'.m1 (by decide)
    have hcut := h'.cut (by decide)
    have ha1 := h'.a1 (by decide)
    have hb1 := h'.b1 (by decide)
    have hplt := h'.plt (by decide)
    have hpn := h'.pn (by decide)
    have hpil := h'.pil (by decide)
    have hpap := h'.pap (by decide)
    have hpin := h'.pin (by decide)
    have hps := h'.ps (by decide)
    have hzb := h'.zb (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 33) (q := 34) (x := (some "e")) (w := none) (ex := [29]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
    · rw [ob_pe]
      bclose hpe
  · have h' : I 34 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 34
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have halst := h'.alst (by decide)
    have halen := h'.alen (by decide)
    have hlost := h'.lost (by decide)
    have hhien := h'.hien (by decide)
    have hm0 := h'.m0 (by decide)
    have hm1 := h'.m1 (by decide)
    have hcut := h'.cut (by decide)
    have ha1 := h'.a1 (by decide)
    have hb1 := h'.b1 (by decide)
    have hplt := h'.plt (by decide)
    have hpn := h'.pn (by decide)
    have hpil := h'.pil (by decide)
    have hpap := h'.pap (by decide)
    have hpin := h'.pin (by decide)
    have hps := h'.ps (by decide)
    have hpe := h'.pe (by decide)
    have hzb := h'.zb (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    refine I_ite ?_ ?_ <;> intro hc <;> btest <;> bexec2
    · refine I.carry (p := 34) (q := 35) (x := none) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
    · refine I.carry (p := 34) (q := 37) (x := none) (w := none) (ex := [31]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
      · rw [ob_pap1]
        intro _ ho j hj
        by_cases e : j = (s.cpu 0).l "i"
        · rw [e, ← hps, ← hpe]; omega
        · exact hpap ho j (by omega)
  · have h' : I 35 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 35
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have halst := h'.alst (by decide)
    have halen := h'.alen (by decide)
    have hlost := h'.lost (by decide)
    have hhien := h'.hien (by decide)
    have hm0 := h'.m0 (by decide)
    have hm1 := h'.m1 (by decide)
    have hcut := h'.cut (by decide)
    have ha1 := h'.a1 (by decide)
    have hb1 := h'.b1 (by decide)
    have hplt := h'.plt (by decide)
    have hpn := h'.pn (by decide)
    have hpil := h'.pil (by decide)
    have hpap := h'.pap (by decide)
    have hpin := h'.pin (by decide)
    have hps := h'.ps (by decide)
    have hpe := h'.pe (by decide)
    have hzb := h'.zb (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 35) (q := 36) (x := (some "ov")) (w := none) (ex := [30]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
    · rw [ob_pov]
      bclose hpov
  · omega

set_option maxHeartbeats 8000000 in
theorem w4 (s : Sys 1) (v : Nat) (h : Inv s) (hlo : 36 ≤ (s.cpu 0).pc) (hhi : (s.cpu 0).pc < 48) :
    Inv (step prog s 0 v) := by
  unfold Inv at h
  pc_cases (s.cpu 0).pc : 36 .. 48 with hp
  · omega
  · have h' : I 36 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 36
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have halst := h'.alst (by decide)
    have halen := h'.alen (by decide)
    have hlost := h'.lost (by decide)
    have hhien := h'.hien (by decide)
    have hm0 := h'.m0 (by decide)
    have hm1 := h'.m1 (by decide)
    have hcut := h'.cut (by decide)
    have ha1 := h'.a1 (by decide)
    have hb1 := h'.b1 (by decide)
    have hplt := h'.plt (by decide)
    have hpn := h'.pn (by decide)
    have hpil := h'.pil (by decide)
    have hpin := h'.pin (by decide)
    have hpov := h'.pov (by decide)
    have hzb := h'.zb (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 36) (q := 37) (x := none) (w := none) (ex := [31]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
    · rw [ob_pap1]
      bclose hpap1
  · have h' : I 37 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 37
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have halst := h'.alst (by decide)
    have halen := h'.alen (by decide)
    have hlost := h'.lost (by decide)
    have hhien := h'.hien (by decide)
    have hm0 := h'.m0 (by decide)
    have hm1 := h'.m1 (by decide)
    have hcut := h'.cut (by decide)
    have ha1 := h'.a1 (by decide)
    have hb1 := h'.b1 (by decide)
    have hplt := h'.plt (by decide)
    have hpn := h'.pn (by decide)
    have hpil := h'.pil (by decide)
    have hpin := h'.pin (by decide)
    have hpap1 := h'.pap1 (by decide)
    have hzb := h'.zb (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 37) (q := 38) (x := (some "i")) (w := none) (ex := [25, 26]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, ?_, trivial⟩
    · rw [ob_pil]
      bclose hpil
    · rw [ob_pap]
      intro _; simpa [upd_apply] using hpap1
  · have h' : I 38 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 38
    bexec1 hp
    bexec2
    refine I.carry (p := 38) (q := 31) (x := none) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 39 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 39
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have halst := h'.alst (by decide)
    have halen := h'.alen (by decide)
    have hlost := h'.lost (by decide)
    have hhien := h'.hien (by decide)
    have hm0 := h'.m0 (by decide)
    have hm1 := h'.m1 (by decide)
    have hcut := h'.cut (by decide)
    have ha1 := h'.a1 (by decide)
    have hb1 := h'.b1 (by decide)
    have hplt := h'.plt (by decide)
    have hpn := h'.pn (by decide)
    have hpapn := h'.papn (by decide)
    have hzb := h'.zb (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    refine I_ite ?_ ?_ <;> intro hc <;> btest <;> bexec2
    · refine I.carry (p := 39) (q := 40) (x := none) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
    · refine I.carry (p := 39) (q := 42) (x := none) (w := none) (ex := [33]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
      · rw [ob_pov0]
        bclose hpov0
  · have h' : I 40 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 40
    bexec1 hp
    bexec2
    refine I.carry (p := 40) (q := 41) (x := none) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 41 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 41
    bexec1 hp
    bexec2
    refine I.carry (p := 41) (q := 55) (x := none) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 42 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 42
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have halst := h'.alst (by decide)
    have halen := h'.alen (by decide)
    have hlost := h'.lost (by decide)
    have hhien := h'.hien (by decide)
    have hm0 := h'.m0 (by decide)
    have hm1 := h'.m1 (by decide)
    have hcut := h'.cut (by decide)
    have ha1 := h'.a1 (by decide)
    have hb1 := h'.b1 (by decide)
    have hplt := h'.plt (by decide)
    have hpn := h'.pn (by decide)
    have hpapn := h'.papn (by decide)
    have hpov0 := h'.pov0 (by decide)
    have hzb := h'.zb (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    refine I_ite ?_ ?_ <;> intro hc <;> btest <;> bexec2
    · refine I.carry (p := 42) (q := 43) (x := none) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
    · refine I.carry (p := 42) (q := 45) (x := none) (w := none) (ex := [34]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
      · rw [ob_pfull]
        intro _; have := hregs.cap; omega
  · have h' : I 43 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 43
    bexec1 hp
    bexec2
    refine I.carry (p := 43) (q := 44) (x := none) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 44 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 44
    bexec1 hp
    bexec2
    refine I.carry (p := 44) (q := 55) (x := none) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 45 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 45
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have halst := h'.alst (by decide)
    have halen := h'.alen (by decide)
    have hlost := h'.lost (by decide)
    have hhien := h'.hien (by decide)
    have hm0 := h'.m0 (by decide)
    have hm1 := h'.m1 (by decide)
    have hcut := h'.cut (by decide)
    have ha1 := h'.a1 (by decide)
    have hb1 := h'.b1 (by decide)
    have hplt := h'.plt (by decide)
    have hpn := h'.pn (by decide)
    have hpapn := h'.papn (by decide)
    have hpov0 := h'.pov0 (by decide)
    have hpfull := h'.pfull (by decide)
    have hzb := h'.zb (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 45) (q := 46) (x := none) (w := (some "rs")) (ex := [0, 32, 35]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, ?_, ?_, trivial⟩
    · rw [ob_regs]
      intro _
      simp [set_name_ne, set_name_eq]
      refine hregs.frame (fun j hj => ?_) (fun j hj => rfl) (Nat.le_refl _)
      simp only [show j ≠ (s.cpu 0).l "n" from by omega, ↓reduceIte]
    · rw [ob_papn]
      intro _ ho j hj
      have := hpapn ho j hj
      simpa [show j ≠ (s.cpu 0).l "n" from by omega] using this
    · rw [ob_prs]
      bclose hprs
  · have h' : I 46 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 46
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have halst := h'.alst (by decide)
    have halen := h'.alen (by decide)
    have hlost := h'.lost (by decide)
    have hhien := h'.hien (by decide)
    have hm0 := h'.m0 (by decide)
    have hm1 := h'.m1 (by decide)
    have hcut := h'.cut (by decide)
    have ha1 := h'.a1 (by decide)
    have hb1 := h'.b1 (by decide)
    have hplt := h'.plt (by decide)
    have hpn := h'.pn (by decide)
    have hpapn := h'.papn (by decide)
    have hpov0 := h'.pov0 (by decide)
    have hpfull := h'.pfull (by decide)
    have hprs := h'.prs (by decide)
    have hzb := h'.zb (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 46) (q := 47) (x := none) (w := (some "re")) (ex := [0, 32, 36]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, ?_, ?_, trivial⟩
    · rw [ob_regs]
      intro _
      simp [set_name_ne, set_name_eq]
      refine hregs.frame (fun j hj => rfl) (fun j hj => ?_) (Nat.le_refl _)
      simp only [show j ≠ (s.cpu 0).l "n" from by omega, ↓reduceIte]
    · rw [ob_papn]
      intro _ ho j hj
      have := hpapn ho j hj
      simpa [show j ≠ (s.cpu 0).l "n" from by omega] using this
    · rw [ob_pre]
      bclose hpre
  · have h' : I 47 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 47
    bexec1 hp
    bexec2
    refine I.carry (p := 47) (q := 48) (x := (some "d")) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · omega

set_option maxHeartbeats 8000000 in
theorem w5 (s : Sys 1) (v : Nat) (h : Inv s) (hlo : 48 ≤ (s.cpu 0).pc) (hhi : (s.cpu 0).pc < 60) :
    Inv (step prog s 0 v) := by
  unfold Inv at h
  pc_cases (s.cpu 0).pc : 48 .. 60 with hp
  · omega
  · have h' : I 48 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 48
    bexec1 hp
    bexec2
    refine I.carry (p := 48) (q := 49) (x := (some "tt")) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 49 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 49
    bexec1 hp
    bexec2
    refine I.carry (p := 49) (q := 50) (x := none) (w := (some "total")) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 50 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 50
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have halst := h'.alst (by decide)
    have halen := h'.alen (by decide)
    have hlost := h'.lost (by decide)
    have hhien := h'.hien (by decide)
    have hm0 := h'.m0 (by decide)
    have hm1 := h'.m1 (by decide)
    have hcut := h'.cut (by decide)
    have ha1 := h'.a1 (by decide)
    have hb1 := h'.b1 (by decide)
    have hplt := h'.plt (by decide)
    have hpn := h'.pn (by decide)
    have hpapn := h'.papn (by decide)
    have hpov0 := h'.pov0 (by decide)
    have hpfull := h'.pfull (by decide)
    have hprs := h'.prs (by decide)
    have hpre := h'.pre (by decide)
    have hzb := h'.zb (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 50) (q := 51) (x := (some "mx")) (w := none) (ex := [37]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
    · rw [ob_pmx]
      bclose hpmx
  · have h' : I 51 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 51
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have halst := h'.alst (by decide)
    have halen := h'.alen (by decide)
    have hlost := h'.lost (by decide)
    have hhien := h'.hien (by decide)
    have hm0 := h'.m0 (by decide)
    have hm1 := h'.m1 (by decide)
    have hcut := h'.cut (by decide)
    have ha1 := h'.a1 (by decide)
    have hb1 := h'.b1 (by decide)
    have hplt := h'.plt (by decide)
    have hpn := h'.pn (by decide)
    have hpapn := h'.papn (by decide)
    have hpov0 := h'.pov0 (by decide)
    have hpfull := h'.pfull (by decide)
    have hprs := h'.prs (by decide)
    have hpre := h'.pre (by decide)
    have hpmx := h'.pmx (by decide)
    have hzb := h'.zb (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    refine I_ite ?_ ?_ <;> intro hc <;> btest <;> bexec2
    · refine I.carry (p := 51) (q := 52) (x := none) (w := none) (ex := [38]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
      · rw [ob_pmxlt]
        bclose hpmxlt
    · refine I.carry (p := 51) (q := 54) (x := none) (w := none) (ex := [39]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
      · rw [ob_pmxb]
        bclose hpmxb
  · have h' : I 52 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 52
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have halst := h'.alst (by decide)
    have halen := h'.alen (by decide)
    have hlost := h'.lost (by decide)
    have hhien := h'.hien (by decide)
    have hm0 := h'.m0 (by decide)
    have hm1 := h'.m1 (by decide)
    have hcut := h'.cut (by decide)
    have ha1 := h'.a1 (by decide)
    have hb1 := h'.b1 (by decide)
    have hplt := h'.plt (by decide)
    have hpn := h'.pn (by decide)
    have hpapn := h'.papn (by decide)
    have hpov0 := h'.pov0 (by decide)
    have hpfull := h'.pfull (by decide)
    have hprs := h'.prs (by decide)
    have hpre := h'.pre (by decide)
    have hpmx := h'.pmx (by decide)
    have hpmxlt := h'.pmxlt (by decide)
    have hzb := h'.zb (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 52) (q := 53) (x := none) (w := (some "maxend")) (ex := [0, 39]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, ?_, trivial⟩
    · rw [ob_regs]
      intro _
      simp [set_name_ne]
      exact hregs.frame (fun _ _ => rfl) (fun _ _ => rfl) (by omega)
    · rw [ob_pmxb]
      bclose hpmxb
  · have h' : I 53 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 53
    bexec1 hp
    bexec2
    refine I.carry (p := 53) (q := 54) (x := none) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 54 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 54
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have halst := h'.alst (by decide)
    have halen := h'.alen (by decide)
    have hlost := h'.lost (by decide)
    have hhien := h'.hien (by decide)
    have hm0 := h'.m0 (by decide)
    have hm1 := h'.m1 (by decide)
    have hcut := h'.cut (by decide)
    have ha1 := h'.a1 (by decide)
    have hb1 := h'.b1 (by decide)
    have hplt := h'.plt (by decide)
    have hpn := h'.pn (by decide)
    have hpapn := h'.papn (by decide)
    have hpov0 := h'.pov0 (by decide)
    have hpfull := h'.pfull (by decide)
    have hprs := h'.prs (by decide)
    have hpre := h'.pre (by decide)
    have hpmxb := h'.pmxb (by decide)
    have hzb := h'.zb (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 54) (q := 55) (x := none) (w := (some "nreg")) (ex := [0]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
    · rw [ob_regs]
      intro _
      simp [set_name_ne]
      have hr : Regs (s.g "rs") (s.g "re") (s.g "maxend" 0) (s.g "ms" 0) (s.g "me" 0) ((s.cpu 0).l "n") := by
        rw [hpn]; exact hregs
      exact hr.push hpfull (by rw [hprs, hpre]; omega)
        (fun j hj => by have := hpapn hpov0 j hj; rw [hprs, hpre]; omega)
        (fun hm => by rw [hprs, hpre]; omega)
  · have h' : I 55 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 55
    bexec1 hp
    bexec2
    refine I.carry (p := 55) (q := 56) (x := none) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 56 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 56
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have halst := h'.alst (by decide)
    have halen := h'.alen (by decide)
    have hlost := h'.lost (by decide)
    have hhien := h'.hien (by decide)
    have hm0 := h'.m0 (by decide)
    have hm1 := h'.m1 (by decide)
    have hcut := h'.cut (by decide)
    have hzb := h'.zb (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 56) (q := 57) (x := (some "a")) (w := none) (ex := [18]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
    · rw [ob_a2]
      bclose ha2
  · have h' : I 57 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 57
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have halst := h'.alst (by decide)
    have halen := h'.alen (by decide)
    have hlost := h'.lost (by decide)
    have hhien := h'.hien (by decide)
    have hm0 := h'.m0 (by decide)
    have hm1 := h'.m1 (by decide)
    have hcut := h'.cut (by decide)
    have ha2 := h'.a2 (by decide)
    have hzb := h'.zb (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 57) (q := 58) (x := (some "b")) (w := none) (ex := [19]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
    · rw [ob_b2]
      bclose hb2
  · have h' : I 58 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 58
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have halst := h'.alst (by decide)
    have halen := h'.alen (by decide)
    have hlost := h'.lost (by decide)
    have hhien := h'.hien (by decide)
    have hm0 := h'.m0 (by decide)
    have hm1 := h'.m1 (by decide)
    have hcut := h'.cut (by decide)
    have ha2 := h'.a2 (by decide)
    have hb2 := h'.b2 (by decide)
    have hzb := h'.zb (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    refine I_ite ?_ ?_ <;> intro hc <;> btest <;> bexec2
    · refine I.carry (p := 58) (q := 59) (x := none) (w := none) (ex := [22]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
      · rw [ob_plt]
        bclose hplt
    · refine I.carry (p := 58) (q := 87) (x := none) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 59 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 59
    bexec1 hp
    bexec2
    refine I.carry (p := 59) (q := 60) (x := (some "ov")) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · omega

set_option maxHeartbeats 8000000 in
theorem w6 (s : Sys 1) (v : Nat) (h : Inv s) (hlo : 60 ≤ (s.cpu 0).pc) (hhi : (s.cpu 0).pc < 72) :
    Inv (step prog s 0 v) := by
  unfold Inv at h
  pc_cases (s.cpu 0).pc : 60 .. 72 with hp
  · omega
  · have h' : I 60 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 60
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have halst := h'.alst (by decide)
    have halen := h'.alen (by decide)
    have hlost := h'.lost (by decide)
    have hhien := h'.hien (by decide)
    have hm0 := h'.m0 (by decide)
    have hm1 := h'.m1 (by decide)
    have hcut := h'.cut (by decide)
    have ha2 := h'.a2 (by decide)
    have hb2 := h'.b2 (by decide)
    have hplt := h'.plt (by decide)
    have hzb := h'.zb (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 60) (q := 61) (x := (some "i")) (w := none) (ex := [24]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
    · rw [ob_pi0]
      bclose hpi0
  · have h' : I 61 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 61
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have halst := h'.alst (by decide)
    have halen := h'.alen (by decide)
    have hlost := h'.lost (by decide)
    have hhien := h'.hien (by decide)
    have hm0 := h'.m0 (by decide)
    have hm1 := h'.m1 (by decide)
    have hcut := h'.cut (by decide)
    have ha2 := h'.a2 (by decide)
    have hb2 := h'.b2 (by decide)
    have hplt := h'.plt (by decide)
    have hpi0 := h'.pi0 (by decide)
    have hzb := h'.zb (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 61) (q := 62) (x := (some "n")) (w := none) (ex := [23, 25, 26]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, ?_, ?_, trivial⟩
    · rw [ob_pn]
      bclose hpn
    · rw [ob_pil]
      bclose hpil
    · rw [ob_pap]
      intro _ _ j hj; simp [upd_apply] at hj; omega
  · have h' : I 62 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 62
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have halst := h'.alst (by decide)
    have halen := h'.alen (by decide)
    have hlost := h'.lost (by decide)
    have hhien := h'.hien (by decide)
    have hm0 := h'.m0 (by decide)
    have hm1 := h'.m1 (by decide)
    have hcut := h'.cut (by decide)
    have ha2 := h'.a2 (by decide)
    have hb2 := h'.b2 (by decide)
    have hplt := h'.plt (by decide)
    have hpn := h'.pn (by decide)
    have hpil := h'.pil (by decide)
    have hpap := h'.pap (by decide)
    have hzb := h'.zb (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    refine I_ite ?_ ?_ <;> intro hc <;> btest <;> bexec2
    · refine I.carry (p := 62) (q := 63) (x := none) (w := none) (ex := [27]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
      · rw [ob_pin]
        bclose hpin
    · refine I.carry (p := 62) (q := 70) (x := none) (w := none) (ex := [32]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
      · rw [ob_papn]
        intro _ ho j hj; exact hpap ho j (by omega)
  · have h' : I 63 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 63
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have halst := h'.alst (by decide)
    have halen := h'.alen (by decide)
    have hlost := h'.lost (by decide)
    have hhien := h'.hien (by decide)
    have hm0 := h'.m0 (by decide)
    have hm1 := h'.m1 (by decide)
    have hcut := h'.cut (by decide)
    have ha2 := h'.a2 (by decide)
    have hb2 := h'.b2 (by decide)
    have hplt := h'.plt (by decide)
    have hpn := h'.pn (by decide)
    have hpil := h'.pil (by decide)
    have hpap := h'.pap (by decide)
    have hpin := h'.pin (by decide)
    have hzb := h'.zb (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 63) (q := 64) (x := (some "s")) (w := none) (ex := [28]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
    · rw [ob_ps]
      bclose hps
  · have h' : I 64 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 64
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have halst := h'.alst (by decide)
    have halen := h'.alen (by decide)
    have hlost := h'.lost (by decide)
    have hhien := h'.hien (by decide)
    have hm0 := h'.m0 (by decide)
    have hm1 := h'.m1 (by decide)
    have hcut := h'.cut (by decide)
    have ha2 := h'.a2 (by decide)
    have hb2 := h'.b2 (by decide)
    have hplt := h'.plt (by decide)
    have hpn := h'.pn (by decide)
    have hpil := h'.pil (by decide)
    have hpap := h'.pap (by decide)
    have hpin := h'.pin (by decide)
    have hps := h'.ps (by decide)
    have hzb := h'.zb (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 64) (q := 65) (x := (some "e")) (w := none) (ex := [29]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
    · rw [ob_pe]
      bclose hpe
  · have h' : I 65 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 65
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have halst := h'.alst (by decide)
    have halen := h'.alen (by decide)
    have hlost := h'.lost (by decide)
    have hhien := h'.hien (by decide)
    have hm0 := h'.m0 (by decide)
    have hm1 := h'.m1 (by decide)
    have hcut := h'.cut (by decide)
    have ha2 := h'.a2 (by decide)
    have hb2 := h'.b2 (by decide)
    have hplt := h'.plt (by decide)
    have hpn := h'.pn (by decide)
    have hpil := h'.pil (by decide)
    have hpap := h'.pap (by decide)
    have hpin := h'.pin (by decide)
    have hps := h'.ps (by decide)
    have hpe := h'.pe (by decide)
    have hzb := h'.zb (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    refine I_ite ?_ ?_ <;> intro hc <;> btest <;> bexec2
    · refine I.carry (p := 65) (q := 66) (x := none) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
    · refine I.carry (p := 65) (q := 68) (x := none) (w := none) (ex := [31]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
      · rw [ob_pap1]
        intro _ ho j hj
        by_cases e : j = (s.cpu 0).l "i"
        · rw [e, ← hps, ← hpe]; omega
        · exact hpap ho j (by omega)
  · have h' : I 66 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 66
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have halst := h'.alst (by decide)
    have halen := h'.alen (by decide)
    have hlost := h'.lost (by decide)
    have hhien := h'.hien (by decide)
    have hm0 := h'.m0 (by decide)
    have hm1 := h'.m1 (by decide)
    have hcut := h'.cut (by decide)
    have ha2 := h'.a2 (by decide)
    have hb2 := h'.b2 (by decide)
    have hplt := h'.plt (by decide)
    have hpn := h'.pn (by decide)
    have hpil := h'.pil (by decide)
    have hpap := h'.pap (by decide)
    have hpin := h'.pin (by decide)
    have hps := h'.ps (by decide)
    have hpe := h'.pe (by decide)
    have hzb := h'.zb (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 66) (q := 67) (x := (some "ov")) (w := none) (ex := [30]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
    · rw [ob_pov]
      bclose hpov
  · have h' : I 67 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 67
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have halst := h'.alst (by decide)
    have halen := h'.alen (by decide)
    have hlost := h'.lost (by decide)
    have hhien := h'.hien (by decide)
    have hm0 := h'.m0 (by decide)
    have hm1 := h'.m1 (by decide)
    have hcut := h'.cut (by decide)
    have ha2 := h'.a2 (by decide)
    have hb2 := h'.b2 (by decide)
    have hplt := h'.plt (by decide)
    have hpn := h'.pn (by decide)
    have hpil := h'.pil (by decide)
    have hpin := h'.pin (by decide)
    have hpov := h'.pov (by decide)
    have hzb := h'.zb (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 67) (q := 68) (x := none) (w := none) (ex := [31]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
    · rw [ob_pap1]
      bclose hpap1
  · have h' : I 68 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 68
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have halst := h'.alst (by decide)
    have halen := h'.alen (by decide)
    have hlost := h'.lost (by decide)
    have hhien := h'.hien (by decide)
    have hm0 := h'.m0 (by decide)
    have hm1 := h'.m1 (by decide)
    have hcut := h'.cut (by decide)
    have ha2 := h'.a2 (by decide)
    have hb2 := h'.b2 (by decide)
    have hplt := h'.plt (by decide)
    have hpn := h'.pn (by decide)
    have hpil := h'.pil (by decide)
    have hpin := h'.pin (by decide)
    have hpap1 := h'.pap1 (by decide)
    have hzb := h'.zb (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 68) (q := 69) (x := (some "i")) (w := none) (ex := [25, 26]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, ?_, trivial⟩
    · rw [ob_pil]
      bclose hpil
    · rw [ob_pap]
      intro _; simpa [upd_apply] using hpap1
  · have h' : I 69 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 69
    bexec1 hp
    bexec2
    refine I.carry (p := 69) (q := 62) (x := none) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 70 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 70
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have halst := h'.alst (by decide)
    have halen := h'.alen (by decide)
    have hlost := h'.lost (by decide)
    have hhien := h'.hien (by decide)
    have hm0 := h'.m0 (by decide)
    have hm1 := h'.m1 (by decide)
    have hcut := h'.cut (by decide)
    have ha2 := h'.a2 (by decide)
    have hb2 := h'.b2 (by decide)
    have hplt := h'.plt (by decide)
    have hpn := h'.pn (by decide)
    have hpapn := h'.papn (by decide)
    have hzb := h'.zb (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    refine I_ite ?_ ?_ <;> intro hc <;> btest <;> bexec2
    · refine I.carry (p := 70) (q := 71) (x := none) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
    · refine I.carry (p := 70) (q := 73) (x := none) (w := none) (ex := [33]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
      · rw [ob_pov0]
        bclose hpov0
  · have h' : I 71 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 71
    bexec1 hp
    bexec2
    refine I.carry (p := 71) (q := 72) (x := none) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · omega

set_option maxHeartbeats 8000000 in
theorem w7 (s : Sys 1) (v : Nat) (h : Inv s) (hlo : 72 ≤ (s.cpu 0).pc) (hhi : (s.cpu 0).pc < 84) :
    Inv (step prog s 0 v) := by
  unfold Inv at h
  pc_cases (s.cpu 0).pc : 72 .. 84 with hp
  · omega
  · have h' : I 72 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 72
    bexec1 hp
    bexec2
    refine I.carry (p := 72) (q := 86) (x := none) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 73 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 73
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have halst := h'.alst (by decide)
    have halen := h'.alen (by decide)
    have hlost := h'.lost (by decide)
    have hhien := h'.hien (by decide)
    have hm0 := h'.m0 (by decide)
    have hm1 := h'.m1 (by decide)
    have hcut := h'.cut (by decide)
    have ha2 := h'.a2 (by decide)
    have hb2 := h'.b2 (by decide)
    have hplt := h'.plt (by decide)
    have hpn := h'.pn (by decide)
    have hpapn := h'.papn (by decide)
    have hpov0 := h'.pov0 (by decide)
    have hzb := h'.zb (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    refine I_ite ?_ ?_ <;> intro hc <;> btest <;> bexec2
    · refine I.carry (p := 73) (q := 74) (x := none) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
    · refine I.carry (p := 73) (q := 76) (x := none) (w := none) (ex := [34]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
      · rw [ob_pfull]
        intro _; have := hregs.cap; omega
  · have h' : I 74 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 74
    bexec1 hp
    bexec2
    refine I.carry (p := 74) (q := 75) (x := none) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 75 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 75
    bexec1 hp
    bexec2
    refine I.carry (p := 75) (q := 86) (x := none) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 76 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 76
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have halst := h'.alst (by decide)
    have halen := h'.alen (by decide)
    have hlost := h'.lost (by decide)
    have hhien := h'.hien (by decide)
    have hm0 := h'.m0 (by decide)
    have hm1 := h'.m1 (by decide)
    have hcut := h'.cut (by decide)
    have ha2 := h'.a2 (by decide)
    have hb2 := h'.b2 (by decide)
    have hplt := h'.plt (by decide)
    have hpn := h'.pn (by decide)
    have hpapn := h'.papn (by decide)
    have hpov0 := h'.pov0 (by decide)
    have hpfull := h'.pfull (by decide)
    have hzb := h'.zb (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 76) (q := 77) (x := none) (w := (some "rs")) (ex := [0, 32, 35]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, ?_, ?_, trivial⟩
    · rw [ob_regs]
      intro _
      simp [set_name_ne, set_name_eq]
      refine hregs.frame (fun j hj => ?_) (fun j hj => rfl) (Nat.le_refl _)
      simp only [show j ≠ (s.cpu 0).l "n" from by omega, ↓reduceIte]
    · rw [ob_papn]
      intro _ ho j hj
      have := hpapn ho j hj
      simpa [show j ≠ (s.cpu 0).l "n" from by omega] using this
    · rw [ob_prs]
      bclose hprs
  · have h' : I 77 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 77
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have halst := h'.alst (by decide)
    have halen := h'.alen (by decide)
    have hlost := h'.lost (by decide)
    have hhien := h'.hien (by decide)
    have hm0 := h'.m0 (by decide)
    have hm1 := h'.m1 (by decide)
    have hcut := h'.cut (by decide)
    have ha2 := h'.a2 (by decide)
    have hb2 := h'.b2 (by decide)
    have hplt := h'.plt (by decide)
    have hpn := h'.pn (by decide)
    have hpapn := h'.papn (by decide)
    have hpov0 := h'.pov0 (by decide)
    have hpfull := h'.pfull (by decide)
    have hprs := h'.prs (by decide)
    have hzb := h'.zb (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 77) (q := 78) (x := none) (w := (some "re")) (ex := [0, 32, 36]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, ?_, ?_, trivial⟩
    · rw [ob_regs]
      intro _
      simp [set_name_ne, set_name_eq]
      refine hregs.frame (fun j hj => rfl) (fun j hj => ?_) (Nat.le_refl _)
      simp only [show j ≠ (s.cpu 0).l "n" from by omega, ↓reduceIte]
    · rw [ob_papn]
      intro _ ho j hj
      have := hpapn ho j hj
      simpa [show j ≠ (s.cpu 0).l "n" from by omega] using this
    · rw [ob_pre]
      bclose hpre
  · have h' : I 78 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 78
    bexec1 hp
    bexec2
    refine I.carry (p := 78) (q := 79) (x := (some "d")) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 79 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 79
    bexec1 hp
    bexec2
    refine I.carry (p := 79) (q := 80) (x := (some "tt")) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 80 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 80
    bexec1 hp
    bexec2
    refine I.carry (p := 80) (q := 81) (x := none) (w := (some "total")) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 81 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 81
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have halst := h'.alst (by decide)
    have halen := h'.alen (by decide)
    have hlost := h'.lost (by decide)
    have hhien := h'.hien (by decide)
    have hm0 := h'.m0 (by decide)
    have hm1 := h'.m1 (by decide)
    have hcut := h'.cut (by decide)
    have ha2 := h'.a2 (by decide)
    have hb2 := h'.b2 (by decide)
    have hplt := h'.plt (by decide)
    have hpn := h'.pn (by decide)
    have hpapn := h'.papn (by decide)
    have hpov0 := h'.pov0 (by decide)
    have hpfull := h'.pfull (by decide)
    have hprs := h'.prs (by decide)
    have hpre := h'.pre (by decide)
    have hzb := h'.zb (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 81) (q := 82) (x := (some "mx")) (w := none) (ex := [37]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
    · rw [ob_pmx]
      bclose hpmx
  · have h' : I 82 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 82
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have halst := h'.alst (by decide)
    have halen := h'.alen (by decide)
    have hlost := h'.lost (by decide)
    have hhien := h'.hien (by decide)
    have hm0 := h'.m0 (by decide)
    have hm1 := h'.m1 (by decide)
    have hcut := h'.cut (by decide)
    have ha2 := h'.a2 (by decide)
    have hb2 := h'.b2 (by decide)
    have hplt := h'.plt (by decide)
    have hpn := h'.pn (by decide)
    have hpapn := h'.papn (by decide)
    have hpov0 := h'.pov0 (by decide)
    have hpfull := h'.pfull (by decide)
    have hprs := h'.prs (by decide)
    have hpre := h'.pre (by decide)
    have hpmx := h'.pmx (by decide)
    have hzb := h'.zb (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    refine I_ite ?_ ?_ <;> intro hc <;> btest <;> bexec2
    · refine I.carry (p := 82) (q := 83) (x := none) (w := none) (ex := [38]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
      · rw [ob_pmxlt]
        bclose hpmxlt
    · refine I.carry (p := 82) (q := 85) (x := none) (w := none) (ex := [39]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
      · rw [ob_pmxb]
        bclose hpmxb
  · have h' : I 83 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 83
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have halst := h'.alst (by decide)
    have halen := h'.alen (by decide)
    have hlost := h'.lost (by decide)
    have hhien := h'.hien (by decide)
    have hm0 := h'.m0 (by decide)
    have hm1 := h'.m1 (by decide)
    have hcut := h'.cut (by decide)
    have ha2 := h'.a2 (by decide)
    have hb2 := h'.b2 (by decide)
    have hplt := h'.plt (by decide)
    have hpn := h'.pn (by decide)
    have hpapn := h'.papn (by decide)
    have hpov0 := h'.pov0 (by decide)
    have hpfull := h'.pfull (by decide)
    have hprs := h'.prs (by decide)
    have hpre := h'.pre (by decide)
    have hpmx := h'.pmx (by decide)
    have hpmxlt := h'.pmxlt (by decide)
    have hzb := h'.zb (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 83) (q := 84) (x := none) (w := (some "maxend")) (ex := [0, 39]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, ?_, trivial⟩
    · rw [ob_regs]
      intro _
      simp [set_name_ne]
      exact hregs.frame (fun _ _ => rfl) (fun _ _ => rfl) (by omega)
    · rw [ob_pmxb]
      bclose hpmxb
  · omega

set_option maxHeartbeats 8000000 in
theorem w8 (s : Sys 1) (v : Nat) (h : Inv s) (hlo : 84 ≤ (s.cpu 0).pc) (hhi : (s.cpu 0).pc < 96) :
    Inv (step prog s 0 v) := by
  unfold Inv at h
  pc_cases (s.cpu 0).pc : 84 .. 96 with hp
  · omega
  · have h' : I 84 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 84
    bexec1 hp
    bexec2
    refine I.carry (p := 84) (q := 85) (x := none) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 85 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 85
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have halst := h'.alst (by decide)
    have halen := h'.alen (by decide)
    have hlost := h'.lost (by decide)
    have hhien := h'.hien (by decide)
    have hm0 := h'.m0 (by decide)
    have hm1 := h'.m1 (by decide)
    have hcut := h'.cut (by decide)
    have ha2 := h'.a2 (by decide)
    have hb2 := h'.b2 (by decide)
    have hplt := h'.plt (by decide)
    have hpn := h'.pn (by decide)
    have hpapn := h'.papn (by decide)
    have hpov0 := h'.pov0 (by decide)
    have hpfull := h'.pfull (by decide)
    have hprs := h'.prs (by decide)
    have hpre := h'.pre (by decide)
    have hpmxb := h'.pmxb (by decide)
    have hzb := h'.zb (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 85) (q := 86) (x := none) (w := (some "nreg")) (ex := [0]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
    · rw [ob_regs]
      intro _
      simp [set_name_ne]
      have hr : Regs (s.g "rs") (s.g "re") (s.g "maxend" 0) (s.g "ms" 0) (s.g "me" 0) ((s.cpu 0).l "n") := by
        rw [hpn]; exact hregs
      exact hr.push hpfull (by rw [hprs, hpre]; omega)
        (fun j hj => by have := hpapn hpov0 j hj; rw [hprs, hpre]; omega)
        (fun hm => by rw [hprs, hpre]; omega)
  · have h' : I 86 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 86
    bexec1 hp
    bexec2
    refine I.carry (p := 86) (q := 87) (x := none) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 87 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 87
    bexec1 hp
    bexec2
    refine I.carry (p := 87) (q := 119) (x := none) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 88 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 88
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have halst := h'.alst (by decide)
    have halen := h'.alen (by decide)
    have hlost := h'.lost (by decide)
    have hhien := h'.hien (by decide)
    have hm0 := h'.m0 (by decide)
    have hm1 := h'.m1 (by decide)
    have hwhole := h'.whole (by decide)
    have hzb := h'.zb (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 88) (q := 89) (x := (some "a")) (w := none) (ex := [20]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
    · rw [ob_a3]
      bclose ha3
  · have h' : I 89 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 89
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have halst := h'.alst (by decide)
    have halen := h'.alen (by decide)
    have hlost := h'.lost (by decide)
    have hhien := h'.hien (by decide)
    have hm0 := h'.m0 (by decide)
    have hm1 := h'.m1 (by decide)
    have hwhole := h'.whole (by decide)
    have ha3 := h'.a3 (by decide)
    have hzb := h'.zb (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 89) (q := 90) (x := (some "b")) (w := none) (ex := [21]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
    · rw [ob_b3]
      bclose hb3
  · have h' : I 90 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 90
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have halst := h'.alst (by decide)
    have halen := h'.alen (by decide)
    have hlost := h'.lost (by decide)
    have hhien := h'.hien (by decide)
    have hm0 := h'.m0 (by decide)
    have hm1 := h'.m1 (by decide)
    have hwhole := h'.whole (by decide)
    have ha3 := h'.a3 (by decide)
    have hb3 := h'.b3 (by decide)
    have hzb := h'.zb (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    refine I_ite ?_ ?_ <;> intro hc <;> btest <;> bexec2
    · refine I.carry (p := 90) (q := 91) (x := none) (w := none) (ex := [22]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
      · rw [ob_plt]
        bclose hplt
    · refine I.carry (p := 90) (q := 119) (x := none) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 91 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 91
    bexec1 hp
    bexec2
    refine I.carry (p := 91) (q := 92) (x := (some "ov")) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 92 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 92
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have halst := h'.alst (by decide)
    have halen := h'.alen (by decide)
    have hlost := h'.lost (by decide)
    have hhien := h'.hien (by decide)
    have hm0 := h'.m0 (by decide)
    have hm1 := h'.m1 (by decide)
    have hwhole := h'.whole (by decide)
    have ha3 := h'.a3 (by decide)
    have hb3 := h'.b3 (by decide)
    have hplt := h'.plt (by decide)
    have hzb := h'.zb (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 92) (q := 93) (x := (some "i")) (w := none) (ex := [24]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
    · rw [ob_pi0]
      bclose hpi0
  · have h' : I 93 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 93
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have halst := h'.alst (by decide)
    have halen := h'.alen (by decide)
    have hlost := h'.lost (by decide)
    have hhien := h'.hien (by decide)
    have hm0 := h'.m0 (by decide)
    have hm1 := h'.m1 (by decide)
    have hwhole := h'.whole (by decide)
    have ha3 := h'.a3 (by decide)
    have hb3 := h'.b3 (by decide)
    have hplt := h'.plt (by decide)
    have hpi0 := h'.pi0 (by decide)
    have hzb := h'.zb (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 93) (q := 94) (x := (some "n")) (w := none) (ex := [23, 25, 26]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, ?_, ?_, trivial⟩
    · rw [ob_pn]
      bclose hpn
    · rw [ob_pil]
      bclose hpil
    · rw [ob_pap]
      intro _ _ j hj; simp [upd_apply] at hj; omega
  · have h' : I 94 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 94
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have halst := h'.alst (by decide)
    have halen := h'.alen (by decide)
    have hlost := h'.lost (by decide)
    have hhien := h'.hien (by decide)
    have hm0 := h'.m0 (by decide)
    have hm1 := h'.m1 (by decide)
    have hwhole := h'.whole (by decide)
    have ha3 := h'.a3 (by decide)
    have hb3 := h'.b3 (by decide)
    have hplt := h'.plt (by decide)
    have hpn := h'.pn (by decide)
    have hpil := h'.pil (by decide)
    have hpap := h'.pap (by decide)
    have hzb := h'.zb (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    refine I_ite ?_ ?_ <;> intro hc <;> btest <;> bexec2
    · refine I.carry (p := 94) (q := 95) (x := none) (w := none) (ex := [27]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
      · rw [ob_pin]
        bclose hpin
    · refine I.carry (p := 94) (q := 102) (x := none) (w := none) (ex := [32]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
      · rw [ob_papn]
        intro _ ho j hj; exact hpap ho j (by omega)
  · have h' : I 95 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 95
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have halst := h'.alst (by decide)
    have halen := h'.alen (by decide)
    have hlost := h'.lost (by decide)
    have hhien := h'.hien (by decide)
    have hm0 := h'.m0 (by decide)
    have hm1 := h'.m1 (by decide)
    have hwhole := h'.whole (by decide)
    have ha3 := h'.a3 (by decide)
    have hb3 := h'.b3 (by decide)
    have hplt := h'.plt (by decide)
    have hpn := h'.pn (by decide)
    have hpil := h'.pil (by decide)
    have hpap := h'.pap (by decide)
    have hpin := h'.pin (by decide)
    have hzb := h'.zb (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 95) (q := 96) (x := (some "s")) (w := none) (ex := [28]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
    · rw [ob_ps]
      bclose hps
  · omega

set_option maxHeartbeats 8000000 in
theorem w9 (s : Sys 1) (v : Nat) (h : Inv s) (hlo : 96 ≤ (s.cpu 0).pc) (hhi : (s.cpu 0).pc < 108) :
    Inv (step prog s 0 v) := by
  unfold Inv at h
  pc_cases (s.cpu 0).pc : 96 .. 108 with hp
  · omega
  · have h' : I 96 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 96
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have halst := h'.alst (by decide)
    have halen := h'.alen (by decide)
    have hlost := h'.lost (by decide)
    have hhien := h'.hien (by decide)
    have hm0 := h'.m0 (by decide)
    have hm1 := h'.m1 (by decide)
    have hwhole := h'.whole (by decide)
    have ha3 := h'.a3 (by decide)
    have hb3 := h'.b3 (by decide)
    have hplt := h'.plt (by decide)
    have hpn := h'.pn (by decide)
    have hpil := h'.pil (by decide)
    have hpap := h'.pap (by decide)
    have hpin := h'.pin (by decide)
    have hps := h'.ps (by decide)
    have hzb := h'.zb (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 96) (q := 97) (x := (some "e")) (w := none) (ex := [29]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
    · rw [ob_pe]
      bclose hpe
  · have h' : I 97 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 97
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have halst := h'.alst (by decide)
    have halen := h'.alen (by decide)
    have hlost := h'.lost (by decide)
    have hhien := h'.hien (by decide)
    have hm0 := h'.m0 (by decide)
    have hm1 := h'.m1 (by decide)
    have hwhole := h'.whole (by decide)
    have ha3 := h'.a3 (by decide)
    have hb3 := h'.b3 (by decide)
    have hplt := h'.plt (by decide)
    have hpn := h'.pn (by decide)
    have hpil := h'.pil (by decide)
    have hpap := h'.pap (by decide)
    have hpin := h'.pin (by decide)
    have hps := h'.ps (by decide)
    have hpe := h'.pe (by decide)
    have hzb := h'.zb (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    refine I_ite ?_ ?_ <;> intro hc <;> btest <;> bexec2
    · refine I.carry (p := 97) (q := 98) (x := none) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
    · refine I.carry (p := 97) (q := 100) (x := none) (w := none) (ex := [31]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
      · rw [ob_pap1]
        intro _ ho j hj
        by_cases e : j = (s.cpu 0).l "i"
        · rw [e, ← hps, ← hpe]; omega
        · exact hpap ho j (by omega)
  · have h' : I 98 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 98
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have halst := h'.alst (by decide)
    have halen := h'.alen (by decide)
    have hlost := h'.lost (by decide)
    have hhien := h'.hien (by decide)
    have hm0 := h'.m0 (by decide)
    have hm1 := h'.m1 (by decide)
    have hwhole := h'.whole (by decide)
    have ha3 := h'.a3 (by decide)
    have hb3 := h'.b3 (by decide)
    have hplt := h'.plt (by decide)
    have hpn := h'.pn (by decide)
    have hpil := h'.pil (by decide)
    have hpap := h'.pap (by decide)
    have hpin := h'.pin (by decide)
    have hps := h'.ps (by decide)
    have hpe := h'.pe (by decide)
    have hzb := h'.zb (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 98) (q := 99) (x := (some "ov")) (w := none) (ex := [30]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
    · rw [ob_pov]
      bclose hpov
  · have h' : I 99 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 99
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have halst := h'.alst (by decide)
    have halen := h'.alen (by decide)
    have hlost := h'.lost (by decide)
    have hhien := h'.hien (by decide)
    have hm0 := h'.m0 (by decide)
    have hm1 := h'.m1 (by decide)
    have hwhole := h'.whole (by decide)
    have ha3 := h'.a3 (by decide)
    have hb3 := h'.b3 (by decide)
    have hplt := h'.plt (by decide)
    have hpn := h'.pn (by decide)
    have hpil := h'.pil (by decide)
    have hpin := h'.pin (by decide)
    have hpov := h'.pov (by decide)
    have hzb := h'.zb (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 99) (q := 100) (x := none) (w := none) (ex := [31]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
    · rw [ob_pap1]
      bclose hpap1
  · have h' : I 100 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 100
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have halst := h'.alst (by decide)
    have halen := h'.alen (by decide)
    have hlost := h'.lost (by decide)
    have hhien := h'.hien (by decide)
    have hm0 := h'.m0 (by decide)
    have hm1 := h'.m1 (by decide)
    have hwhole := h'.whole (by decide)
    have ha3 := h'.a3 (by decide)
    have hb3 := h'.b3 (by decide)
    have hplt := h'.plt (by decide)
    have hpn := h'.pn (by decide)
    have hpil := h'.pil (by decide)
    have hpin := h'.pin (by decide)
    have hpap1 := h'.pap1 (by decide)
    have hzb := h'.zb (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 100) (q := 101) (x := (some "i")) (w := none) (ex := [25, 26]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, ?_, trivial⟩
    · rw [ob_pil]
      bclose hpil
    · rw [ob_pap]
      intro _; simpa [upd_apply] using hpap1
  · have h' : I 101 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 101
    bexec1 hp
    bexec2
    refine I.carry (p := 101) (q := 94) (x := none) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 102 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 102
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have halst := h'.alst (by decide)
    have halen := h'.alen (by decide)
    have hlost := h'.lost (by decide)
    have hhien := h'.hien (by decide)
    have hm0 := h'.m0 (by decide)
    have hm1 := h'.m1 (by decide)
    have hwhole := h'.whole (by decide)
    have ha3 := h'.a3 (by decide)
    have hb3 := h'.b3 (by decide)
    have hplt := h'.plt (by decide)
    have hpn := h'.pn (by decide)
    have hpapn := h'.papn (by decide)
    have hzb := h'.zb (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    refine I_ite ?_ ?_ <;> intro hc <;> btest <;> bexec2
    · refine I.carry (p := 102) (q := 103) (x := none) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
    · refine I.carry (p := 102) (q := 105) (x := none) (w := none) (ex := [33]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
      · rw [ob_pov0]
        bclose hpov0
  · have h' : I 103 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 103
    bexec1 hp
    bexec2
    refine I.carry (p := 103) (q := 104) (x := none) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 104 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 104
    bexec1 hp
    bexec2
    refine I.carry (p := 104) (q := 118) (x := none) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 105 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 105
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have halst := h'.alst (by decide)
    have halen := h'.alen (by decide)
    have hlost := h'.lost (by decide)
    have hhien := h'.hien (by decide)
    have hm0 := h'.m0 (by decide)
    have hm1 := h'.m1 (by decide)
    have hwhole := h'.whole (by decide)
    have ha3 := h'.a3 (by decide)
    have hb3 := h'.b3 (by decide)
    have hplt := h'.plt (by decide)
    have hpn := h'.pn (by decide)
    have hpapn := h'.papn (by decide)
    have hpov0 := h'.pov0 (by decide)
    have hzb := h'.zb (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    refine I_ite ?_ ?_ <;> intro hc <;> btest <;> bexec2
    · refine I.carry (p := 105) (q := 106) (x := none) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
    · refine I.carry (p := 105) (q := 108) (x := none) (w := none) (ex := [34]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
      · rw [ob_pfull]
        intro _; have := hregs.cap; omega
  · have h' : I 106 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 106
    bexec1 hp
    bexec2
    refine I.carry (p := 106) (q := 107) (x := none) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 107 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 107
    bexec1 hp
    bexec2
    refine I.carry (p := 107) (q := 118) (x := none) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · omega

set_option maxHeartbeats 8000000 in
theorem w10 (s : Sys 1) (v : Nat) (h : Inv s) (hlo : 108 ≤ (s.cpu 0).pc) (hhi : (s.cpu 0).pc < 120) :
    Inv (step prog s 0 v) := by
  unfold Inv at h
  pc_cases (s.cpu 0).pc : 108 .. 120 with hp
  · omega
  · have h' : I 108 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 108
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have halst := h'.alst (by decide)
    have halen := h'.alen (by decide)
    have hlost := h'.lost (by decide)
    have hhien := h'.hien (by decide)
    have hm0 := h'.m0 (by decide)
    have hm1 := h'.m1 (by decide)
    have hwhole := h'.whole (by decide)
    have ha3 := h'.a3 (by decide)
    have hb3 := h'.b3 (by decide)
    have hplt := h'.plt (by decide)
    have hpn := h'.pn (by decide)
    have hpapn := h'.papn (by decide)
    have hpov0 := h'.pov0 (by decide)
    have hpfull := h'.pfull (by decide)
    have hzb := h'.zb (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 108) (q := 109) (x := none) (w := (some "rs")) (ex := [0, 32, 35]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, ?_, ?_, trivial⟩
    · rw [ob_regs]
      intro _
      simp [set_name_ne, set_name_eq]
      refine hregs.frame (fun j hj => ?_) (fun j hj => rfl) (Nat.le_refl _)
      simp only [show j ≠ (s.cpu 0).l "n" from by omega, ↓reduceIte]
    · rw [ob_papn]
      intro _ ho j hj
      have := hpapn ho j hj
      simpa [show j ≠ (s.cpu 0).l "n" from by omega] using this
    · rw [ob_prs]
      bclose hprs
  · have h' : I 109 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 109
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have halst := h'.alst (by decide)
    have halen := h'.alen (by decide)
    have hlost := h'.lost (by decide)
    have hhien := h'.hien (by decide)
    have hm0 := h'.m0 (by decide)
    have hm1 := h'.m1 (by decide)
    have hwhole := h'.whole (by decide)
    have ha3 := h'.a3 (by decide)
    have hb3 := h'.b3 (by decide)
    have hplt := h'.plt (by decide)
    have hpn := h'.pn (by decide)
    have hpapn := h'.papn (by decide)
    have hpov0 := h'.pov0 (by decide)
    have hpfull := h'.pfull (by decide)
    have hprs := h'.prs (by decide)
    have hzb := h'.zb (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 109) (q := 110) (x := none) (w := (some "re")) (ex := [0, 32, 36]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, ?_, ?_, trivial⟩
    · rw [ob_regs]
      intro _
      simp [set_name_ne, set_name_eq]
      refine hregs.frame (fun j hj => rfl) (fun j hj => ?_) (Nat.le_refl _)
      simp only [show j ≠ (s.cpu 0).l "n" from by omega, ↓reduceIte]
    · rw [ob_papn]
      intro _ ho j hj
      have := hpapn ho j hj
      simpa [show j ≠ (s.cpu 0).l "n" from by omega] using this
    · rw [ob_pre]
      bclose hpre
  · have h' : I 110 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 110
    bexec1 hp
    bexec2
    refine I.carry (p := 110) (q := 111) (x := (some "d")) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 111 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 111
    bexec1 hp
    bexec2
    refine I.carry (p := 111) (q := 112) (x := (some "tt")) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 112 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 112
    bexec1 hp
    bexec2
    refine I.carry (p := 112) (q := 113) (x := none) (w := (some "total")) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 113 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 113
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have halst := h'.alst (by decide)
    have halen := h'.alen (by decide)
    have hlost := h'.lost (by decide)
    have hhien := h'.hien (by decide)
    have hm0 := h'.m0 (by decide)
    have hm1 := h'.m1 (by decide)
    have hwhole := h'.whole (by decide)
    have ha3 := h'.a3 (by decide)
    have hb3 := h'.b3 (by decide)
    have hplt := h'.plt (by decide)
    have hpn := h'.pn (by decide)
    have hpapn := h'.papn (by decide)
    have hpov0 := h'.pov0 (by decide)
    have hpfull := h'.pfull (by decide)
    have hprs := h'.prs (by decide)
    have hpre := h'.pre (by decide)
    have hzb := h'.zb (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 113) (q := 114) (x := (some "mx")) (w := none) (ex := [37]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
    · rw [ob_pmx]
      bclose hpmx
  · have h' : I 114 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 114
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have halst := h'.alst (by decide)
    have halen := h'.alen (by decide)
    have hlost := h'.lost (by decide)
    have hhien := h'.hien (by decide)
    have hm0 := h'.m0 (by decide)
    have hm1 := h'.m1 (by decide)
    have hwhole := h'.whole (by decide)
    have ha3 := h'.a3 (by decide)
    have hb3 := h'.b3 (by decide)
    have hplt := h'.plt (by decide)
    have hpn := h'.pn (by decide)
    have hpapn := h'.papn (by decide)
    have hpov0 := h'.pov0 (by decide)
    have hpfull := h'.pfull (by decide)
    have hprs := h'.prs (by decide)
    have hpre := h'.pre (by decide)
    have hpmx := h'.pmx (by decide)
    have hzb := h'.zb (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    refine I_ite ?_ ?_ <;> intro hc <;> btest <;> bexec2
    · refine I.carry (p := 114) (q := 115) (x := none) (w := none) (ex := [38]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
      · rw [ob_pmxlt]
        bclose hpmxlt
    · refine I.carry (p := 114) (q := 117) (x := none) (w := none) (ex := [39]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
      · rw [ob_pmxb]
        bclose hpmxb
  · have h' : I 115 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 115
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have halst := h'.alst (by decide)
    have halen := h'.alen (by decide)
    have hlost := h'.lost (by decide)
    have hhien := h'.hien (by decide)
    have hm0 := h'.m0 (by decide)
    have hm1 := h'.m1 (by decide)
    have hwhole := h'.whole (by decide)
    have ha3 := h'.a3 (by decide)
    have hb3 := h'.b3 (by decide)
    have hplt := h'.plt (by decide)
    have hpn := h'.pn (by decide)
    have hpapn := h'.papn (by decide)
    have hpov0 := h'.pov0 (by decide)
    have hpfull := h'.pfull (by decide)
    have hprs := h'.prs (by decide)
    have hpre := h'.pre (by decide)
    have hpmx := h'.pmx (by decide)
    have hpmxlt := h'.pmxlt (by decide)
    have hzb := h'.zb (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 115) (q := 116) (x := none) (w := (some "maxend")) (ex := [0, 39]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, ?_, trivial⟩
    · rw [ob_regs]
      intro _
      simp [set_name_ne]
      exact hregs.frame (fun _ _ => rfl) (fun _ _ => rfl) (by omega)
    · rw [ob_pmxb]
      bclose hpmxb
  · have h' : I 116 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 116
    bexec1 hp
    bexec2
    refine I.carry (p := 116) (q := 117) (x := none) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 117 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 117
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have halst := h'.alst (by decide)
    have halen := h'.alen (by decide)
    have hlost := h'.lost (by decide)
    have hhien := h'.hien (by decide)
    have hm0 := h'.m0 (by decide)
    have hm1 := h'.m1 (by decide)
    have hwhole := h'.whole (by decide)
    have ha3 := h'.a3 (by decide)
    have hb3 := h'.b3 (by decide)
    have hplt := h'.plt (by decide)
    have hpn := h'.pn (by decide)
    have hpapn := h'.papn (by decide)
    have hpov0 := h'.pov0 (by decide)
    have hpfull := h'.pfull (by decide)
    have hprs := h'.prs (by decide)
    have hpre := h'.pre (by decide)
    have hpmxb := h'.pmxb (by decide)
    have hzb := h'.zb (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 117) (q := 118) (x := none) (w := (some "nreg")) (ex := [0]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
    · rw [ob_regs]
      intro _
      simp [set_name_ne]
      have hr : Regs (s.g "rs") (s.g "re") (s.g "maxend" 0) (s.g "ms" 0) (s.g "me" 0) ((s.cpu 0).l "n") := by
        rw [hpn]; exact hregs
      exact hr.push hpfull (by rw [hprs, hpre]; omega)
        (fun j hj => by have := hpapn hpov0 j hj; rw [hprs, hpre]; omega)
        (fun hm => by rw [hprs, hpre]; omega)
  · have h' : I 118 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 118
    bexec1 hp
    bexec2
    refine I.carry (p := 118) (q := 119) (x := none) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 119 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 119
    bexec1 hp
    bexec2
    refine I.carry (p := 119) (q := 120) (x := (some "go")) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · omega

set_option maxHeartbeats 8000000 in
theorem w11 (s : Sys 1) (v : Nat) (h : Inv s) (hlo : 120 ≤ (s.cpu 0).pc) (hhi : (s.cpu 0).pc < 132) :
    Inv (step prog s 0 v) := by
  unfold Inv at h
  pc_cases (s.cpu 0).pc : 120 .. 132 with hp
  · omega
  · have h' : I 120 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 120
    bexec1 hp
    bexec2
    refine I.carry (p := 120) (q := 8) (x := none) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 121 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 121
    bexec1 hp
    bexec2
    refine I.carry (p := 121) (q := 122) (x := (some "x")) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 122 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 122
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have hzb := h'.zb (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 122) (q := 123) (x := (some "ke")) (w := none) (ex := [42, 43]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, ?_, trivial⟩
    · rw [ob_ke]
      bclose hke
    · rw [ob_bok]
      intro _; unfold BumpOK; intro hb; exact absurd hzb.1 hb
  · have h' : I 123 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 123
    bexec1 hp
    bexec2
    refine I.carry (p := 123) (q := 124) (x := (some "i")) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 124 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 124
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have hke := h'.ke (by decide)
    have hbok := h'.bok (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 124) (q := 125) (x := (some "n")) (w := none) (ex := [44]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
    · rw [ob_bn_]
      bclose hbn_
  · have h' : I 125 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 125
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have hke := h'.ke (by decide)
    have hbok := h'.bok (by decide)
    have hbn_ := h'.bn_ (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    refine I_ite ?_ ?_ <;> intro hc <;> btest <;> bexec2
    · refine I.carry (p := 125) (q := 126) (x := none) (w := none) (ex := [45]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
      · rw [ob_bi]
        bclose hbi
    · refine I.carry (p := 125) (q := 134) (x := none) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 126 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 126
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have hke := h'.ke (by decide)
    have hbok := h'.bok (by decide)
    have hbn_ := h'.bn_ (by decide)
    have hbi := h'.bi (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 126) (q := 127) (x := (some "s")) (w := none) (ex := [46]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
    · rw [ob_bs]
      bclose hbs
  · have h' : I 127 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 127
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have hke := h'.ke (by decide)
    have hbok := h'.bok (by decide)
    have hbn_ := h'.bn_ (by decide)
    have hbi := h'.bi (by decide)
    have hbs := h'.bs (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 127) (q := 128) (x := (some "e")) (w := none) (ex := [47]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
    · rw [ob_be]
      bclose hbe
  · have h' : I 128 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 128
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have hke := h'.ke (by decide)
    have hbok := h'.bok (by decide)
    have hbn_ := h'.bn_ (by decide)
    have hbi := h'.bi (by decide)
    have hbs := h'.bs (by decide)
    have hbe := h'.be (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    refine I_ite ?_ ?_ <;> intro hc <;> btest <;> bexec2
    · refine I.carry (p := 128) (q := 129) (x := none) (w := none) (ex := [48]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
      · rw [ob_bc]
        bclose hbc
    · refine I.carry (p := 128) (q := 132) (x := none) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 129 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 129
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have hke := h'.ke (by decide)
    have hbok := h'.bok (by decide)
    have hbn_ := h'.bn_ (by decide)
    have hbi := h'.bi (by decide)
    have hbs := h'.bs (by decide)
    have hbe := h'.be (by decide)
    have hbc := h'.bc (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 129) (q := 130) (x := none) (w := (some "bnext")) (ex := [49]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
    · rw [ob_b130]
      bclose hb130
  · have h' : I 130 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 130
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have hke := h'.ke (by decide)
    have hbn_ := h'.bn_ (by decide)
    have hbi := h'.bi (by decide)
    have hbs := h'.bs (by decide)
    have hbe := h'.be (by decide)
    have hbc := h'.bc (by decide)
    have hb130 := h'.b130 (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 130) (q := 131) (x := none) (w := (some "blimit")) (ex := [43]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
    · rw [ob_bok]
      intro _; simp [set_name_ne]; unfold BumpOK; intro _
      exact ⟨by omega, by omega, (s.cpu 0).l "i", by omega, by omega, by omega, by omega⟩
  · have h' : I 131 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 131
    bexec1 hp
    bexec2
    refine I.carry (p := 131) (q := 132) (x := none) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · omega

set_option maxHeartbeats 8000000 in
theorem w12 (s : Sys 1) (v : Nat) (h : Inv s) (hlo : 132 ≤ (s.cpu 0).pc) (hhi : (s.cpu 0).pc < 144) :
    Inv (step prog s 0 v) := by
  unfold Inv at h
  pc_cases (s.cpu 0).pc : 132 .. 144 with hp
  · omega
  · have h' : I 132 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 132
    bexec1 hp
    bexec2
    refine I.carry (p := 132) (q := 133) (x := (some "i")) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 133 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 133
    bexec1 hp
    bexec2
    refine I.carry (p := 133) (q := 125) (x := none) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 134 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 134
    bexec1 hp
    bexec2
    refine I.carry (p := 134) (q := 135) (x := (some "m0")) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 135 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 135
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have hke := h'.ke (by decide)
    have hbok := h'.bok (by decide)
    have hbn_ := h'.bn_ (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 135) (q := 136) (x := (some "m1")) (w := none) (ex := [50]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
    · rw [ob_bm1]
      bclose hbm1
  · have h' : I 136 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 136
    bexec1 hp
    bexec2
    refine I.carry (p := 136) (q := 137) (x := (some "bl")) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 137 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 137
    bexec1 hp
    refine I_ite ?_ ?_ <;> intro hc <;> btest <;> bexec2
    · refine I.carry (p := 137) (q := 138) (x := none) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
    · refine I.carry (p := 137) (q := 149) (x := none) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 138 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 138
    bexec1 hp
    bexec2
    refine I.carry (p := 138) (q := 139) (x := (some "i")) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 139 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 139
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have hke := h'.ke (by decide)
    have hbok := h'.bok (by decide)
    have hbn_ := h'.bn_ (by decide)
    have hbm1 := h'.bm1 (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    refine I_ite ?_ ?_ <;> intro hc <;> btest <;> bexec2
    · refine I.carry (p := 139) (q := 140) (x := none) (w := none) (ex := [45]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
      · rw [ob_bi]
        bclose hbi
    · refine I.carry (p := 139) (q := 148) (x := none) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 140 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 140
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have hke := h'.ke (by decide)
    have hbok := h'.bok (by decide)
    have hbn_ := h'.bn_ (by decide)
    have hbi := h'.bi (by decide)
    have hbm1 := h'.bm1 (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 140) (q := 141) (x := (some "s")) (w := none) (ex := [46]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
    · rw [ob_bs]
      bclose hbs
  · have h' : I 141 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 141
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have hke := h'.ke (by decide)
    have hbok := h'.bok (by decide)
    have hbn_ := h'.bn_ (by decide)
    have hbi := h'.bi (by decide)
    have hbs := h'.bs (by decide)
    have hbm1 := h'.bm1 (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    refine I_ite ?_ ?_ <;> intro hc <;> btest <;> bexec2
    · refine I.carry (p := 141) (q := 142) (x := none) (w := none) (ex := [51]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
      · rw [ob_bsm]
        bclose hbsm
    · refine I.carry (p := 141) (q := 146) (x := none) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 142 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 142
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have hke := h'.ke (by decide)
    have hbok := h'.bok (by decide)
    have hbn_ := h'.bn_ (by decide)
    have hbi := h'.bi (by decide)
    have hbs := h'.bs (by decide)
    have hbm1 := h'.bm1 (by decide)
    have hbsm := h'.bsm (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 142) (q := 143) (x := (some "e")) (w := none) (ex := [47]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
    · rw [ob_be]
      bclose hbe
  · have h' : I 143 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 143
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have hke := h'.ke (by decide)
    have hbok := h'.bok (by decide)
    have hbn_ := h'.bn_ (by decide)
    have hbi := h'.bi (by decide)
    have hbs := h'.bs (by decide)
    have hbe := h'.be (by decide)
    have hbm1 := h'.bm1 (by decide)
    have hbsm := h'.bsm (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 143) (q := 144) (x := none) (w := (some "bnext")) (ex := [52]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
    · rw [ob_b144]
      bclose hb144
  · omega

set_option maxHeartbeats 8000000 in
theorem w13 (s : Sys 1) (v : Nat) (h : Inv s) (hlo : 144 ≤ (s.cpu 0).pc) (hhi : (s.cpu 0).pc < 156) :
    Inv (step prog s 0 v) := by
  unfold Inv at h
  pc_cases (s.cpu 0).pc : 144 .. 156 with hp
  · omega
  · have h' : I 144 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 144
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have hke := h'.ke (by decide)
    have hbn_ := h'.bn_ (by decide)
    have hbi := h'.bi (by decide)
    have hbs := h'.bs (by decide)
    have hbe := h'.be (by decide)
    have hbm1 := h'.bm1 (by decide)
    have hbsm := h'.bsm (by decide)
    have hb144 := h'.b144 (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 144) (q := 145) (x := none) (w := (some "blimit")) (ex := [43]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
    · rw [ob_bok]
      intro _; simp [set_name_ne]; unfold BumpOK; intro _
      have := hregs.ok _ (show (s.cpu 0).l "i" < s.g "nreg" 0 by omega)
      exact ⟨by omega, by omega, (s.cpu 0).l "i", by omega, by omega, by omega, by omega⟩
  · have h' : I 145 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 145
    bexec1 hp
    bexec2
    refine I.carry (p := 145) (q := 146) (x := none) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 146 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 146
    bexec1 hp
    bexec2
    refine I.carry (p := 146) (q := 147) (x := (some "i")) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 147 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 147
    bexec1 hp
    bexec2
    refine I.carry (p := 147) (q := 139) (x := none) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 148 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 148
    bexec1 hp
    bexec2
    refine I.carry (p := 148) (q := 149) (x := none) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 149 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 149
    bexec1 hp
    bexec2
    refine I.carry (p := 149) (q := 150) (x := (some "bl")) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 150 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 150
    bexec1 hp
    refine I_ite ?_ ?_ <;> intro hc <;> btest <;> bexec2
    · refine I.carry (p := 150) (q := 151) (x := none) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
    · refine I.carry (p := 150) (q := 153) (x := none) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 151 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 151
    bexec1 hp
    bexec2
    refine I.carry (p := 151) (q := 152) (x := none) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 152 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 152
    bexec1 hp
    bexec2
    refine I.carry (p := 152) (q := 153) (x := none) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 153 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 153
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have hke := h'.ke (by decide)
    have hbok := h'.bok (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 153) (q := 154) (x := (some "bl")) (w := none) (ex := [53]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
    · rw [ob_bl154]
      bclose hbl154
  · have h' : I 154 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 154
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have hbok := h'.bok (by decide)
    have hbl154 := h'.bl154 (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    refine I_ite ?_ ?_ <;> intro hc <;> btest <;> bexec2
    · refine I.carry (p := 154) (q := 155) (x := none) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
    · refine I.carry (p := 154) (q := 158) (x := none) (w := none) (ex := [54]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
      · rw [ob_live]
        bclose hlive
  · have h' : I 155 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 155
    bexec1 hp
    bexec2
    refine I.carry (p := 155) (q := 156) (x := none) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · omega

set_option maxHeartbeats 8000000 in
theorem w14 (s : Sys 1) (v : Nat) (h : Inv s) (hlo : 156 ≤ (s.cpu 0).pc) (hhi : (s.cpu 0).pc < 168) :
    Inv (step prog s 0 v) := by
  unfold Inv at h
  pc_cases (s.cpu 0).pc : 156 .. 168 with hp
  · omega
  · have h' : I 156 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 156
    bexec1 hp
    bexec2
    refine I.carry (p := 156) (q := 155) (x := none) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 157 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 157
    exact (h'.n157 (by decide)).elim
  · have h' : I 158 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 158
    bexec1 hp
    bexec2
    refine I.carry (p := 158) (q := 159) (x := (some "go")) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 159 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 159
    bexec1 hp
    refine I_ite ?_ ?_ <;> intro hc <;> btest <;> bexec2
    · refine I.carry (p := 159) (q := 160) (x := none) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
    · refine I.carry (p := 159) (q := 173) (x := none) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 160 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 160
    bexec1 hp
    bexec2
    refine I.carry (p := 160) (q := 161) (x := (some "np")) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 161 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 161
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have hbok := h'.bok (by decide)
    have hlive := h'.live (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 161) (q := 162) (x := (some "bn")) (w := none) (ex := [55]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
    · rw [ob_abn]
      bclose habn
  · have h' : I 162 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 162
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have hbok := h'.bok (by decide)
    have hlive := h'.live (by decide)
    have habn := h'.abn (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 162) (q := 163) (x := (some "bl")) (w := none) (ex := [56]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
    · rw [ob_abl]
      bclose habl
  · have h' : I 163 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 163
    bexec1 hp
    bexec2
    refine I.carry (p := 163) (q := 164) (x := (some "p")) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 164 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 164
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have hbok := h'.bok (by decide)
    have hlive := h'.live (by decide)
    have habn := h'.abn (by decide)
    have habl := h'.abl (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 164) (q := 165) (x := (some "w")) (w := none) (ex := [57]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
    · rw [ob_aw]
      bclose haw
  · have h' : I 165 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 165
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have hbok := h'.bok (by decide)
    have hlive := h'.live (by decide)
    have habn := h'.abn (by decide)
    have habl := h'.abl (by decide)
    have haw := h'.aw (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    refine I_ite ?_ ?_ <;> intro hc <;> btest <;> bexec2
    · refine I.carry (p := 165) (q := 166) (x := none) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
    · refine I.carry (p := 165) (q := 168) (x := none) (w := none) (ex := [58]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
      · rw [ob_afit]
        bclose hafit
  · have h' : I 166 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 166
    bexec1 hp
    bexec2
    refine I.carry (p := 166) (q := 167) (x := none) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 167 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 167
    bexec1 hp
    bexec2
    refine I.carry (p := 167) (q := 170) (x := none) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · omega

set_option maxHeartbeats 8000000 in
theorem w15 (s : Sys 1) (v : Nat) (h : Inv s) (hlo : 168 ≤ (s.cpu 0).pc) (hhi : (s.cpu 0).pc < 180) :
    Inv (step prog s 0 v) := by
  unfold Inv at h
  pc_cases (s.cpu 0).pc : 168 .. 180 with hp
  · omega
  · have h' : I 168 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 168
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have hbok := h'.bok (by decide)
    have hlive := h'.live (by decide)
    have habn := h'.abn (by decide)
    have habl := h'.abl (by decide)
    have haw := h'.aw (by decide)
    have hafit := h'.afit (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 168) (q := 169) (x := none) (w := (some "bnext")) (ex := [43]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
    · rw [ob_bok]
      intro _; simp [set_name_ne]; unfold BumpOK; intro hb
      unfold BumpOK at hbok
      obtain ⟨h1, h2, j, hj, h3, h4, h5⟩ := hbok hb
      exact ⟨by omega, by omega, j, hj, by omega, by omega, h5⟩
  · have h' : I 169 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 169
    bexec1 hp
    bexec2
    refine I.carry (p := 169) (q := 170) (x := (some "p")) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 170 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 170
    bexec1 hp
    bexec2
    refine I.carry (p := 170) (q := 171) (x := none) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 171 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 171
    bexec1 hp
    bexec2
    refine I.carry (p := 171) (q := 172) (x := (some "go")) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 172 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 172
    bexec1 hp
    bexec2
    refine I.carry (p := 172) (q := 159) (x := none) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 173 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 173
    bexec1 hp
    bexec2
    refine I.carry (p := 173) (q := 174) (x := (some "fr")) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 174 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 174
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have hbok := h'.bok (by decide)
    have hlive := h'.live (by decide)
    have hfz := h'.fz (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 174) (q := 175) (x := (some "i")) (w := none) (ex := [60]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
    · rw [ob_ri0]
      bclose hri0
  · have h' : I 175 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 175
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have hbok := h'.bok (by decide)
    have hlive := h'.live (by decide)
    have hfz := h'.fz (by decide)
    have hri0 := h'.ri0 (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 175) (q := 176) (x := (some "n")) (w := none) (ex := [61]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
    · rw [ob_rn]
      bclose hrn
  · have h' : I 176 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 176
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have hbok := h'.bok (by decide)
    have hlive := h'.live (by decide)
    have hfz := h'.fz (by decide)
    have hri0 := h'.ri0 (by decide)
    have hrn := h'.rn (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 176) (q := 177) (x := (some "bn")) (w := none) (ex := [62, 63, 65]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, ?_, ?_, trivial⟩
    · rw [ob_rbn]
      bclose hrbn
    · rw [ob_rile]
      bclose hrile
    · rw [ob_rfr]
      intro _; simp [upd_apply]
      exact Fr.zero hfz (fun q ⟨j, hj, _⟩ => by omega)
  · have h' : I 177 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 177
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have hbok := h'.bok (by decide)
    have hlive := h'.live (by decide)
    have hrn := h'.rn (by decide)
    have hrbn := h'.rbn (by decide)
    have hrile := h'.rile (by decide)
    have hrfr := h'.rfr (by decide)
    bexec1 hp
    refine I_ite ?_ ?_ <;> intro hc <;> btest <;> bexec2
    · refine I.carry (p := 177) (q := 178) (x := none) (w := none) (ex := [64]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
      · rw [ob_rilt]
        bclose hrilt
    · refine I.carry (p := 177) (q := 189) (x := none) (w := none) (ex := [75]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
      · rw [ob_rfrn]
        intro _
        have e : (s.cpu 0).l "i" = (s.cpu 0).l "n" := by omega
        rw [← e]; exact hrfr
  · have h' : I 178 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 178
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have hbok := h'.bok (by decide)
    have hlive := h'.live (by decide)
    have hrn := h'.rn (by decide)
    have hrbn := h'.rbn (by decide)
    have hrilt := h'.rilt (by decide)
    have hrfr := h'.rfr (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 178) (q := 179) (x := (some "p")) (w := none) (ex := [66]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
    · rw [ob_rp179]
      bclose hrp179
  · have h' : I 179 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 179
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have hbok := h'.bok (by decide)
    have hlive := h'.live (by decide)
    have hrn := h'.rn (by decide)
    have hrbn := h'.rbn (by decide)
    have hrilt := h'.rilt (by decide)
    have hrfr := h'.rfr (by decide)
    have hrp179 := h'.rp179 (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 179) (q := 180) (x := (some "e")) (w := none) (ex := [67, 68, 69, 72]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, ?_, ?_, ?_, trivial⟩
    · rw [ob_re_]
      bclose hre_
    · rw [ob_rp]
      intro _
      have := hregs.ok _ (show (s.cpu 0).l "i" < s.g "nreg" 0 by omega)
      simp [upd_apply]; omega
    · rw [ob_rple]
      intro _
      have := hregs.ok _ (show (s.cpu 0).l "i" < s.g "nreg" 0 by omega)
      simp [upd_apply]; omega
    · rw [ob_rfrp]
      intro _; simp [upd_apply]
      exact hrfr.congr (fun q _ => ⟨fun h => h.elim id (fun ⟨h1, h2⟩ => by omega), Or.inl⟩)
  · omega

set_option maxHeartbeats 8000000 in
theorem w16 (s : Sys 1) (v : Nat) (h : Inv s) (hlo : 180 ≤ (s.cpu 0).pc) (hhi : (s.cpu 0).pc < 192) :
    Inv (step prog s 0 v) := by
  unfold Inv at h
  pc_cases (s.cpu 0).pc : 180 .. 192 with hp
  · omega
  · have h' : I 180 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 180
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have hbok := h'.bok (by decide)
    have hlive := h'.live (by decide)
    have hrn := h'.rn (by decide)
    have hrbn := h'.rbn (by decide)
    have hrilt := h'.rilt (by decide)
    have hre_ := h'.re_ (by decide)
    have hrp := h'.rp (by decide)
    have hrple := h'.rple (by decide)
    have hrfrp := h'.rfrp (by decide)
    bexec1 hp
    refine I_ite ?_ ?_ <;> intro hc <;> btest <;> bexec2
    · refine I.carry (p := 180) (q := 181) (x := none) (w := none) (ex := [70]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
      · rw [ob_rplt]
        bclose hrplt
    · refine I.carry (p := 180) (q := 187) (x := none) (w := none) (ex := [74]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
      · rw [ob_rfr1]
        intro _
        have e : (s.cpu 0).l "p" = s.g "re" ((s.cpu 0).l "i") := by omega
        exact hrfrp.congr (fun q _ => by rw [Rj_succ, e])
  · have h' : I 181 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 181
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have hbok := h'.bok (by decide)
    have hlive := h'.live (by decide)
    have hrn := h'.rn (by decide)
    have hrbn := h'.rbn (by decide)
    have hrilt := h'.rilt (by decide)
    have hre_ := h'.re_ (by decide)
    have hrp := h'.rp (by decide)
    have hrplt := h'.rplt (by decide)
    have hrfrp := h'.rfrp (by decide)
    bexec1 hp
    refine I_ite ?_ ?_ <;> intro hc <;> btest <;> bexec2
    · refine I.carry (p := 181) (q := 182) (x := none) (w := none) (ex := [71]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
      · rw [ob_rcond]
        bclose hrcond
    · refine I.carry (p := 181) (q := 185) (x := none) (w := none) (ex := [73]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
      · rw [ob_rfrq]
        intro _
        exact hrfrp.skip (by omega) (fun q hq => grow hq hrp.1 hrp.2)
  · have h' : I 182 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 182
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have hbok := h'.bok (by decide)
    have hlive := h'.live (by decide)
    have hrn := h'.rn (by decide)
    have hrbn := h'.rbn (by decide)
    have hrilt := h'.rilt (by decide)
    have hre_ := h'.re_ (by decide)
    have hrp := h'.rp (by decide)
    have hrplt := h'.rplt (by decide)
    have hrcond := h'.rcond (by decide)
    have hrfrp := h'.rfrp (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 182) (q := 183) (x := (some "_")) (w := (some "freed")) (ex := [73]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
    · rw [ob_rfrq]
      intro _; simp [upd_apply, set_name_ne, set_name_eq]
      refine Fr.free hrfrp hrp.1 hrcond ?_ (fun q hq => grow hq hrp.1 hrp.2)
      rintro (⟨j, hj, h1, h2⟩ | ⟨h1, h2⟩)
      · have := hregs.apart j _ (by omega) (show (s.cpu 0).l "i" < s.g "nreg" 0 by omega) (by omega)
        omega
      · omega
  · have h' : I 183 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 183
    bexec1 hp
    bexec2
    refine I.carry (p := 183) (q := 184) (x := (some "fr")) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 184 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 184
    bexec1 hp
    bexec2
    refine I.carry (p := 184) (q := 185) (x := none) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 185 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 185
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have hbok := h'.bok (by decide)
    have hlive := h'.live (by decide)
    have hrn := h'.rn (by decide)
    have hrbn := h'.rbn (by decide)
    have hrilt := h'.rilt (by decide)
    have hre_ := h'.re_ (by decide)
    have hrp := h'.rp (by decide)
    have hrplt := h'.rplt (by decide)
    have hrfrq := h'.rfrq (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 185) (q := 186) (x := (some "p")) (w := none) (ex := [68, 69, 72]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, ?_, ?_, trivial⟩
    · rw [ob_rp]
      bclose hrp
    · rw [ob_rple]
      intro _
      have := hregs.ok _ (show (s.cpu 0).l "i" < s.g "nreg" 0 by omega)
      simp [upd_apply]; omega
    · rw [ob_rfrp]
      bclose hrfrp
  · have h' : I 186 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 186
    bexec1 hp
    bexec2
    refine I.carry (p := 186) (q := 180) (x := none) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 187 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 187
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have hbok := h'.bok (by decide)
    have hlive := h'.live (by decide)
    have hrn := h'.rn (by decide)
    have hrbn := h'.rbn (by decide)
    have hrilt := h'.rilt (by decide)
    have hrfr1 := h'.rfr1 (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 187) (q := 188) (x := (some "i")) (w := none) (ex := [63, 65]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, ?_, trivial⟩
    · rw [ob_rile]
      bclose hrile
    · rw [ob_rfr]
      bclose hrfr
  · have h' : I 188 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 188
    bexec1 hp
    bexec2
    refine I.carry (p := 188) (q := 177) (x := none) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 189 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 189
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have hbok := h'.bok (by decide)
    have hlive := h'.live (by decide)
    have hrn := h'.rn (by decide)
    have hrbn := h'.rbn (by decide)
    have hrfrn := h'.rfrn (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 189) (q := 190) (x := none) (w := (some "blimit")) (ex := [76]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
    · rw [ob_closed]
      intro _; simp [set_name_ne]
      exact ⟨hrbn, by rw [← hrbn, ← hrn]; exact hrfrn⟩
  · have h' : I 190 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 190
    bexec1 hp
    bexec2
    refine I.carry (p := 190) (q := 191) (x := none) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 191 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 191
    bexec1 hp
    bexec2
    refine I.carry (p := 191) (q := 192) (x := none) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · omega

set_option maxHeartbeats 8000000 in
theorem w17 (s : Sys 1) (v : Nat) (h : Inv s) (hlo : 192 ≤ (s.cpu 0).pc) (hhi : (s.cpu 0).pc < 204) :
    Inv (step prog s 0 v) := by
  unfold Inv at h
  pc_cases (s.cpu 0).pc : 192 .. 204 with hp
  · omega
  · have h' : I 192 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 192
    bexec1 hp
    bexec2
    refine I.carry (p := 192) (q := 193) (x := (some "np")) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 193 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 193
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have hclosed := h'.closed (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 193) (q := 194) (x := (some "bn")) (w := none) (ex := [55]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
    · rw [ob_abn]
      bclose habn
  · have h' : I 194 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 194
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have habn := h'.abn (by decide)
    have hclosed := h'.closed (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 194) (q := 195) (x := (some "bl")) (w := none) (ex := [56]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
    · rw [ob_abl]
      bclose habl
  · have h' : I 195 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 195
    bexec1 hp
    bexec2
    refine I.carry (p := 195) (q := 196) (x := (some "p")) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 196 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 196
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have habn := h'.abn (by decide)
    have habl := h'.abl (by decide)
    have hclosed := h'.closed (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 196) (q := 197) (x := (some "w")) (w := none) (ex := [57]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
    · rw [ob_aw]
      bclose haw
  · have h' : I 197 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 197
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have habn := h'.abn (by decide)
    have habl := h'.abl (by decide)
    have haw := h'.aw (by decide)
    have hclosed := h'.closed (by decide)
    bexec1 hp
    refine I_ite ?_ ?_ <;> intro hc <;> btest <;> bexec2
    · refine I.carry (p := 197) (q := 198) (x := none) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
    · refine I.carry (p := 197) (q := 200) (x := none) (w := none) (ex := [58]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
      · rw [ob_afit]
        bclose hafit
  · have h' : I 198 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 198
    bexec1 hp
    bexec2
    refine I.carry (p := 198) (q := 199) (x := none) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 199 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 199
    bexec1 hp
    bexec2
    refine I.carry (p := 199) (q := 202) (x := none) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 200 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 200
    have hregs := h'.regs
    have halms := h'.alms (by decide)
    have halme := h'.alme (by decide)
    have habn := h'.abn (by decide)
    have habl := h'.abl (by decide)
    have haw := h'.aw (by decide)
    have hafit := h'.afit (by decide)
    have hclosed := h'.closed (by decide)
    bexec1 hp
    bexec2
    refine I.carry (p := 200) (q := 201) (x := none) (w := (some "bnext")) (ex := [76]) (by decide +kernel) h' (by frame_g) (by frame_l) ⟨?_, trivial⟩
    · rw [ob_closed]
      intro _; simp [set_name_ne]
      have e : (s.cpu 0).l "bn" + (s.cpu 0).l "w" = s.g "bnext" 0 := by have := hclosed.1; omega
      rw [e]; exact hclosed
  · have h' : I 201 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 201
    bexec1 hp
    bexec2
    refine I.carry (p := 201) (q := 202) (x := (some "p")) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 202 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 202
    bexec1 hp
    bexec2
    refine I.carry (p := 202) (q := 203) (x := none) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · have h' : I 203 (s.cpu 0).l s.g := by rw [hp] at h; exact h   -- 203
    bexec1 hp
    bexec2
    refine I.carry (p := 203) (q := 191) (x := none) (w := none) (ex := []) (by decide +kernel) h' (by frame_g) (by frame_l) trivial
  · omega

-- END boot_alloc_regen.py: windows

/-- Every step preserves the invariant. -/
theorem inv_step (s : Sys 1) (v : Nat) (h : Inv s) : Inv (step prog s 0 v) := by
  by_cases h204 : 204 ≤ (s.cpu 0).pc
  · step_halted prog prog_eq h (s.cpu 0).pc
  by_cases h12 : (s.cpu 0).pc < 12
  · exact w1 s v h (by omega) h12
  by_cases h24 : (s.cpu 0).pc < 24
  · exact w2 s v h (by omega) h24
  by_cases h36 : (s.cpu 0).pc < 36
  · exact w3 s v h (by omega) h36
  by_cases h48 : (s.cpu 0).pc < 48
  · exact w4 s v h (by omega) h48
  by_cases h60 : (s.cpu 0).pc < 60
  · exact w5 s v h (by omega) h60
  by_cases h72 : (s.cpu 0).pc < 72
  · exact w6 s v h (by omega) h72
  by_cases h84 : (s.cpu 0).pc < 84
  · exact w7 s v h (by omega) h84
  by_cases h96 : (s.cpu 0).pc < 96
  · exact w8 s v h (by omega) h96
  by_cases h108 : (s.cpu 0).pc < 108
  · exact w9 s v h (by omega) h108
  by_cases h120 : (s.cpu 0).pc < 120
  · exact w10 s v h (by omega) h120
  by_cases h132 : (s.cpu 0).pc < 132
  · exact w11 s v h (by omega) h132
  by_cases h144 : (s.cpu 0).pc < 144
  · exact w12 s v h (by omega) h144
  by_cases h156 : (s.cpu 0).pc < 156
  · exact w13 s v h (by omega) h156
  by_cases h168 : (s.cpu 0).pc < 168
  · exact w14 s v h (by omega) h168
  by_cases h180 : (s.cpu 0).pc < 180
  · exact w15 s v h (by omega) h180
  by_cases h192 : (s.cpu 0).pc < 192
  · exact w16 s v h (by omega) h192
  exact w17 s v h (by omega) (by omega)

/-! ## From the start -/

theorem inv_init : Inv (init 1) := by
  show I 0 (fun _ => 0) (fun _ _ => 0)
  constructor <;> first
    | (intro hh; omega)
    | exact Regs.zero
    | (intro _; rfl)
    | (intro _; exact ⟨rfl, rfl⟩)
    | (intro _ _; rfl)

theorem inv_reach {s : Sys 1} (h : Reach prog (init 1) s) : Inv s := by
  induction h with
  | refl => exact inv_init
  | next i v _ ih =>
    have e : i = 0 := Fin.ext (by omega)
    subst e
    exact inv_step _ v ih

/-! ## The theorems -/

/-- The regions are in order at every reachable state: each
non-empty, page-aligned, inside [BOOT_LOW_MEMORY, BOOT_MAP_LIMIT) and
below `maxend` (so its frames are in the frame table); no two
overlap, whatever the map said; none meets the module; at most
BOOT_MAX_REGIONS. -/
theorem regions_ok {s : Sys 1} (h : Reach prog (init 1) s) :
    Regs (s.g "rs") (s.g "re") (s.g "maxend" 0) (s.g "ms" 0) (s.g "me" 0) (s.g "nreg" 0) :=
  (inv_reach h).regs

/-- From its start to the release the bump is at or above
KERNEL_LMA, page-aligned, and inside one region up to that region's
end. -/
theorem bump_inside {s : Sys 1} (h : Reach prog (init 1) s) (hlo : 158 ≤ (s.cpu 0).pc)
    (hhi : (s.cpu 0).pc ≤ 189) :
    1048576 ≤ s.g "bnext" 0 ∧ s.g "bnext" 0 % 4096 = 0 ∧
      ∃ j, j < s.g "nreg" 0 ∧ s.g "rs" j ≤ s.g "bnext" 0 ∧ s.g "bnext" 0 ≤ s.g "re" j ∧
        s.g "re" j = s.g "blimit" 0 :=
  (inv_reach h).bok (by omega) ((inv_reach h).live (by omega))

/-- An allocation (at the store that makes it, pc 168): its pages
`[bn, bn + w)` begin at the bump, are whole pages at or above
KERNEL_LMA inside one region, and no page has been freed. -/
theorem bump_grant {s : Sys 1} (h : Reach prog (init 1) s) (hp : (s.cpu 0).pc = 168) :
    (s.cpu 0).l "bn" = s.g "bnext" 0 ∧ (s.cpu 0).l "w" = (s.cpu 0).l "np" * 4096 ∧
      1048576 ≤ (s.cpu 0).l "bn" ∧ (s.cpu 0).l "bn" % 4096 = 0 ∧
      (∃ j, j < s.g "nreg" 0 ∧ s.g "rs" j ≤ (s.cpu 0).l "bn" ∧
        (s.cpu 0).l "bn" + (s.cpu 0).l "w" ≤ s.g "re" j) ∧
      ∀ q, s.g "freed" q = 0 := by
  have hi := inv_reach h
  have habn := hi.abn (by omega)
  have habl := hi.abl (by omega)
  have hfit := hi.afit (by omega)
  obtain ⟨h1, h2, j, hj, h3, h4, h5⟩ := hi.bok (by omega) (hi.live (by omega))
  exact ⟨habn, hi.aw (by omega), by omega, by omega, ⟨j, hj, by omega, by omega⟩, hi.fz (by omega)⟩

/-- After the release an allocation is of no pages: the store at pc
200 is reached only with `w = 0`. -/
theorem late_empty {s : Sys 1} (h : Reach prog (init 1) s) (hp : (s.cpu 0).pc = 200) :
    (s.cpu 0).l "w" = 0 := by
  have hi := inv_reach h
  have habn := hi.abn (by omega)
  have habl := hi.abl (by omega)
  have hfit := hi.afit (by omega)
  have := (hi.closed (by omega)).1
  omega

theorem Fr.cases {fd : Nat → Nat} {bn : Nat} {R : Nat → Prop} (h : Fr fd bn R) (q : Nat) :
    fd q = 0 ∨ (fd q = 1 ∧ q % 4096 = 0 ∧ ¬(1048576 ≤ q ∧ q < bn) ∧ R q) := by
  by_cases hq : q % 4096 = 0 ∧ ¬(1048576 ≤ q ∧ q < bn) ∧ R q
  · exact Or.inr ⟨(h q).1 hq, hq⟩
  · exact Or.inl ((h q).2 hq)

/-- A page is not freed, or is freed once and is a page-aligned
address of a region outside [KERNEL_LMA, bnext). -/
theorem freed_cases {s : Sys 1} (hi : Inv s) (q : Nat) :
    s.g "freed" q = 0 ∨ (s.g "freed" q = 1 ∧ q % 4096 = 0 ∧
      ¬(1048576 ≤ q ∧ q < s.g "bnext" 0) ∧
      ∃ j, j < s.g "nreg" 0 ∧ s.g "rs" j ≤ q ∧ q < s.g "re" j) := by
  unfold Inv at hi
  by_cases c0 : (s.cpu 0).pc ≤ 176
  · exact Or.inl (hi.fz c0 q)
  by_cases c9 : 190 ≤ (s.cpu 0).pc
  · exact (hi.closed c9).2.cases q
  have hbn := hi.rbn (by omega)
  have hn := hi.rn (by omega)
  by_cases c1 : ((s.cpu 0).pc = 177 ∨ (s.cpu 0).pc = 188)
  · have hile := hi.rile c1
    rcases (hi.rfr (by omega)).cases q with e | ⟨e, a, b, j, hj, r⟩
    · exact Or.inl e
    · exact Or.inr ⟨e, a, by omega, j, by omega, r⟩
  by_cases c2 : (s.cpu 0).pc = 189
  · rcases (hi.rfrn c2).cases q with e | ⟨e, a, b, j, hj, r⟩
    · exact Or.inl e
    · exact Or.inr ⟨e, a, by omega, j, by omega, r⟩
  have hilt := hi.rilt (by omega)
  have hok := hi.regs.ok _ (show (s.cpu 0).l "i" < s.g "nreg" 0 by omega)
  by_cases c3 : (s.cpu 0).pc ≤ 179
  · rcases (hi.rfr (by omega)).cases q with e | ⟨e, a, b, j, hj, r⟩
    · exact Or.inl e
    · exact Or.inr ⟨e, a, by omega, j, by omega, r⟩
  by_cases c4 : (s.cpu 0).pc = 187
  · rcases (hi.rfr1 c4).cases q with e | ⟨e, a, b, j, hj, r⟩
    · exact Or.inl e
    · exact Or.inr ⟨e, a, by omega, j, by omega, r⟩
  have he := hi.re_ (by omega)
  have hpp := hi.rp (by omega)
  by_cases c5 : (183 ≤ (s.cpu 0).pc ∧ (s.cpu 0).pc ≤ 185)
  · have hlt := hi.rplt (by omega)
    rcases (hi.rfrq c5).cases q with e | ⟨e, a, b, ⟨j, hj, r⟩ | ⟨r1, r2⟩⟩
    · exact Or.inl e
    · exact Or.inr ⟨e, a, by omega, j, by omega, r⟩
    · exact Or.inr ⟨e, a, by omega, _, by omega, r1, by omega⟩
  · have hle : (s.cpu 0).l "p" ≤ (s.cpu 0).l "e" := by
      by_cases c6 : ((s.cpu 0).pc = 180 ∨ (s.cpu 0).pc = 186)
      · exact hi.rple c6
      · have := hi.rplt (by omega); omega
    rcases (hi.rfrp (by omega)).cases q with e | ⟨e, a, b, ⟨j, hj, r⟩ | ⟨r1, r2⟩⟩
    · exact Or.inl e
    · exact Or.inr ⟨e, a, by omega, j, by omega, r⟩
    · exact Or.inr ⟨e, a, by omega, _, by omega, r1, by omega⟩

/-- No page is given to the frame allocator twice. -/
theorem freed_once {s : Sys 1} (h : Reach prog (init 1) s) (q : Nat) : s.g "freed" q ≤ 1 := by
  rcases freed_cases (inv_reach h) q with e | ⟨e, -⟩ <;> omega

/-- A page given to the frame allocator is a page-aligned address of
a recorded region, so not of the module; it is outside
[KERNEL_LMA, bnext), so not of the image or of a boot allocation; and
it is below `maxend`, so its frame is in the frame table. -/
theorem freed_usable {s : Sys 1} (h : Reach prog (init 1) s) {q : Nat}
    (hq : s.g "freed" q ≠ 0) :
    q % 4096 = 0 ∧ ¬(1048576 ≤ q ∧ q < s.g "bnext" 0) ∧ q < s.g "maxend" 0 ∧
      ¬(s.g "ms" 0 < s.g "me" 0 ∧ s.g "ms" 0 ≤ q ∧ q < s.g "me" 0) ∧
      ∃ j, j < s.g "nreg" 0 ∧ s.g "rs" j ≤ q ∧ q < s.g "re" j := by
  rcases freed_cases (inv_reach h) q with e | ⟨-, a, b, j, hj, r1, r2⟩
  · exact absurd e hq
  · have hr := regions_ok h
    have := hr.ok j hj
    refine ⟨a, b, by omega, fun ⟨m1, m2, m3⟩ => ?_, j, hj, r1, r2⟩
    have := hr.mod m1 j hj
    omega

/-- The release is complete: once it is done, every page-aligned
address of a region outside [KERNEL_LMA, bnext) has been given to the
frame allocator, and the bump is closed. -/
theorem release_complete {s : Sys 1} (h : Reach prog (init 1) s) (hp : 190 ≤ (s.cpu 0).pc)
    {q j : Nat} (hq : q % 4096 = 0) (hb : ¬(1048576 ≤ q ∧ q < s.g "bnext" 0))
    (hj : j < s.g "nreg" 0) (h1 : s.g "rs" j ≤ q) (h2 : q < s.g "re" j) :
    s.g "freed" q = 1 ∧ s.g "blimit" 0 = s.g "bnext" 0 :=
  ⟨(((inv_reach h).closed hp).2 q).1 ⟨hq, hb, j, hj, h1, h2⟩, ((inv_reach h).closed hp).1⟩

/-- info: 'MemoryManagement.Boot.regions_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms regions_ok

/-- info: 'MemoryManagement.Boot.bump_inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bump_inside

/-- info: 'MemoryManagement.Boot.bump_grant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bump_grant

/-- info: 'MemoryManagement.Boot.late_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms late_empty

/-- info: 'MemoryManagement.Boot.freed_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms freed_once

/-- info: 'MemoryManagement.Boot.freed_usable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms freed_usable

/-- info: 'MemoryManagement.Boot.release_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms release_complete

end MemoryManagement.Boot
