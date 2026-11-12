-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Tactics
import memory_management.boot_alloc

/-!
# memory_management/boot_alloc_inv.lean

The boot allocator's invariant, its step theorem and the theorems
(the program and what it assumes: boot_alloc.lean). One CPU, so the
invariant is an assertion at each pc: `I pc l g`, one clause per
fact, each guarded by the pcs it holds at. The step theorem takes
every clause in force at the old pc as a hypothesis (`pull`), runs
the instruction (`bexec`) and closes each clause at the new pc:
out of force, unchanged, or arithmetic (`closer`), or by hand where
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
/-- Every clause in force at the pc `hp` names, as a hypothesis `h<clause>`. -/
macro "pull" : tactic =>
  `(tactic| (
      (have hregs := h.regs)
      (try (have hn0 := h.n0 (by omega)))
      (try (have halms := h.alms (by omega)))
      (try (have halme := h.alme (by omega)))
      (try (have hr3 := h.r3 (by omega)))
      (try (have hr6 := h.r6 (by omega)))
      (try (have hr13 := h.r13 (by omega)))
      (try (have halst := h.alst (by omega)))
      (try (have hr15 := h.r15 (by omega)))
      (try (have halen := h.alen (by omega)))
      (try (have hlost := h.lost (by omega)))
      (try (have hhien := h.hien (by omega)))
      (try (have hm0 := h.m0 (by omega)))
      (try (have hm1 := h.m1 (by omega)))
      (try (have hcut := h.cut (by omega)))
      (try (have hwhole := h.whole (by omega)))
      (try (have ha1 := h.a1 (by omega)))
      (try (have hb1 := h.b1 (by omega)))
      (try (have ha2 := h.a2 (by omega)))
      (try (have hb2 := h.b2 (by omega)))
      (try (have ha3 := h.a3 (by omega)))
      (try (have hb3 := h.b3 (by omega)))
      (try (have hplt := h.plt (by omega)))
      (try (have hpn := h.pn (by omega)))
      (try (have hpi0 := h.pi0 (by omega)))
      (try (have hpil := h.pil (by omega)))
      (try (have hpap := h.pap (by omega)))
      (try (have hpin := h.pin (by omega)))
      (try (have hps := h.ps (by omega)))
      (try (have hpe := h.pe (by omega)))
      (try (have hpov := h.pov (by omega)))
      (try (have hpap1 := h.pap1 (by omega)))
      (try (have hpapn := h.papn (by omega)))
      (try (have hpov0 := h.pov0 (by omega)))
      (try (have hpfull := h.pfull (by omega)))
      (try (have hprs := h.prs (by omega)))
      (try (have hpre := h.pre (by omega)))
      (try (have hpmx := h.pmx (by omega)))
      (try (have hpmxlt := h.pmxlt (by omega)))
      (try (have hpmxb := h.pmxb (by omega)))
      (try (have hn157 := h.n157 (by omega)))
      (try (have hzb := h.zb (by omega)))
      (try (have hke := h.ke (by omega)))
      (try (have hbok := h.bok (by omega)))
      (try (have hbn_ := h.bn_ (by omega)))
      (try (have hbi := h.bi (by omega)))
      (try (have hbs := h.bs (by omega)))
      (try (have hbe := h.be (by omega)))
      (try (have hbc := h.bc (by omega)))
      (try (have hb130 := h.b130 (by omega)))
      (try (have hbm1 := h.bm1 (by omega)))
      (try (have hbsm := h.bsm (by omega)))
      (try (have hb144 := h.b144 (by omega)))
      (try (have hbl154 := h.bl154 (by omega)))
      (try (have hlive := h.live (by omega)))
      (try (have habn := h.abn (by omega)))
      (try (have habl := h.abl (by omega)))
      (try (have haw := h.aw (by omega)))
      (try (have hafit := h.afit (by omega)))
      (try (have hfz := h.fz (by omega)))
      (try (have hri0 := h.ri0 (by omega)))
      (try (have hrn := h.rn (by omega)))
      (try (have hrbn := h.rbn (by omega)))
      (try (have hrile := h.rile (by omega)))
      (try (have hrilt := h.rilt (by omega)))
      (try (have hrfr := h.rfr (by omega)))
      (try (have hrp179 := h.rp179 (by omega)))
      (try (have hre_ := h.re_ (by omega)))
      (try (have hrp := h.rp (by omega)))
      (try (have hrple := h.rple (by omega)))
      (try (have hrplt := h.rplt (by omega)))
      (try (have hrcond := h.rcond (by omega)))
      (try (have hrfrp := h.rfrp (by omega)))
      (try (have hrfrq := h.rfrq (by omega)))
      (try (have hrfr1 := h.rfr1 (by omega)))
      (try (have hrfrn := h.rfrn (by omega)))
      (try (have hclosed := h.closed (by omega)))
      ))

set_option hygiene false in
/-- Each clause still open: out of force at the new pc, left as it
was by the step, or arithmetic from the clauses in force. -/
macro "closer" : tactic =>
  `(tactic| (
      (try (case regs => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using hregs)
        | (simpa [upd_apply, set_name_ne] using hregs)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      (try (case n0 => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using hn0)
        | (simpa [upd_apply, set_name_ne] using hn0)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      (try (case alms => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using halms)
        | (simpa [upd_apply, set_name_ne] using halms)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      (try (case alme => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using halme)
        | (simpa [upd_apply, set_name_ne] using halme)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      (try (case r3 => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using hr3)
        | (simpa [upd_apply, set_name_ne] using hr3)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      (try (case r6 => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using hr6)
        | (simpa [upd_apply, set_name_ne] using hr6)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      (try (case r13 => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using hr13)
        | (simpa [upd_apply, set_name_ne] using hr13)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      (try (case alst => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using halst)
        | (simpa [upd_apply, set_name_ne] using halst)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      (try (case r15 => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using hr15)
        | (simpa [upd_apply, set_name_ne] using hr15)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      (try (case alen => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using halen)
        | (simpa [upd_apply, set_name_ne] using halen)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      (try (case lost => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using hlost)
        | (simpa [upd_apply, set_name_ne] using hlost)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      (try (case hien => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using hhien)
        | (simpa [upd_apply, set_name_ne] using hhien)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      (try (case m0 => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using hm0)
        | (simpa [upd_apply, set_name_ne] using hm0)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      (try (case m1 => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using hm1)
        | (simpa [upd_apply, set_name_ne] using hm1)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      (try (case cut => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using hcut)
        | (simpa [upd_apply, set_name_ne] using hcut)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      (try (case whole => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using hwhole)
        | (simpa [upd_apply, set_name_ne] using hwhole)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      (try (case a1 => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using ha1)
        | (simpa [upd_apply, set_name_ne] using ha1)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      (try (case b1 => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using hb1)
        | (simpa [upd_apply, set_name_ne] using hb1)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      (try (case a2 => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using ha2)
        | (simpa [upd_apply, set_name_ne] using ha2)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      (try (case b2 => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using hb2)
        | (simpa [upd_apply, set_name_ne] using hb2)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      (try (case a3 => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using ha3)
        | (simpa [upd_apply, set_name_ne] using ha3)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      (try (case b3 => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using hb3)
        | (simpa [upd_apply, set_name_ne] using hb3)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      (try (case plt => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using hplt)
        | (simpa [upd_apply, set_name_ne] using hplt)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      (try (case pn => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using hpn)
        | (simpa [upd_apply, set_name_ne] using hpn)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      (try (case pi0 => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using hpi0)
        | (simpa [upd_apply, set_name_ne] using hpi0)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      (try (case pil => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using hpil)
        | (simpa [upd_apply, set_name_ne] using hpil)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      (try (case pap => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using hpap)
        | (simpa [upd_apply, set_name_ne] using hpap)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      (try (case pin => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using hpin)
        | (simpa [upd_apply, set_name_ne] using hpin)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      (try (case ps => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using hps)
        | (simpa [upd_apply, set_name_ne] using hps)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      (try (case pe => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using hpe)
        | (simpa [upd_apply, set_name_ne] using hpe)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      (try (case pov => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using hpov)
        | (simpa [upd_apply, set_name_ne] using hpov)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      (try (case pap1 => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using hpap1)
        | (simpa [upd_apply, set_name_ne] using hpap1)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      (try (case papn => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using hpapn)
        | (simpa [upd_apply, set_name_ne] using hpapn)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      (try (case pov0 => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using hpov0)
        | (simpa [upd_apply, set_name_ne] using hpov0)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      (try (case pfull => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using hpfull)
        | (simpa [upd_apply, set_name_ne] using hpfull)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      (try (case prs => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using hprs)
        | (simpa [upd_apply, set_name_ne] using hprs)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      (try (case pre => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using hpre)
        | (simpa [upd_apply, set_name_ne] using hpre)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      (try (case pmx => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using hpmx)
        | (simpa [upd_apply, set_name_ne] using hpmx)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      (try (case pmxlt => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using hpmxlt)
        | (simpa [upd_apply, set_name_ne] using hpmxlt)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      (try (case pmxb => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using hpmxb)
        | (simpa [upd_apply, set_name_ne] using hpmxb)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      (try (case n157 => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using hn157)
        | (simpa [upd_apply, set_name_ne] using hn157)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      (try (case zb => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using hzb)
        | (simpa [upd_apply, set_name_ne] using hzb)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      (try (case ke => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using hke)
        | (simpa [upd_apply, set_name_ne] using hke)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      (try (case bok => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using hbok)
        | (simpa [upd_apply, set_name_ne] using hbok)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      (try (case bn_ => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using hbn_)
        | (simpa [upd_apply, set_name_ne] using hbn_)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      (try (case bi => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using hbi)
        | (simpa [upd_apply, set_name_ne] using hbi)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      (try (case bs => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using hbs)
        | (simpa [upd_apply, set_name_ne] using hbs)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      (try (case be => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using hbe)
        | (simpa [upd_apply, set_name_ne] using hbe)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      (try (case bc => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using hbc)
        | (simpa [upd_apply, set_name_ne] using hbc)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      (try (case b130 => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using hb130)
        | (simpa [upd_apply, set_name_ne] using hb130)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      (try (case bm1 => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using hbm1)
        | (simpa [upd_apply, set_name_ne] using hbm1)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      (try (case bsm => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using hbsm)
        | (simpa [upd_apply, set_name_ne] using hbsm)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      (try (case b144 => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using hb144)
        | (simpa [upd_apply, set_name_ne] using hb144)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      (try (case bl154 => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using hbl154)
        | (simpa [upd_apply, set_name_ne] using hbl154)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      (try (case live => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using hlive)
        | (simpa [upd_apply, set_name_ne] using hlive)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      (try (case abn => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using habn)
        | (simpa [upd_apply, set_name_ne] using habn)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      (try (case abl => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using habl)
        | (simpa [upd_apply, set_name_ne] using habl)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      (try (case aw => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using haw)
        | (simpa [upd_apply, set_name_ne] using haw)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      (try (case afit => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using hafit)
        | (simpa [upd_apply, set_name_ne] using hafit)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      (try (case fz => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using hfz)
        | (simpa [upd_apply, set_name_ne] using hfz)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      (try (case ri0 => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using hri0)
        | (simpa [upd_apply, set_name_ne] using hri0)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      (try (case rn => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using hrn)
        | (simpa [upd_apply, set_name_ne] using hrn)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      (try (case rbn => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using hrbn)
        | (simpa [upd_apply, set_name_ne] using hrbn)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      (try (case rile => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using hrile)
        | (simpa [upd_apply, set_name_ne] using hrile)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      (try (case rilt => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using hrilt)
        | (simpa [upd_apply, set_name_ne] using hrilt)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      (try (case rfr => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using hrfr)
        | (simpa [upd_apply, set_name_ne] using hrfr)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      (try (case rp179 => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using hrp179)
        | (simpa [upd_apply, set_name_ne] using hrp179)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      (try (case re_ => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using hre_)
        | (simpa [upd_apply, set_name_ne] using hre_)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      (try (case rp => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using hrp)
        | (simpa [upd_apply, set_name_ne] using hrp)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      (try (case rple => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using hrple)
        | (simpa [upd_apply, set_name_ne] using hrple)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      (try (case rplt => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using hrplt)
        | (simpa [upd_apply, set_name_ne] using hrplt)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      (try (case rcond => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using hrcond)
        | (simpa [upd_apply, set_name_ne] using hrcond)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      (try (case rfrp => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using hrfrp)
        | (simpa [upd_apply, set_name_ne] using hrfrp)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      (try (case rfrq => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using hrfrq)
        | (simpa [upd_apply, set_name_ne] using hrfrq)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      (try (case rfr1 => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using hrfr1)
        | (simpa [upd_apply, set_name_ne] using hrfr1)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      (try (case rfrn => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using hrfrn)
        | (simpa [upd_apply, set_name_ne] using hrfrn)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      (try (case closed => first
        | (intro hh; omega)
        | (intro _; simpa [upd_apply, set_name_ne] using hclosed)
        | (simpa [upd_apply, set_name_ne] using hclosed)
        | (intro _; simp only [upd_apply, set_name_ne, Store.set_def]; simp; omega)
        | (intro _; simp [upd_apply, set_name_ne]; done)))
      ))
/-- A branch, both ways. -/
theorem I_ite {b : Bool} {p q : Nat} {l : String → Nat} {g : Store} (h1 : b = true → I p l g)
    (h2 : ¬ b = true → I q l g) : I (if b = true then p else q) l g := by
  by_cases h : b = true
  · simp only [h, ↓reduceIte]; exact h1 h
  · simp only [h, ↓reduceIte]; exact h2 h

set_option hygiene false in
/-- A step that is not a branch, ready for its clauses. -/
macro "bst " hp:ident : tactic =>
  `(tactic| (pull; bexec1 $hp; bexec2; constructor))

set_option hygiene false in
/-- A branch: both ways, with the test as `hc`, ready for the clauses. -/
macro "bbr " hp:ident : tactic =>
  `(tactic| (pull; bexec1 $hp; refine I_ite ?_ ?_ <;> intro hc <;> btest <;> bexec2 <;> constructor))

set_option hygiene false in
/-- A step with nothing new to say. -/
macro "auto " hp:ident : tactic =>
  `(tactic| (pull; bexec1 $hp; first
      | (refine I_ite ?_ ?_ <;> (intro hc; btest; bexec2; constructor; closer))
      | (bexec2; constructor; closer)))

set_option maxHeartbeats 8000000 in
theorem w1 (s : Sys 1) (v : Nat) (h : Inv s) (hlo : 0 ≤ (s.cpu 0).pc) (hhi : (s.cpu 0).pc < 12) :
    Inv (step prog s 0 v) := by
  unfold Inv at h
  pc_cases (s.cpu 0).pc : 0 .. 12 with hp
  · omega
  · auto hp
  · auto hp
  · auto hp
  · bst hp
    case regs => simp [set_name_ne]; rw [hn0]; exact Regs.zero
    closer
  · auto hp
  · auto hp
  · bst hp
    case regs => simp [set_name_ne]; rw [hn0]; exact Regs.zero
    closer
  · auto hp
  · auto hp
  · auto hp
  · auto hp
  · auto hp
  · omega

set_option maxHeartbeats 8000000 in
theorem w2 (s : Sys 1) (v : Nat) (h : Inv s) (hlo : 12 ≤ (s.cpu 0).pc) (hhi : (s.cpu 0).pc < 24) :
    Inv (step prog s 0 v) := by
  unfold Inv at h
  pc_cases (s.cpu 0).pc : 12 .. 24 with hp
  · omega
  · auto hp
  · auto hp
  · auto hp
  · auto hp
  · auto hp
  · auto hp
  · auto hp
  · auto hp
  · auto hp
  · auto hp
  · auto hp
  · auto hp
  · omega

set_option maxHeartbeats 8000000 in
theorem w3 (s : Sys 1) (v : Nat) (h : Inv s) (hlo : 24 ≤ (s.cpu 0).pc) (hhi : (s.cpu 0).pc < 36) :
    Inv (step prog s 0 v) := by
  unfold Inv at h
  pc_cases (s.cpu 0).pc : 24 .. 36 with hp
  · omega
  · auto hp
  · auto hp
  · auto hp
  · auto hp
  · auto hp
  · auto hp
  · bst hp
    case pap => intro _ _ j hj; simp [upd_apply] at hj; omega
    closer
  · bbr hp
    case refine_2.papn => intro _ ho j hj; exact hpap ho j (by omega)
    closer
    closer
  · auto hp
  · auto hp
  · bbr hp
    case refine_2.pap1 =>
      intro _ ho j hj
      by_cases e : j = (s.cpu 0).l "i"
      · rw [e, ← hps, ← hpe]; omega
      · exact hpap ho j (by omega)
    closer
    closer
  · auto hp
  · omega

set_option maxHeartbeats 8000000 in
theorem w4 (s : Sys 1) (v : Nat) (h : Inv s) (hlo : 36 ≤ (s.cpu 0).pc) (hhi : (s.cpu 0).pc < 48) :
    Inv (step prog s 0 v) := by
  unfold Inv at h
  pc_cases (s.cpu 0).pc : 36 .. 48 with hp
  · omega
  · auto hp
  · bst hp
    case pap => intro _; simpa [upd_apply] using hpap1
    closer
  · auto hp
  · auto hp
  · auto hp
  · auto hp
  · bbr hp
    case refine_2.pfull => intro _; have := hregs.cap; omega
    closer
    closer
  · auto hp
  · auto hp
  · bst hp
    case regs =>
      simp [set_name_ne, set_name_eq]
      refine hregs.frame (fun j hj => ?_) (fun j hj => rfl) (Nat.le_refl _)
      simp only [show j ≠ (s.cpu 0).l "n" from by omega, ↓reduceIte]
    case papn =>
      intro _ ho j hj
      have := hpapn ho j hj
      simpa [show j ≠ (s.cpu 0).l "n" from by omega] using this
    closer
  · bst hp
    case regs =>
      simp [set_name_ne, set_name_eq]
      refine hregs.frame (fun j hj => rfl) (fun j hj => ?_) (Nat.le_refl _)
      simp only [show j ≠ (s.cpu 0).l "n" from by omega, ↓reduceIte]
    case papn =>
      intro _ ho j hj
      have := hpapn ho j hj
      simpa [show j ≠ (s.cpu 0).l "n" from by omega] using this
    closer
  · auto hp
  · omega

set_option maxHeartbeats 8000000 in
theorem w5 (s : Sys 1) (v : Nat) (h : Inv s) (hlo : 48 ≤ (s.cpu 0).pc) (hhi : (s.cpu 0).pc < 60) :
    Inv (step prog s 0 v) := by
  unfold Inv at h
  pc_cases (s.cpu 0).pc : 48 .. 60 with hp
  · omega
  · auto hp
  · auto hp
  · auto hp
  · auto hp
  · bst hp
    case regs =>
      simp [set_name_ne]
      exact hregs.frame (fun _ _ => rfl) (fun _ _ => rfl) (by omega)
    closer
  · auto hp
  · bst hp
    case regs =>
      simp [set_name_ne]
      have hr : Regs (s.g "rs") (s.g "re") (s.g "maxend" 0) (s.g "ms" 0) (s.g "me" 0) ((s.cpu 0).l "n") := by
        rw [hpn]; exact hregs
      exact hr.push hpfull (by rw [hprs, hpre]; omega)
        (fun j hj => by have := hpapn hpov0 j hj; rw [hprs, hpre]; omega)
        (fun hm => by rw [hprs, hpre]; omega)
    closer
  · auto hp
  · auto hp
  · auto hp
  · auto hp
  · auto hp
  · omega

set_option maxHeartbeats 8000000 in
theorem w6 (s : Sys 1) (v : Nat) (h : Inv s) (hlo : 60 ≤ (s.cpu 0).pc) (hhi : (s.cpu 0).pc < 72) :
    Inv (step prog s 0 v) := by
  unfold Inv at h
  pc_cases (s.cpu 0).pc : 60 .. 72 with hp
  · omega
  · auto hp
  · bst hp
    case pap => intro _ _ j hj; simp [upd_apply] at hj; omega
    closer
  · bbr hp
    case refine_2.papn => intro _ ho j hj; exact hpap ho j (by omega)
    closer
    closer
  · auto hp
  · auto hp
  · bbr hp
    case refine_2.pap1 =>
      intro _ ho j hj
      by_cases e : j = (s.cpu 0).l "i"
      · rw [e, ← hps, ← hpe]; omega
      · exact hpap ho j (by omega)
    closer
    closer
  · auto hp
  · auto hp
  · bst hp
    case pap => intro _; simpa [upd_apply] using hpap1
    closer
  · auto hp
  · auto hp
  · auto hp
  · omega

set_option maxHeartbeats 8000000 in
theorem w7 (s : Sys 1) (v : Nat) (h : Inv s) (hlo : 72 ≤ (s.cpu 0).pc) (hhi : (s.cpu 0).pc < 84) :
    Inv (step prog s 0 v) := by
  unfold Inv at h
  pc_cases (s.cpu 0).pc : 72 .. 84 with hp
  · omega
  · auto hp
  · bbr hp
    case refine_2.pfull => intro _; have := hregs.cap; omega
    closer
    closer
  · auto hp
  · auto hp
  · bst hp
    case regs =>
      simp [set_name_ne, set_name_eq]
      refine hregs.frame (fun j hj => ?_) (fun j hj => rfl) (Nat.le_refl _)
      simp only [show j ≠ (s.cpu 0).l "n" from by omega, ↓reduceIte]
    case papn =>
      intro _ ho j hj
      have := hpapn ho j hj
      simpa [show j ≠ (s.cpu 0).l "n" from by omega] using this
    closer
  · bst hp
    case regs =>
      simp [set_name_ne, set_name_eq]
      refine hregs.frame (fun j hj => rfl) (fun j hj => ?_) (Nat.le_refl _)
      simp only [show j ≠ (s.cpu 0).l "n" from by omega, ↓reduceIte]
    case papn =>
      intro _ ho j hj
      have := hpapn ho j hj
      simpa [show j ≠ (s.cpu 0).l "n" from by omega] using this
    closer
  · auto hp
  · auto hp
  · auto hp
  · auto hp
  · auto hp
  · bst hp
    case regs =>
      simp [set_name_ne]
      exact hregs.frame (fun _ _ => rfl) (fun _ _ => rfl) (by omega)
    closer
  · omega

set_option maxHeartbeats 8000000 in
theorem w8 (s : Sys 1) (v : Nat) (h : Inv s) (hlo : 84 ≤ (s.cpu 0).pc) (hhi : (s.cpu 0).pc < 96) :
    Inv (step prog s 0 v) := by
  unfold Inv at h
  pc_cases (s.cpu 0).pc : 84 .. 96 with hp
  · omega
  · auto hp
  · bst hp
    case regs =>
      simp [set_name_ne]
      have hr : Regs (s.g "rs") (s.g "re") (s.g "maxend" 0) (s.g "ms" 0) (s.g "me" 0) ((s.cpu 0).l "n") := by
        rw [hpn]; exact hregs
      exact hr.push hpfull (by rw [hprs, hpre]; omega)
        (fun j hj => by have := hpapn hpov0 j hj; rw [hprs, hpre]; omega)
        (fun hm => by rw [hprs, hpre]; omega)
    closer
  · auto hp
  · auto hp
  · auto hp
  · auto hp
  · auto hp
  · auto hp
  · auto hp
  · bst hp
    case pap => intro _ _ j hj; simp [upd_apply] at hj; omega
    closer
  · bbr hp
    case refine_2.papn => intro _ ho j hj; exact hpap ho j (by omega)
    closer
    closer
  · auto hp
  · omega

set_option maxHeartbeats 8000000 in
theorem w9 (s : Sys 1) (v : Nat) (h : Inv s) (hlo : 96 ≤ (s.cpu 0).pc) (hhi : (s.cpu 0).pc < 108) :
    Inv (step prog s 0 v) := by
  unfold Inv at h
  pc_cases (s.cpu 0).pc : 96 .. 108 with hp
  · omega
  · auto hp
  · bbr hp
    case refine_2.pap1 =>
      intro _ ho j hj
      by_cases e : j = (s.cpu 0).l "i"
      · rw [e, ← hps, ← hpe]; omega
      · exact hpap ho j (by omega)
    closer
    closer
  · auto hp
  · auto hp
  · bst hp
    case pap => intro _; simpa [upd_apply] using hpap1
    closer
  · auto hp
  · auto hp
  · auto hp
  · auto hp
  · bbr hp
    case refine_2.pfull => intro _; have := hregs.cap; omega
    closer
    closer
  · auto hp
  · auto hp
  · omega

set_option maxHeartbeats 8000000 in
theorem w10 (s : Sys 1) (v : Nat) (h : Inv s) (hlo : 108 ≤ (s.cpu 0).pc) (hhi : (s.cpu 0).pc < 120) :
    Inv (step prog s 0 v) := by
  unfold Inv at h
  pc_cases (s.cpu 0).pc : 108 .. 120 with hp
  · omega
  · bst hp
    case regs =>
      simp [set_name_ne, set_name_eq]
      refine hregs.frame (fun j hj => ?_) (fun j hj => rfl) (Nat.le_refl _)
      simp only [show j ≠ (s.cpu 0).l "n" from by omega, ↓reduceIte]
    case papn =>
      intro _ ho j hj
      have := hpapn ho j hj
      simpa [show j ≠ (s.cpu 0).l "n" from by omega] using this
    closer
  · bst hp
    case regs =>
      simp [set_name_ne, set_name_eq]
      refine hregs.frame (fun j hj => rfl) (fun j hj => ?_) (Nat.le_refl _)
      simp only [show j ≠ (s.cpu 0).l "n" from by omega, ↓reduceIte]
    case papn =>
      intro _ ho j hj
      have := hpapn ho j hj
      simpa [show j ≠ (s.cpu 0).l "n" from by omega] using this
    closer
  · auto hp
  · auto hp
  · auto hp
  · auto hp
  · auto hp
  · bst hp
    case regs =>
      simp [set_name_ne]
      exact hregs.frame (fun _ _ => rfl) (fun _ _ => rfl) (by omega)
    closer
  · auto hp
  · bst hp
    case regs =>
      simp [set_name_ne]
      have hr : Regs (s.g "rs") (s.g "re") (s.g "maxend" 0) (s.g "ms" 0) (s.g "me" 0) ((s.cpu 0).l "n") := by
        rw [hpn]; exact hregs
      exact hr.push hpfull (by rw [hprs, hpre]; omega)
        (fun j hj => by have := hpapn hpov0 j hj; rw [hprs, hpre]; omega)
        (fun hm => by rw [hprs, hpre]; omega)
    closer
  · auto hp
  · auto hp
  · omega

set_option maxHeartbeats 8000000 in
theorem w11 (s : Sys 1) (v : Nat) (h : Inv s) (hlo : 120 ≤ (s.cpu 0).pc) (hhi : (s.cpu 0).pc < 132) :
    Inv (step prog s 0 v) := by
  unfold Inv at h
  pc_cases (s.cpu 0).pc : 120 .. 132 with hp
  · omega
  · auto hp
  · auto hp
  · bst hp
    case bok => intro _; unfold BumpOK; intro hb; exact absurd hzb.1 hb
    closer
  · auto hp
  · auto hp
  · auto hp
  · auto hp
  · auto hp
  · auto hp
  · auto hp
  · bst hp
    case bok =>
      intro _; simp [set_name_ne]; unfold BumpOK; intro _
      exact ⟨by omega, by omega, (s.cpu 0).l "i", by omega, by omega, by omega, by omega⟩
    closer
  · auto hp
  · omega

set_option maxHeartbeats 8000000 in
theorem w12 (s : Sys 1) (v : Nat) (h : Inv s) (hlo : 132 ≤ (s.cpu 0).pc) (hhi : (s.cpu 0).pc < 144) :
    Inv (step prog s 0 v) := by
  unfold Inv at h
  pc_cases (s.cpu 0).pc : 132 .. 144 with hp
  · omega
  · auto hp
  · auto hp
  · auto hp
  · auto hp
  · auto hp
  · auto hp
  · auto hp
  · auto hp
  · auto hp
  · auto hp
  · auto hp
  · auto hp
  · omega

set_option maxHeartbeats 8000000 in
theorem w13 (s : Sys 1) (v : Nat) (h : Inv s) (hlo : 144 ≤ (s.cpu 0).pc) (hhi : (s.cpu 0).pc < 156) :
    Inv (step prog s 0 v) := by
  unfold Inv at h
  pc_cases (s.cpu 0).pc : 144 .. 156 with hp
  · omega
  · bst hp
    case bok =>
      intro _; simp [set_name_ne]; unfold BumpOK; intro _
      have := hregs.ok _ (show (s.cpu 0).l "i" < s.g "nreg" 0 by omega)
      exact ⟨by omega, by omega, (s.cpu 0).l "i", by omega, by omega, by omega, by omega⟩
    closer
  · auto hp
  · auto hp
  · auto hp
  · auto hp
  · auto hp
  · auto hp
  · auto hp
  · auto hp
  · auto hp
  · auto hp
  · auto hp
  · omega

set_option maxHeartbeats 8000000 in
theorem w14 (s : Sys 1) (v : Nat) (h : Inv s) (hlo : 156 ≤ (s.cpu 0).pc) (hhi : (s.cpu 0).pc < 168) :
    Inv (step prog s 0 v) := by
  unfold Inv at h
  pc_cases (s.cpu 0).pc : 156 .. 168 with hp
  · omega
  · auto hp
  · pull; exact hn157.elim
  · auto hp
  · auto hp
  · auto hp
  · auto hp
  · auto hp
  · auto hp
  · auto hp
  · auto hp
  · auto hp
  · auto hp
  · omega

set_option maxHeartbeats 8000000 in
theorem w15 (s : Sys 1) (v : Nat) (h : Inv s) (hlo : 168 ≤ (s.cpu 0).pc) (hhi : (s.cpu 0).pc < 180) :
    Inv (step prog s 0 v) := by
  unfold Inv at h
  pc_cases (s.cpu 0).pc : 168 .. 180 with hp
  · omega
  · bst hp
    case bok =>
      intro _; simp [set_name_ne]; unfold BumpOK; intro hb
      unfold BumpOK at hbok
      obtain ⟨h1, h2, j, hj, h3, h4, h5⟩ := hbok hb
      exact ⟨by omega, by omega, j, hj, by omega, by omega, h5⟩
    closer
  · auto hp
  · auto hp
  · auto hp
  · auto hp
  · auto hp
  · auto hp
  · auto hp
  · bst hp
    case rfr =>
      intro _; simp [upd_apply]
      exact Fr.zero hfz (fun q ⟨j, hj, _⟩ => by omega)
    closer
  · bbr hp
    case refine_2.rfrn =>
      intro _
      have e : (s.cpu 0).l "i" = (s.cpu 0).l "n" := by omega
      rw [← e]; exact hrfr
    closer
    closer
  · auto hp
  · bst hp
    case rp =>
      intro _
      have := hregs.ok _ (show (s.cpu 0).l "i" < s.g "nreg" 0 by omega)
      simp [upd_apply]; omega
    case rple =>
      intro _
      have := hregs.ok _ (show (s.cpu 0).l "i" < s.g "nreg" 0 by omega)
      simp [upd_apply]; omega
    case rfrp =>
      intro _; simp [upd_apply]
      exact hrfr.congr (fun q _ => ⟨fun h => h.elim id (fun ⟨h1, h2⟩ => by omega), Or.inl⟩)
    closer
  · omega

set_option maxHeartbeats 8000000 in
theorem w16 (s : Sys 1) (v : Nat) (h : Inv s) (hlo : 180 ≤ (s.cpu 0).pc) (hhi : (s.cpu 0).pc < 192) :
    Inv (step prog s 0 v) := by
  unfold Inv at h
  pc_cases (s.cpu 0).pc : 180 .. 192 with hp
  · omega
  · bbr hp
    case refine_2.rfr1 =>
      intro _
      have e : (s.cpu 0).l "p" = s.g "re" ((s.cpu 0).l "i") := by omega
      exact hrfrp.congr (fun q _ => by rw [Rj_succ, e])
    closer
    closer
  · bbr hp
    case refine_2.rfrq =>
      intro _
      exact hrfrp.skip (by omega) (fun q hq => grow hq hrp.1 hrp.2)
    closer
    closer
  · bst hp
    case rfrq =>
      intro _; simp [upd_apply, set_name_ne, set_name_eq]
      refine Fr.free hrfrp hrp.1 hrcond ?_ (fun q hq => grow hq hrp.1 hrp.2)
      rintro (⟨j, hj, h1, h2⟩ | ⟨h1, h2⟩)
      · have := hregs.apart j _ (by omega) (show (s.cpu 0).l "i" < s.g "nreg" 0 by omega) (by omega)
        omega
      · omega
    closer
  · auto hp
  · auto hp
  · bst hp
    case rple =>
      intro _
      have := hregs.ok _ (show (s.cpu 0).l "i" < s.g "nreg" 0 by omega)
      simp [upd_apply]; omega
    closer
  · auto hp
  · auto hp
  · auto hp
  · bst hp
    case closed =>
      intro _; simp [set_name_ne]
      exact ⟨hrbn, by rw [← hrbn, ← hrn]; exact hrfrn⟩
    closer
  · auto hp
  · auto hp
  · omega

set_option maxHeartbeats 8000000 in
theorem w17 (s : Sys 1) (v : Nat) (h : Inv s) (hlo : 192 ≤ (s.cpu 0).pc) (hhi : (s.cpu 0).pc < 204) :
    Inv (step prog s 0 v) := by
  unfold Inv at h
  pc_cases (s.cpu 0).pc : 192 .. 204 with hp
  · omega
  · auto hp
  · auto hp
  · auto hp
  · auto hp
  · auto hp
  · auto hp
  · auto hp
  · auto hp
  · bst hp
    case closed =>
      intro _; simp [set_name_ne]
      have e : (s.cpu 0).l "bn" + (s.cpu 0).l "w" = s.g "bnext" 0 := by have := hclosed.1; omega
      rw [e]; exact hclosed
    closer
  · auto hp
  · auto hp
  · auto hp
  · omega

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
