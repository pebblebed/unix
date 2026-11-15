-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Tactics
import vm.kva_region
import vm.kva_region_list

/-!
# vm/kva_region_inv.lean

The region allocator's invariant, and its three sections as
sequential runs.

Everything the allocator keeps is written inside one lock's section,
by code with no choice in it. So the invariant does not describe the
lists at each pc of a section. It says:

* outside every section's body, `Stable`: the lists and the clients
  as vm/kva_region_list.lean has them; and
* of a CPU `k` inside a section's body: run alone from here, by the
  section's own instructions on memory and its locals, it reaches
  its release within `m` steps, `m` at most `BODY_MAX`, and `Stable`
  holds there with `k`'s view the one it has at the release (`Wp`,
  `Post`). The run reads and writes only the allocator's words and
  no other CPU can write those, so the clause survives every step of
  another CPU (`Wp.congr`), and a step of `k` itself is the run's
  first (`exec1_step`).

What is left to prove by pc is small: the lock's tickets
(`LockInv`, concurrency/corelock.lean's invariant over this
program), and a handful of facts about the test's locals outside the
sections (`CpuOK`). What is left to prove of the sections is three
sequential theorems, one per section (`donate_run`, `alloc_run`,
`free_run`): from `Stable` at the entry, the run exists, is short,
and ends in `Stable`. The walks are inductions on the list from the
cursor; the straight-line parts are run by `simp`; each ends in one
lemma of vm/kva_region_list.lean. The bound on `m` is the section
bound: seven steps for each extent a walk passes and at most 30
around them, and the list is no longer than the pool.

A client's view (`view`): the run it holds, by pc and locals (the
whole area, for the boot CPU before its first free), and for the
boot CPU the number of records donated. No step outside a section's
body changes a view.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
-- omega over a page's 4096 bytes runs deeper than the default
set_option maxRecDepth 20000

namespace VM.KvaRegion
open Model

/-! ## Roles by pc -/

/-- Inside a section, its release included: donate's, alloc's,
free's. -/
def inCrit (pc : Nat) : Prop := (12 ≤ pc ∧ pc ≤ 15) ∨ (37 ≤ pc ∧ pc ≤ 67) ∨ (88 ≤ pc ∧ pc ≤ 148)
/-- Inside a section's body: before its release. -/
def critBody (pc : Nat) : Prop := (12 ≤ pc ∧ pc ≤ 14) ∨ (37 ≤ pc ∧ pc ≤ 66) ∨ (88 ≤ pc ∧ pc ≤ 147)
/-- At a release. -/
def relPc (pc : Nat) : Prop := pc = 15 ∨ pc = 67 ∨ pc = 148
/-- Holds a ticket: from the fetch-add to the release. -/
def holding (pc : Nat) : Prop := (7 ≤ pc ∧ pc ≤ 15) ∨ (32 ≤ pc ∧ pc ≤ 67) ∨ (83 ≤ pc ∧ pc ≤ 148)
/-- `sv` was just read from `lk_owner`. -/
def freshSv (pc : Nat) : Prop := pc = 8 ∨ pc = 11 ∨ pc = 33 ∨ pc = 36 ∨ pc = 84 ∨ pc = 87
/-- The pcs at which a CPU whose `va` is not 0 holds the run
`(va, npages)`: from alloc's release, or the boot CPU's jump, to the
last instruction of free's body. -/
def heldPc (pc : Nat) : Prop := pc = 24 ∨ (67 ≤ pc ∧ pc ≤ 147)
/-- The bad paths inside a section: a free that meets an extent. -/
def deadPc (pc : Nat) : Prop := pc = 106 ∨ pc = 107 ∨ pc = 113 ∨ pc = 114

instance : DecidablePred critBody := fun pc => by unfold critBody; infer_instance
instance : DecidablePred heldPc := fun pc => by unfold heldPc; infer_instance
instance : DecidablePred deadPc := fun pc => by unfold deadPc; infer_instance

/-- What the allocator's clients see of a CPU. -/
def view (c : Cpu) : View :=
  { hold := if c.id = 0 ∧ c.l "bt" = 0 then some (KBASE, 0x8000000)
            else if heldPc c.pc ∧ c.l "va" ≠ 0 then some (c.l "va", c.l "npages") else none,
    dn := if c.id = 0 then (if 15 ≤ c.pc ∧ c.pc ≤ 17 then c.l "dn" + 1 else c.l "dn") else 0 }

/-- What one CPU's locals satisfy outside the sections' bodies. The
last clause is the four bad paths outside a section, dead. -/
def CpuOK (c : Cpu) : Prop :=
  ((4 ≤ c.pc ∧ c.pc ≤ 11 ∨ 15 ≤ c.pc ∧ c.pc ≤ 17) → c.id = 0 ∧ c.l "dn" < 2098) ∧
  ((5 ≤ c.pc ∧ c.pc ≤ 11 ∨ 15 ≤ c.pc ∧ c.pc ≤ 16) → c.l "e" = c.l "dn" + 1) ∧
  ((21 ≤ c.pc ∧ c.pc ≤ 23) → c.id = 0 ∧ c.l "bt" = 0) ∧
  ((c.pc = 22 ∨ c.pc = 23) → c.l "va" = KBASE) ∧
  (c.pc = 23 → c.l "npages" = 0x8000000) ∧
  ((24 ≤ c.pc ∧ c.pc ≤ 36 ∨ 67 ≤ c.pc ∧ c.pc ≤ 87) → ¬ (c.id = 0 ∧ c.l "bt" = 0)) ∧
  ((27 ≤ c.pc ∧ c.pc ≤ 36) → 1 ≤ c.l "npages") ∧
  ((70 ≤ c.pc ∧ c.pc ≤ 87) → c.l "va" ≠ 0) ∧
  ((75 ≤ c.pc ∧ c.pc ≤ 80) → c.l "len" = c.l "npages" * 4096) ∧
  ((c.pc = 76 ∨ c.pc = 77) → c.l "off" = c.l "va" - KBASE) ∧
  (c.pc = 77 → c.l "room" = 0x8000000000 - c.l "len") ∧
  ((81 ≤ c.pc ∧ c.pc ≤ 87) → c.l "end" = c.l "va" + c.l "npages" * 4096) ∧
  ((c.pc = 28 ∨ c.pc = 29 ∨ c.pc = 72 ∨ c.pc = 73 ∨ c.pc = 78 ∨ c.pc = 79) → False)

/-! ## The program by pc

One lemma per instruction, so a run or a step looks its instruction up
without walking `prog_eq` (generated from it). -/

@[simp] theorem at_0 : prog[0]? = some (.br .tt 152) := by rw [prog_eq]; rfl
@[simp] theorem at_1 : prog[1]? = some (.choose "op" (.lit 2)) := by rw [prog_eq]; rfl
@[simp] theorem at_2 : prog[2]? = some (.br (.eq (.var "op") (.lit 0)) 20) := by rw [prog_eq]; rfl
@[simp] theorem at_3 : prog[3]? = some (.br (.and (.eq .cpu (.lit 0)) (.lt (.var "dn") (.sym "KVA_EXTENTS" 2098))) 19) := by rw [prog_eq]; rfl
@[simp] theorem at_4 : prog[4]? = some (.assign "e" (.add (.var "dn") (.lit 1))) := by rw [prog_eq]; rfl
@[simp] theorem at_5 : prog[5]? = some (.prim "preempt_disable") := by rw [prog_eq]; rfl
@[simp] theorem at_6 : prog[6]? = some (.fetchAdd "tk" (Ref.scalar "lk_next") (.lit 1)) := by rw [prog_eq]; rfl
@[simp] theorem at_7 : prog[7]? = some (.load "sv" (Ref.scalar "lk_owner")) := by rw [prog_eq]; rfl
@[simp] theorem at_8 : prog[8]? = some (.br (.ne (.var "sv") (.var "tk")) 12) := by rw [prog_eq]; rfl
@[simp] theorem at_9 : prog[9]? = some (.prim "pause") := by rw [prog_eq]; rfl
@[simp] theorem at_10 : prog[10]? = some (.load "sv" (Ref.scalar "lk_owner")) := by rw [prog_eq]; rfl
@[simp] theorem at_11 : prog[11]? = some (.jmp 8) := by rw [prog_eq]; rfl
@[simp] theorem at_12 : prog[12]? = some (.load "pf" (Ref.scalar "pool")) := by rw [prog_eq]; rfl
@[simp] theorem at_13 : prog[13]? = some (.store (Ref.at "next" (.var "e")) (.var "pf")) := by rw [prog_eq]; rfl
@[simp] theorem at_14 : prog[14]? = some (.store (Ref.scalar "pool") (.var "e")) := by rw [prog_eq]; rfl
@[simp] theorem at_15 : prog[15]? = some (.fetchAdd "_" (Ref.scalar "lk_owner") (.lit 1)) := by rw [prog_eq]; rfl
@[simp] theorem at_16 : prog[16]? = some (.prim "preempt_enable") := by rw [prog_eq]; rfl
@[simp] theorem at_17 : prog[17]? = some (.assign "dn" (.add (.var "dn") (.lit 1))) := by rw [prog_eq]; rfl
@[simp] theorem at_18 : prog[18]? = some (.jmp 19) := by rw [prog_eq]; rfl
@[simp] theorem at_19 : prog[19]? = some (.jmp 151) := by rw [prog_eq]; rfl
@[simp] theorem at_20 : prog[20]? = some (.br (.and (.eq .cpu (.lit 0)) (.eq (.var "bt") (.lit 0))) 25) := by rw [prog_eq]; rfl
@[simp] theorem at_21 : prog[21]? = some (.assign "va" (.sym "KVA_BASE" 18446603885977010176)) := by rw [prog_eq]; rfl
@[simp] theorem at_22 : prog[22]? = some (.assign "npages" (.sym "KVA_PAGES" 134217728)) := by rw [prog_eq]; rfl
@[simp] theorem at_23 : prog[23]? = some (.assign "bt" (.lit 1)) := by rw [prog_eq]; rfl
@[simp] theorem at_24 : prog[24]? = some (.jmp 69) := by rw [prog_eq]; rfl
@[simp] theorem at_25 : prog[25]? = some (.choose "npages" (.add (.sym "KVA_PAGES" 134217728) (.lit 1))) := by rw [prog_eq]; rfl
@[simp] theorem at_26 : prog[26]? = some (.assign "npages" (.add (.var "npages") (.lit 1))) := by rw [prog_eq]; rfl
@[simp] theorem at_27 : prog[27]? = some (.br (.eq (.var "npages") (.lit 0)) 30) := by rw [prog_eq]; rfl
@[simp] theorem at_28 : prog[28]? = some (.prim "kva_alloc_bad") := by rw [prog_eq]; rfl
@[simp] theorem at_29 : prog[29]? = some (.jmp 30) := by rw [prog_eq]; rfl
@[simp] theorem at_30 : prog[30]? = some (.prim "preempt_disable") := by rw [prog_eq]; rfl
@[simp] theorem at_31 : prog[31]? = some (.fetchAdd "tk" (Ref.scalar "lk_next") (.lit 1)) := by rw [prog_eq]; rfl
@[simp] theorem at_32 : prog[32]? = some (.load "sv" (Ref.scalar "lk_owner")) := by rw [prog_eq]; rfl
@[simp] theorem at_33 : prog[33]? = some (.br (.ne (.var "sv") (.var "tk")) 37) := by rw [prog_eq]; rfl
@[simp] theorem at_34 : prog[34]? = some (.prim "pause") := by rw [prog_eq]; rfl
@[simp] theorem at_35 : prog[35]? = some (.load "sv" (Ref.scalar "lk_owner")) := by rw [prog_eq]; rfl
@[simp] theorem at_36 : prog[36]? = some (.jmp 33) := by rw [prog_eq]; rfl
@[simp] theorem at_37 : prog[37]? = some (.assign "va" (.lit 0)) := by rw [prog_eq]; rfl
@[simp] theorem at_38 : prog[38]? = some (.assign "prev" (.sym "EXTENT_NONE" 0)) := by rw [prog_eq]; rfl
@[simp] theorem at_39 : prog[39]? = some (.assign "hit" (.sym "EXTENT_NONE" 0)) := by rw [prog_eq]; rfl
@[simp] theorem at_40 : prog[40]? = some (.load "e" (Ref.scalar "head")) := by rw [prog_eq]; rfl
@[simp] theorem at_41 : prog[41]? = some (.br (.ne (.var "e") (.sym "EXTENT_NONE" 0)) 50) := by rw [prog_eq]; rfl
@[simp] theorem at_42 : prog[42]? = some (.load "en" (Ref.at "np" (.var "e"))) := by rw [prog_eq]; rfl
@[simp] theorem at_43 : prog[43]? = some (.br (.lt (.var "en") (.var "npages")) 47) := by rw [prog_eq]; rfl
@[simp] theorem at_44 : prog[44]? = some (.assign "prev" (.var "e")) := by rw [prog_eq]; rfl
@[simp] theorem at_45 : prog[45]? = some (.load "e" (Ref.at "next" (.var "e"))) := by rw [prog_eq]; rfl
@[simp] theorem at_46 : prog[46]? = some (.jmp 49) := by rw [prog_eq]; rfl
@[simp] theorem at_47 : prog[47]? = some (.assign "hit" (.var "e")) := by rw [prog_eq]; rfl
@[simp] theorem at_48 : prog[48]? = some (.assign "e" (.sym "EXTENT_NONE" 0)) := by rw [prog_eq]; rfl
@[simp] theorem at_49 : prog[49]? = some (.jmp 41) := by rw [prog_eq]; rfl
@[simp] theorem at_50 : prog[50]? = some (.br (.ne (.var "hit") (.sym "EXTENT_NONE" 0)) 67) := by rw [prog_eq]; rfl
@[simp] theorem at_51 : prog[51]? = some (.load "va" (Ref.at "base" (.var "hit"))) := by rw [prog_eq]; rfl
@[simp] theorem at_52 : prog[52]? = some (.br (.eq (.var "en") (.var "npages")) 62) := by rw [prog_eq]; rfl
@[simp] theorem at_53 : prog[53]? = some (.load "nx" (Ref.at "next" (.var "hit"))) := by rw [prog_eq]; rfl
@[simp] theorem at_54 : prog[54]? = some (.br (.eq (.var "prev") (.sym "EXTENT_NONE" 0)) 57) := by rw [prog_eq]; rfl
@[simp] theorem at_55 : prog[55]? = some (.store (Ref.scalar "head") (.var "nx")) := by rw [prog_eq]; rfl
@[simp] theorem at_56 : prog[56]? = some (.jmp 58) := by rw [prog_eq]; rfl
@[simp] theorem at_57 : prog[57]? = some (.store (Ref.at "next" (.var "prev")) (.var "nx")) := by rw [prog_eq]; rfl
@[simp] theorem at_58 : prog[58]? = some (.load "pf" (Ref.scalar "pool")) := by rw [prog_eq]; rfl
@[simp] theorem at_59 : prog[59]? = some (.store (Ref.at "next" (.var "hit")) (.var "pf")) := by rw [prog_eq]; rfl
@[simp] theorem at_60 : prog[60]? = some (.store (Ref.scalar "pool") (.var "hit")) := by rw [prog_eq]; rfl
@[simp] theorem at_61 : prog[61]? = some (.jmp 64) := by rw [prog_eq]; rfl
@[simp] theorem at_62 : prog[62]? = some (.store (Ref.at "base" (.var "hit")) (.add (.var "va") (.mul (.var "npages") (.sym "PAGE_SIZE" 4096)))) := by rw [prog_eq]; rfl
@[simp] theorem at_63 : prog[63]? = some (.store (Ref.at "np" (.var "hit")) (.sub (.var "en") (.var "npages"))) := by rw [prog_eq]; rfl
@[simp] theorem at_64 : prog[64]? = some (.load "fp" (Ref.scalar "nfree")) := by rw [prog_eq]; rfl
@[simp] theorem at_65 : prog[65]? = some (.store (Ref.scalar "nfree") (.sub (.var "fp") (.var "npages"))) := by rw [prog_eq]; rfl
@[simp] theorem at_66 : prog[66]? = some (.jmp 67) := by rw [prog_eq]; rfl
@[simp] theorem at_67 : prog[67]? = some (.fetchAdd "_" (Ref.scalar "lk_owner") (.lit 1)) := by rw [prog_eq]; rfl
@[simp] theorem at_68 : prog[68]? = some (.prim "preempt_enable") := by rw [prog_eq]; rfl
@[simp] theorem at_69 : prog[69]? = some (.br (.ne (.var "va") (.lit 0)) 151) := by rw [prog_eq]; rfl
@[simp] theorem at_70 : prog[70]? = some (.label "held") := by rw [prog_eq]; rfl
@[simp] theorem at_71 : prog[71]? = some (.br (.or (.eq (.var "npages") (.lit 0)) (.or (.lt (.sym "KVA_PAGES" 134217728) (.var "npages")) (.or (.lt (.var "va") (.sym "KVA_BASE" 18446603885977010176)) (.ne (.mod (.var "va") (.sym "PAGE_SIZE" 4096)) (.lit 0))))) 74) := by rw [prog_eq]; rfl
@[simp] theorem at_72 : prog[72]? = some (.prim "kva_free_bad_run") := by rw [prog_eq]; rfl
@[simp] theorem at_73 : prog[73]? = some (.jmp 74) := by rw [prog_eq]; rfl
@[simp] theorem at_74 : prog[74]? = some (.assign "len" (.mul (.var "npages") (.sym "PAGE_SIZE" 4096))) := by rw [prog_eq]; rfl
@[simp] theorem at_75 : prog[75]? = some (.assign "off" (.sub (.var "va") (.sym "KVA_BASE" 18446603885977010176))) := by rw [prog_eq]; rfl
@[simp] theorem at_76 : prog[76]? = some (.assign "room" (.sub (.sym "KVA_SIZE" 549755813888) (.var "len"))) := by rw [prog_eq]; rfl
@[simp] theorem at_77 : prog[77]? = some (.br (.lt (.var "room") (.var "off")) 80) := by rw [prog_eq]; rfl
@[simp] theorem at_78 : prog[78]? = some (.prim "kva_free_bad_run") := by rw [prog_eq]; rfl
@[simp] theorem at_79 : prog[79]? = some (.jmp 80) := by rw [prog_eq]; rfl
@[simp] theorem at_80 : prog[80]? = some (.assign "end" (.add (.var "va") (.var "len"))) := by rw [prog_eq]; rfl
@[simp] theorem at_81 : prog[81]? = some (.prim "preempt_disable") := by rw [prog_eq]; rfl
@[simp] theorem at_82 : prog[82]? = some (.fetchAdd "tk" (Ref.scalar "lk_next") (.lit 1)) := by rw [prog_eq]; rfl
@[simp] theorem at_83 : prog[83]? = some (.load "sv" (Ref.scalar "lk_owner")) := by rw [prog_eq]; rfl
@[simp] theorem at_84 : prog[84]? = some (.br (.ne (.var "sv") (.var "tk")) 88) := by rw [prog_eq]; rfl
@[simp] theorem at_85 : prog[85]? = some (.prim "pause") := by rw [prog_eq]; rfl
@[simp] theorem at_86 : prog[86]? = some (.load "sv" (Ref.scalar "lk_owner")) := by rw [prog_eq]; rfl
@[simp] theorem at_87 : prog[87]? = some (.jmp 84) := by rw [prog_eq]; rfl
@[simp] theorem at_88 : prog[88]? = some (.assign "prev" (.sym "EXTENT_NONE" 0)) := by rw [prog_eq]; rfl
@[simp] theorem at_89 : prog[89]? = some (.assign "nx" (.sym "EXTENT_NONE" 0)) := by rw [prog_eq]; rfl
@[simp] theorem at_90 : prog[90]? = some (.load "e" (Ref.scalar "head")) := by rw [prog_eq]; rfl
@[simp] theorem at_91 : prog[91]? = some (.br (.ne (.var "e") (.sym "EXTENT_NONE" 0)) 100) := by rw [prog_eq]; rfl
@[simp] theorem at_92 : prog[92]? = some (.load "eb" (Ref.at "base" (.var "e"))) := by rw [prog_eq]; rfl
@[simp] theorem at_93 : prog[93]? = some (.br (.lt (.var "eb") (.var "va")) 97) := by rw [prog_eq]; rfl
@[simp] theorem at_94 : prog[94]? = some (.assign "prev" (.var "e")) := by rw [prog_eq]; rfl
@[simp] theorem at_95 : prog[95]? = some (.load "e" (Ref.at "next" (.var "e"))) := by rw [prog_eq]; rfl
@[simp] theorem at_96 : prog[96]? = some (.jmp 99) := by rw [prog_eq]; rfl
@[simp] theorem at_97 : prog[97]? = some (.assign "nx" (.var "e")) := by rw [prog_eq]; rfl
@[simp] theorem at_98 : prog[98]? = some (.assign "e" (.sym "EXTENT_NONE" 0)) := by rw [prog_eq]; rfl
@[simp] theorem at_99 : prog[99]? = some (.jmp 91) := by rw [prog_eq]; rfl
@[simp] theorem at_100 : prog[100]? = some (.assign "pe" (.lit 0)) := by rw [prog_eq]; rfl
@[simp] theorem at_101 : prog[101]? = some (.br (.ne (.var "prev") (.sym "EXTENT_NONE" 0)) 109) := by rw [prog_eq]; rfl
@[simp] theorem at_102 : prog[102]? = some (.load "pb" (Ref.at "base" (.var "prev"))) := by rw [prog_eq]; rfl
@[simp] theorem at_103 : prog[103]? = some (.load "pn" (Ref.at "np" (.var "prev"))) := by rw [prog_eq]; rfl
@[simp] theorem at_104 : prog[104]? = some (.assign "pe" (.add (.var "pb") (.mul (.var "pn") (.sym "PAGE_SIZE" 4096)))) := by rw [prog_eq]; rfl
@[simp] theorem at_105 : prog[105]? = some (.br (.lt (.var "va") (.var "pe")) 108) := by rw [prog_eq]; rfl
@[simp] theorem at_106 : prog[106]? = some (.prim "kva_free_bad_below") := by rw [prog_eq]; rfl
@[simp] theorem at_107 : prog[107]? = some (.jmp 108) := by rw [prog_eq]; rfl
@[simp] theorem at_108 : prog[108]? = some (.jmp 109) := by rw [prog_eq]; rfl
@[simp] theorem at_109 : prog[109]? = some (.assign "nb" (.lit 0)) := by rw [prog_eq]; rfl
@[simp] theorem at_110 : prog[110]? = some (.br (.ne (.var "nx") (.sym "EXTENT_NONE" 0)) 116) := by rw [prog_eq]; rfl
@[simp] theorem at_111 : prog[111]? = some (.load "nb" (Ref.at "base" (.var "nx"))) := by rw [prog_eq]; rfl
@[simp] theorem at_112 : prog[112]? = some (.br (.lt (.var "nb") (.var "end")) 115) := by rw [prog_eq]; rfl
@[simp] theorem at_113 : prog[113]? = some (.prim "kva_free_bad_above") := by rw [prog_eq]; rfl
@[simp] theorem at_114 : prog[114]? = some (.jmp 115) := by rw [prog_eq]; rfl
@[simp] theorem at_115 : prog[115]? = some (.jmp 116) := by rw [prog_eq]; rfl
@[simp] theorem at_116 : prog[116]? = some (.br (.and (.ne (.var "prev") (.sym "EXTENT_NONE" 0)) (.eq (.var "pe") (.var "va"))) 128) := by rw [prog_eq]; rfl
@[simp] theorem at_117 : prog[117]? = some (.br (.and (.ne (.var "nx") (.sym "EXTENT_NONE" 0)) (.eq (.var "nb") (.var "end"))) 126) := by rw [prog_eq]; rfl
@[simp] theorem at_118 : prog[118]? = some (.load "nn" (Ref.at "np" (.var "nx"))) := by rw [prog_eq]; rfl
@[simp] theorem at_119 : prog[119]? = some (.load "nxn" (Ref.at "next" (.var "nx"))) := by rw [prog_eq]; rfl
@[simp] theorem at_120 : prog[120]? = some (.store (Ref.at "np" (.var "prev")) (.add (.add (.var "pn") (.var "npages")) (.var "nn"))) := by rw [prog_eq]; rfl
@[simp] theorem at_121 : prog[121]? = some (.store (Ref.at "next" (.var "prev")) (.var "nxn")) := by rw [prog_eq]; rfl
@[simp] theorem at_122 : prog[122]? = some (.load "pf" (Ref.scalar "pool")) := by rw [prog_eq]; rfl
@[simp] theorem at_123 : prog[123]? = some (.store (Ref.at "next" (.var "nx")) (.var "pf")) := by rw [prog_eq]; rfl
@[simp] theorem at_124 : prog[124]? = some (.store (Ref.scalar "pool") (.var "nx")) := by rw [prog_eq]; rfl
@[simp] theorem at_125 : prog[125]? = some (.jmp 127) := by rw [prog_eq]; rfl
@[simp] theorem at_126 : prog[126]? = some (.store (Ref.at "np" (.var "prev")) (.add (.var "pn") (.var "npages"))) := by rw [prog_eq]; rfl
@[simp] theorem at_127 : prog[127]? = some (.jmp 146) := by rw [prog_eq]; rfl
@[simp] theorem at_128 : prog[128]? = some (.br (.and (.ne (.var "nx") (.sym "EXTENT_NONE" 0)) (.eq (.var "nb") (.var "end"))) 133) := by rw [prog_eq]; rfl
@[simp] theorem at_129 : prog[129]? = some (.load "nn" (Ref.at "np" (.var "nx"))) := by rw [prog_eq]; rfl
@[simp] theorem at_130 : prog[130]? = some (.store (Ref.at "base" (.var "nx")) (.var "va")) := by rw [prog_eq]; rfl
@[simp] theorem at_131 : prog[131]? = some (.store (Ref.at "np" (.var "nx")) (.add (.var "nn") (.var "npages"))) := by rw [prog_eq]; rfl
@[simp] theorem at_132 : prog[132]? = some (.jmp 146) := by rw [prog_eq]; rfl
@[simp] theorem at_133 : prog[133]? = some (.load "e" (Ref.scalar "pool")) := by rw [prog_eq]; rfl
@[simp] theorem at_134 : prog[134]? = some (.br (.eq (.var "e") (.sym "EXTENT_NONE" 0)) 137) := by rw [prog_eq]; rfl
@[simp] theorem at_135 : prog[135]? = some (.prim "kva_region_bad_pool") := by rw [prog_eq]; rfl
@[simp] theorem at_136 : prog[136]? = some (.jmp 146) := by rw [prog_eq]; rfl
@[simp] theorem at_137 : prog[137]? = some (.load "pf" (Ref.at "next" (.var "e"))) := by rw [prog_eq]; rfl
@[simp] theorem at_138 : prog[138]? = some (.store (Ref.scalar "pool") (.var "pf")) := by rw [prog_eq]; rfl
@[simp] theorem at_139 : prog[139]? = some (.store (Ref.at "base" (.var "e")) (.var "va")) := by rw [prog_eq]; rfl
@[simp] theorem at_140 : prog[140]? = some (.store (Ref.at "np" (.var "e")) (.var "npages")) := by rw [prog_eq]; rfl
@[simp] theorem at_141 : prog[141]? = some (.store (Ref.at "next" (.var "e")) (.var "nx")) := by rw [prog_eq]; rfl
@[simp] theorem at_142 : prog[142]? = some (.br (.eq (.var "prev") (.sym "EXTENT_NONE" 0)) 145) := by rw [prog_eq]; rfl
@[simp] theorem at_143 : prog[143]? = some (.store (Ref.scalar "head") (.var "e")) := by rw [prog_eq]; rfl
@[simp] theorem at_144 : prog[144]? = some (.jmp 146) := by rw [prog_eq]; rfl
@[simp] theorem at_145 : prog[145]? = some (.store (Ref.at "next" (.var "prev")) (.var "e")) := by rw [prog_eq]; rfl
@[simp] theorem at_146 : prog[146]? = some (.load "fp" (Ref.scalar "nfree")) := by rw [prog_eq]; rfl
@[simp] theorem at_147 : prog[147]? = some (.store (Ref.scalar "nfree") (.add (.var "fp") (.var "npages"))) := by rw [prog_eq]; rfl
@[simp] theorem at_148 : prog[148]? = some (.fetchAdd "_" (Ref.scalar "lk_owner") (.lit 1)) := by rw [prog_eq]; rfl
@[simp] theorem at_149 : prog[149]? = some (.prim "preempt_enable") := by rw [prog_eq]; rfl
@[simp] theorem at_150 : prog[150]? = some (.jmp 151) := by rw [prog_eq]; rfl
@[simp] theorem at_151 : prog[151]? = some (.jmp 0) := by rw [prog_eq]; rfl

/-! ## A section's body as a sequential program -/

/-- The words the sections read and write. -/
def regName (x : String) : Bool :=
  x == "head" || x == "pool" || x == "nfree" || x == "next" || x == "base" || x == "np"

/-- An instruction a section's body may hold: no choice, no switch,
no read-modify-write, memory only at the allocator's words, and the
lock's two locals left alone. -/
def seqOK : Instr → Bool
  | .assign x _ => x != "tk" && x != "sv"
  | .load x r => x != "tk" && x != "sv" && regName r.name
  | .store r _ => regName r.name
  | .br _ _ | .jmp _ | .label _ | .prim _ => true
  | _ => false

/-- One step of a CPU inside a section's body, on memory and the CPU
alone; none at a bad path. -/
def exec1 (g : Store) (c : Cpu) : Option (Store × Cpu) :=
  if critBody c.pc ∧ ¬ deadPc c.pc then
    match prog[c.pc]? with
    | some ins => if seqOK ins then some (execInstr g c 0 ins) else none
    | none => none
  else none

/-- After exactly `m` steps of the body, `post`. -/
def Wp : Nat → Store → Cpu → (Store → Cpu → Prop) → Prop
  | 0, g, c, post => post g c
  | m + 1, g, c, post =>
    match exec1 g c with
    | some r => Wp m r.1 r.2 post
    | none => False

theorem Wp.succ {m : Nat} {g : Store} {c : Cpu} {post : Store → Cpu → Prop}
    (h : Wp (m + 1) g c post) : ∃ r, exec1 g c = some r ∧ Wp m r.1 r.2 post := by
  unfold Wp at h
  cases he : exec1 g c with
  | none => simp [he] at h
  | some r => exact ⟨r, rfl, by simpa [he] using h⟩

theorem Wp.mono {post post' : Store → Cpu → Prop} (hpp : ∀ g c, post g c → post' g c) :
    ∀ {m : Nat} {g : Store} {c : Cpu}, Wp m g c post → Wp m g c post'
  | 0, _, _, h => hpp _ _ h
  | m + 1, g, c, h => by
    obtain ⟨r, he, hw⟩ := h.succ
    unfold Wp; simp only [he]; exact Wp.mono hpp hw

/-- Runs compose. -/
theorem Wp.add {post : Store → Cpu → Prop} :
    ∀ {m m' : Nat} {g : Store} {c : Cpu}, Wp m g c (fun g' c' => Wp m' g' c' post) →
      Wp (m + m') g c post
  | 0, m', _, _, h => by simpa [Wp] using h
  | m + 1, m', g, c, h => by
    obtain ⟨r, he, hw⟩ := h.succ
    have : m + 1 + m' = (m + m') + 1 := by omega
    rw [this]; unfold Wp; simp only [he]; exact Wp.add hw

/-- A run of `j` steps into a run of at most `B` is a run of at most
`j + B`. -/
theorem Wp.bind {post : Store → Cpu → Prop} {B B' : Nat} :
    ∀ {j : Nat} {g : Store} {c : Cpu}, j + B ≤ B' →
      Wp j g c (fun g' c' => ∃ m, m ≤ B ∧ Wp m g' c' post) → ∃ m, m ≤ B' ∧ Wp m g c post
  | 0, _, _, hB, h => by
    obtain ⟨m, hm, hw⟩ := h
    exact ⟨m, by omega, hw⟩
  | j + 1, g, c, hB, h => by
    obtain ⟨r, he, hw⟩ := h.succ
    obtain ⟨m, hm, hw'⟩ := Wp.bind (B' := B' - 1) (by omega) hw
    refine ⟨m + 1, by omega, ?_⟩
    unfold Wp; simp only [he]; exact hw'

/-- A run of at most `B1` into a run of at most `B2`. -/
theorem Wp.seq {post Q : Store → Cpu → Prop} {B1 B2 B' : Nat} {g : Store} {c : Cpu}
    (hB : B1 + B2 ≤ B') (h1 : ∃ m, m ≤ B1 ∧ Wp m g c Q)
    (h2 : ∀ g' c', Q g' c' → ∃ m, m ≤ B2 ∧ Wp m g' c' post) : ∃ m, m ≤ B' ∧ Wp m g c post := by
  obtain ⟨m, hm, hw⟩ := h1
  exact Wp.bind (j := m) (B := B2) (by omega) (Wp.mono h2 hw)

/-- Run the next steps of a section's body by computation. -/
macro "run_simp" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [Wp, exec1, critBody, deadPc, seqOK, regName, execInstr, Expr.eval, Cond.eval,
      Ref.eval, Ref.scalar, Ref.at, upd_apply, Store.set_def, $ls,*])

theorem exec1_body {g : Store} {c : Cpu} {r : Store × Cpu} (h : exec1 g c = some r) :
    critBody c.pc ∧ ¬ deadPc c.pc := by
  unfold exec1 at h
  split at h
  · assumption
  · cases h

/-- A step of the body is the system's step. -/
theorem exec1_step {n : Nat} {s : Sys n} {k : Fin n} {r : Store × Cpu}
    (h : exec1 s.g (s.cpu k) = some r) (v : Nat) :
    step prog s k v = { s with g := r.1, cpu := upd s.cpu k r.2 } := by
  unfold exec1 at h
  split at h
  · cases hi : prog[(s.cpu k).pc]? with
    | none => simp [hi] at h
    | some ins =>
      simp only [hi] at h
      by_cases hs : seqOK ins = true
      · simp only [hs, ite_true, Option.some.injEq] at h
        subst h
        cases ins <;> simp [seqOK] at hs <;> simp [step, hi, execInstr]
      · simp [hs] at h
  · cases h

/-- A step of the body leaves the lock's words and locals alone. -/
theorem exec1_frame {g : Store} {c : Cpu} {r : Store × Cpu} (h : exec1 g c = some r) :
    (∀ x i, regName x = false → r.1 x i = g x i) ∧ r.2.l "tk" = c.l "tk" ∧
    r.2.l "sv" = c.l "sv" ∧ r.2.id = c.id := by
  unfold exec1 at h
  split at h
  · cases hi : prog[c.pc]? with
    | none => simp [hi] at h
    | some ins =>
      simp only [hi] at h
      by_cases hs : seqOK ins = true
      · simp only [hs, ite_true, Option.some.injEq] at h
        subst h
        cases ins <;> simp [seqOK] at hs <;> simp [execInstr, upd_apply, hs]
        case assign x e => exact ⟨fun h => absurd h.symm hs.1, fun h => absurd h.symm hs.2⟩
        case load x r => exact ⟨fun h => absurd h.symm hs.1.1, fun h => absurd h.symm hs.1.2⟩
        case store r e =>
          intro x i hx
          have : x ≠ r.name := fun e => by rw [e, hs] at hx; cases hx
          simp [Store.set_def, this]
      · simp [hs] at h
  · cases h

/-- Two memories that agree on the allocator's words. -/
def Agree (g g2 : Store) : Prop := ∀ x i, regName x = true → g2 x i = g x i

/-- The body reads only the allocator's words. -/
theorem exec1_congr {g g2 : Store} {c : Cpu} {r : Store × Cpu} (ha : Agree g g2)
    (h : exec1 g c = some r) : ∃ r2, exec1 g2 c = some r2 ∧ r2.2 = r.2 ∧ Agree r.1 r2.1 := by
  unfold exec1 at h ⊢
  split at h
  · rename_i hb
    simp only [hb, and_self, ite_true]
    cases hi : prog[c.pc]? with
    | none => simp [hi] at h
    | some ins =>
      simp only [hi] at h ⊢
      by_cases hs : seqOK ins = true
      · simp only [hs, ite_true, Option.some.injEq] at h ⊢
        subst h
        refine ⟨_, rfl, ?_, ?_⟩
        · cases ins <;> simp [seqOK] at hs <;> simp [execInstr]
          case load x r => rw [ha _ _ hs.2]
        · cases ins <;> simp [seqOK] at hs <;> simp only [execInstr] <;> try exact ha
          case store r e =>
            intro x i hx
            simp only [Store.set_def]
            rw [ha x i hx]
      · simp [hs] at h
  · cases h

theorem Wp.congr {post : Store → Cpu → Prop}
    (hpost : ∀ g g2 c, Agree g g2 → post g c → post g2 c) :
    ∀ {m : Nat} {g g2 : Store} {c : Cpu}, Agree g g2 → Wp m g c post → Wp m g2 c post
  | 0, _, _, _, ha, h => hpost _ _ _ ha h
  | m + 1, g, g2, c, ha, h => by
    obtain ⟨r, he, hw⟩ := h.succ
    obtain ⟨r2, he2, hc, ha2⟩ := exec1_congr ha he
    unfold Wp; simp only [he2]; rw [hc]; exact Wp.congr hpost ha2 hw

/-! ## The invariant's clause for a CPU in a section -/

/-- The bound on a section's body, in model steps: seven for each
extent a walk passes, the list no longer than the pool, and at most
30 around the walk. KVAREGION_MAX (concurrency/LOCKORDER). -/
def BODY_MAX : Nat := 30 + 7 * 2098

theorem upd_self' {α β : Type} [DecidableEq α] (f : α → β) (a : α) : upd f a (f a) = f := by
  funext x; by_cases h : x = a <;> simp [upd_apply, h]

/-- Where a run from inside a section ends: at a release, with the
CPU's facts for that pc and `Stable` under its view there. -/
def Post {n : Nat} (V : Fin n → View) (k : Fin n) (g' : Store) (c' : Cpu) : Prop :=
  relPc c'.pc ∧ CpuOK c' ∧ Stable g' (upd V k (view c'))

/-- Donate's section: three steps. -/
theorem donate_run {n : Nat} {g : Store} {c : Cpu} {V : Fin n → View} (k : Fin n)
    (hp : c.pc = 12) (hS : Stable g V) (hV : V k = view c) (hmax : ∀ j, (V j).dn ≤ (V k).dn)
    (hid : c.id = 0) (hdn : c.l "dn" < 2098) (he : c.l "e" = c.l "dn" + 1) :
    Wp 3 g c (Post V k) := by
  simp [Wp, exec1, hp, critBody, deadPc, seqOK, regName, execInstr, Expr.eval, Ref.eval,
    Ref.scalar, Ref.at, upd_apply]
  refine ⟨by simp [relPc], by simp [CpuOK, hid, hdn, he, upd_apply], ?_⟩
  have hv : view { pc := 15, id := c.id, l := upd c.l "pf" (g "pool" 0) }
      = ⟨(V k).hold, (V k).dn + 1⟩ := by
    rw [hV]; simp [view, hp, hid, heldPc, upd_apply]
  rw [hv, he]
  have hd : c.l "dn" = (V k).dn := by rw [hV]; simp [view, hp, hid]
  rw [hd]
  exact stable_donate k hS hmax (by omega) rfl

/-! ## Alloc's section -/

/-- Where alloc's walk ends: at pc 50 with memory as it was, and
either no extent fits, or `hit` is the first that does, `en` its
size and `prev` the extent before it. `l0` is the locals the walk
does not write. -/
def AWalk (g : Store) (L : List Nat) (N : Nat) (l0 : String → Nat) (i0 : Nat)
    (g' : Store) (c' : Cpu) : Prop :=
  g' = g ∧ c'.pc = 50 ∧ c'.id = i0 ∧
  (∀ x, x ≠ "prev" → x ≠ "e" → x ≠ "en" → x ≠ "hit" → c'.l x = l0 x) ∧
  (c'.l "hit" = 0 ∨ ∃ A B, L = A ++ c'.l "hit" :: B ∧ c'.l "hit" ≠ 0 ∧
    c'.l "en" = g "np" (c'.l "hit") ∧ N ≤ g "np" (c'.l "hit") ∧
    ((A = [] ∧ c'.l "prev" = 0) ∨ ∃ A', A = A' ++ [c'.l "prev"]))

/-- Alloc's walk from the cursor `e` over the rest of the list: seven
steps an extent. -/
theorem alloc_walk {g : Store} {L : List Nat} {N : Nat} {l0 : String → Nat} {i0 : Nat}
    (hN : l0 "npages" = N) :
    ∀ (rest pre : List Nat) (c : Cpu), c.pc = 41 → c.id = i0 →
      (∀ x, x ≠ "prev" → x ≠ "e" → x ≠ "en" → x ≠ "hit" → c.l x = l0 x) →
      c.l "hit" = 0 → pre ++ rest = L → Chain (Nxt g) (c.l "e") rest →
      ((pre = [] ∧ c.l "prev" = 0) ∨ ∃ A', pre = A' ++ [c.l "prev"]) →
      ∃ m, m ≤ 7 * rest.length + 1 ∧ Wp m g c (AWalk g L N l0 i0)
  | [], pre, c, hp, hid, hfr, hhit, hL, hch, hprev => by
    have he : c.l "e" = 0 := hch.nil_inv
    refine ⟨1, by simp, ?_⟩
    run_simp [hp, he]
    exact ⟨rfl, rfl, hid, hfr, Or.inl hhit⟩
  | a :: rest, pre, c, hp, hid, hfr, hhit, hL, hch, hprev => by
    obtain ⟨he, ha0, h', hr, hch'⟩ := hch.cons_inv
    have hr' : g "next" a = h' := hr
    have hnp : c.l "npages" = N := by rw [hfr "npages" (by decide) (by decide) (by decide) (by decide), hN]
    by_cases hlt : g "np" a < N
    · -- too small: on to the next
      refine Wp.bind (j := 7) (B := 7 * rest.length + 1) (by simp only [List.length_cons]; omega) ?_
      run_simp [hp, he, ha0, hnp, hlt, hr']
      refine alloc_walk hN rest (pre ++ [a]) _ rfl hid (fun x h1 h2 h3 h4 => ?_) ?_ (by simpa using hL)
        (by simpa [upd_apply] using hch') (Or.inr ⟨pre, by simp [upd_apply]⟩)
      · simp [upd_apply, h1, h2, h3, hfr x h1 h2 h3 h4]
      · simpa [upd_apply] using hhit
    · -- it fits
      refine ⟨7, by simp only [List.length_cons]; omega, ?_⟩
      run_simp [hp, he, ha0, hnp, hlt]
      refine ⟨rfl, rfl, hid, fun x h1 h2 h3 h4 => ?_, Or.inr ⟨pre, rest, ?_, ?_, ?_, ?_, ?_⟩⟩
      · simp [upd_apply, h1, h2, h3, h4, hfr x h1 h2 h3 h4]
      · simpa [upd_apply] using hL.symm
      · simpa [upd_apply] using ha0
      · simp [upd_apply]
      · simp [upd_apply]; omega
      · simpa [upd_apply] using hprev

/-- Alloc's section, from its first instruction to its release. -/
theorem alloc_run {n : Nat} {g : Store} {c : Cpu} {V : Fin n → View} (k : Fin n)
    (hp : c.pc = 37) (hS : Stable g V) (hV : V k = view c) (hh : (view c).hold = none)
    (hn : 1 ≤ c.l "npages") : ∃ m, m ≤ BODY_MAX ∧ Wp m g c (Post V k) := by
  obtain ⟨L, P, hSt, hA, hR⟩ := hS
  have hlen := hSt.length_le hR
  have hnb : ¬ (c.id = 0 ∧ c.l "bt" = 0) := by
    intro hb; simp [view, hb] at hh
  refine Wp.bind (j := 4) (B := 7 * L.length + 1 + 14) (by unfold BODY_MAX; omega) ?_
  run_simp [hp]
  refine Wp.seq (Q := AWalk g L (c.l "npages") (upd c.l "va" 0) c.id) (Nat.le_refl _)
    (alloc_walk (by simp [upd_apply]) L [] _ rfl rfl (fun x h1 h2 h3 h4 => by simp [upd_apply, h1, h2, h4])
      (by simp [upd_apply]) rfl (by simpa [upd_apply] using hSt.chL) (Or.inl ⟨rfl, by simp [upd_apply]⟩)) ?_
  rintro g' c' ⟨rfl, hp', hid', hfr', hcase⟩
  have hnp' : c'.l "npages" = c.l "npages" := by
    rw [hfr' "npages" (by decide) (by decide) (by decide) (by decide)]; simp [upd_apply]
  have hbt' : c'.l "bt" = c.l "bt" := by
    rw [hfr' "bt" (by decide) (by decide) (by decide) (by decide)]; simp [upd_apply]
  have hdn' : c'.l "dn" = c.l "dn" := by
    rw [hfr' "dn" (by decide) (by decide) (by decide) (by decide)]; simp [upd_apply]
  have hva' : c'.l "va" = 0 := by
    rw [hfr' "va" (by decide) (by decide) (by decide) (by decide)]; simp [upd_apply]
  rcases hcase with hno | ⟨A, B, hL, hh0, hen, hfit, hprev⟩
  · -- nothing fits
    refine ⟨1, by omega, ?_⟩
    run_simp [hp', hno]
    refine ⟨by simp [relPc], by simpa [CpuOK, hid', hbt'] using hnb, ?_⟩
    have hv : view { pc := 67, id := c'.id, l := c'.l } = V k := by
      rw [hV]; simp [view, heldPc, hid', hbt', hnb, hva', hdn', hp]
    rw [hv, upd_self']
    exact ⟨L, P, hSt, hA, hR⟩
  · subst hL
    have hok := hA.ivs.ok (ivOf g' (c'.l "hit")) (List.mem_map.2 ⟨_, by simp, rfl⟩)
    have hb0 : g' "base" (c'.l "hit") ≠ 0 := by
      have := hok.2.1; simp only [ivOf] at this; omega
    have hv : ∀ l1, (∀ x, x = "bt" ∨ x = "dn" ∨ x = "npages" → l1 x = c'.l x) →
        l1 "va" = g' "base" (c'.l "hit") →
        view { pc := 67, id := c'.id, l := l1 }
          = ⟨some (g' "base" (c'.l "hit"), c.l "npages"), (V k).dn⟩ := by
      intro l1 h1 h2
      rw [hV]
      simp [view, heldPc, hid', h1, h2, hbt', hnb, hnp', hdn', hp, hb0]
    by_cases hex : g' "np" (c'.l "hit") = c.l "npages"
    · rcases hprev with ⟨rfl, hpv⟩ | ⟨A', rfl⟩
      · simp only [List.nil_append] at hSt hA hR
        refine ⟨14, by omega, ?_⟩
        run_simp [hp', hh0, hen, hnp', hex, hpv]
        refine ⟨by simp [relPc], by simpa [CpuOK, upd_apply, hid', hbt'] using hnb, ?_⟩
        rw [hv _ (by intro x hx; rcases hx with rfl | rfl | rfl <;> simp [upd_apply])
          (by simp [upd_apply]), ← hex]
        exact stable_alloc_head k hSt hA hR rfl rfl _
      · have hpv0 : c'.l "prev" ≠ 0 := hSt.chL.mem_ne_zero (by simp)
        have e : (A' ++ [c'.l "prev"]) ++ c'.l "hit" :: B = A' ++ c'.l "prev" :: c'.l "hit" :: B := by
          simp
        rw [e] at hSt hA hR
        refine ⟨13, by omega, ?_⟩
        run_simp [hp', hh0, hen, hnp', hex, hpv0]
        refine ⟨by simp [relPc], by simpa [CpuOK, upd_apply, hid', hbt'] using hnb, ?_⟩
        rw [hv _ (by intro x hx; rcases hx with rfl | rfl | rfl <;> simp [upd_apply])
          (by simp [upd_apply]), ← hex]
        exact stable_alloc_mid k hSt hA hR rfl rfl _
    · -- the extent is larger: its low end
      have hlt : c.l "npages" < g' "np" (c'.l "hit") := by omega
      refine ⟨8, by omega, ?_⟩
      run_simp [hp', hh0, hen, hnp', hex]
      refine ⟨by simp [relPc], by simpa [CpuOK, upd_apply, hid', hbt'] using hnb, ?_⟩
      rw [hv _ (by intro x hx; rcases hx with rfl | rfl | rfl <;> simp [upd_apply])
        (by simp [upd_apply])]
      exact stable_alloc_low k hSt hA hR hn hlt _

/-! ## Free's section -/

/-- Where free's walk ends: at pc 100 with memory as it was, the list
cut in two at the run's address: every extent of the first part
starts below `VA`, `prev` is its last, and `nx` is the first of the
second, which starts at or above `VA`. -/
def FWalk (g : Store) (L : List Nat) (VA : Nat) (l0 : String → Nat) (i0 : Nat)
    (g' : Store) (c' : Cpu) : Prop :=
  g' = g ∧ c'.pc = 100 ∧ c'.id = i0 ∧
  (∀ x, x ≠ "prev" → x ≠ "e" → x ≠ "eb" → x ≠ "nx" → c'.l x = l0 x) ∧
  ∃ A B, L = A ++ B ∧ (∀ a, a ∈ A → g "base" a < VA) ∧
    ((B = [] ∧ c'.l "nx" = 0) ∨ ∃ B', B = c'.l "nx" :: B' ∧ c'.l "nx" ≠ 0 ∧
      VA ≤ g "base" (c'.l "nx")) ∧
    ((A = [] ∧ c'.l "prev" = 0) ∨ ∃ A', A = A' ++ [c'.l "prev"])

/-- Free's walk from the cursor `e` over the rest of the list: seven
steps an extent. -/
theorem free_walk {g : Store} {L : List Nat} {VA : Nat} {l0 : String → Nat} {i0 : Nat}
    (hN : l0 "va" = VA) :
    ∀ (rest pre : List Nat) (c : Cpu), c.pc = 91 → c.id = i0 →
      (∀ x, x ≠ "prev" → x ≠ "e" → x ≠ "eb" → x ≠ "nx" → c.l x = l0 x) →
      c.l "nx" = 0 → pre ++ rest = L → Chain (Nxt g) (c.l "e") rest →
      (∀ a, a ∈ pre → g "base" a < VA) →
      ((pre = [] ∧ c.l "prev" = 0) ∨ ∃ A', pre = A' ++ [c.l "prev"]) →
      ∃ m, m ≤ 7 * rest.length + 1 ∧ Wp m g c (FWalk g L VA l0 i0)
  | [], pre, c, hp, hid, hfr, hnx, hL, hch, hlow, hprev => by
    have he : c.l "e" = 0 := hch.nil_inv
    refine ⟨1, by simp, ?_⟩
    run_simp [hp, he]
    exact ⟨rfl, rfl, hid, hfr, pre, [], by simpa using hL.symm, hlow, Or.inl ⟨rfl, hnx⟩, hprev⟩
  | a :: rest, pre, c, hp, hid, hfr, hnx, hL, hch, hlow, hprev => by
    obtain ⟨he, ha0, h', hr, hch'⟩ := hch.cons_inv
    have hr' : g "next" a = h' := hr
    have hva : c.l "va" = VA := by rw [hfr "va" (by decide) (by decide) (by decide) (by decide), hN]
    by_cases hlt : g "base" a < VA
    · -- below the run: on to the next
      refine Wp.bind (j := 7) (B := 7 * rest.length + 1) (by simp only [List.length_cons]; omega) ?_
      run_simp [hp, he, ha0, hva, hlt, hr']
      refine free_walk hN rest (pre ++ [a]) _ rfl hid (fun x h1 h2 h3 h4 => ?_) ?_ (by simpa using hL)
        (by simpa [upd_apply] using hch') ?_ (Or.inr ⟨pre, by simp [upd_apply]⟩)
      · simp [upd_apply, h1, h2, h3, hfr x h1 h2 h3 h4]
      · simpa [upd_apply] using hnx
      · intro b hb
        rcases List.mem_append.1 hb with hb | hb
        · exact hlow b hb
        · rw [List.mem_singleton.1 hb]; exact hlt
    · -- at or above it: the upper neighbour
      refine ⟨7, by simp only [List.length_cons]; omega, ?_⟩
      run_simp [hp, he, ha0, hva, hlt]
      refine ⟨rfl, rfl, hid, fun x h1 h2 h3 h4 => ?_, pre, a :: rest, hL.symm, hlow,
        Or.inr ⟨rest, ?_, ?_, ?_⟩, ?_⟩
      · simp [upd_apply, h1, h2, h3, h4, hfr x h1 h2 h3 h4]
      · simp [upd_apply]
      · simpa [upd_apply] using ha0
      · simp [upd_apply]; omega
      · simpa [upd_apply] using hprev

/-- Where free's two checks end: at pc 116 with memory as it was,
`pe` the end of the extent below (0 when there is none), `pn` its
size and `nb` the base of the extent above. -/
def FMid (g : Store) (c : Cpu) (g' : Store) (c' : Cpu) : Prop :=
  g' = g ∧ c'.pc = 116 ∧ c'.id = c.id ∧
  (∀ x, x ≠ "pe" → x ≠ "pb" → x ≠ "pn" → x ≠ "nb" → c'.l x = c.l x) ∧
  (c.l "prev" = 0 → c'.l "pe" = 0) ∧
  (c.l "prev" ≠ 0 → c'.l "pn" = g "np" (c.l "prev") ∧
    c'.l "pe" = g "base" (c.l "prev") + g "np" (c.l "prev") * 4096) ∧
  (c.l "nx" ≠ 0 → c'.l "nb" = g "base" (c.l "nx"))

/-- Free's two checks against its neighbours, neither of which
fires. -/
theorem free_mid {g : Store} {c : Cpu} (hp : c.pc = 100)
    (hpe : c.l "prev" ≠ 0 →
      ¬ c.l "va" < g "base" (c.l "prev") + g "np" (c.l "prev") * 4096)
    (hnb : c.l "nx" ≠ 0 → ¬ g "base" (c.l "nx") < c.l "end") :
    ∃ m, m ≤ 12 ∧ Wp m g c (FMid g c) := by
  by_cases h1 : c.l "prev" = 0 <;> by_cases h2 : c.l "nx" = 0
  · refine ⟨4, by omega, ?_⟩
    run_simp [hp, h1, h2]
    exact ⟨rfl, rfl, rfl, fun x a b c d => by simp [upd_apply, a, d], by simp [upd_apply, h1],
      fun h => absurd h1 h, fun h => absurd h2 h⟩
  · refine ⟨7, by omega, ?_⟩
    run_simp [hp, h1, h2, hnb h2]
    exact ⟨rfl, rfl, rfl, fun x a b c d => by simp [upd_apply, a, d], by simp [upd_apply, h1],
      fun h => absurd h1 h, fun _ => by simp [upd_apply]⟩
  · refine ⟨9, by omega, ?_⟩
    run_simp [hp, h1, h2, hpe h1]
    exact ⟨rfl, rfl, rfl, fun x a b c d => by simp [upd_apply, a, b, c, d],
      fun h => absurd h h1, fun _ => by simp [upd_apply], fun h => absurd h2 h⟩
  · refine ⟨12, by omega, ?_⟩
    run_simp [hp, h1, h2, hpe h1, hnb h2]
    exact ⟨rfl, rfl, rfl, fun x a b c d => by simp [upd_apply, a, b, c, d],
      fun h => absurd h h1, fun _ => by simp [upd_apply], fun _ => by simp [upd_apply]⟩

/-- Where free's section ends: `Post`, and unless the pool was empty
when it began (`g0`), the run it returned is free. -/
def FPost {n : Nat} (V : Fin n → View) (k : Fin n) (g0 : Store) (va np : Nat)
    (g' : Store) (c' : Cpu) : Prop :=
  Post V k g' c' ∧ (g0 "pool" 0 ≠ 0 → FreeAt g' va np)

/-- Free's section, from its first instruction to its release. -/
theorem free_run_cov {n : Nat} {g : Store} {c : Cpu} {V : Fin n → View} (k : Fin n)
    (hp : c.pc = 88) (hS : Stable g V) (hV : V k = view c)
    (hh : (view c).hold = some (c.l "va", c.l "npages")) (hnb : ¬ (c.id = 0 ∧ c.l "bt" = 0))
    (hend : c.l "end" = c.l "va" + c.l "npages" * 4096) :
    ∃ m, m ≤ BODY_MAX ∧ Wp m g c (FPost V k g (c.l "va") (c.l "npages")) := by
  obtain ⟨L, P, hSt, hA, hR⟩ := hS
  have hlen := hSt.length_le hR
  have hk : (V k).hold = some (c.l "va", c.l "npages") := by rw [hV]; exact hh
  have hrun : 1 ≤ c.l "npages" := (hA.held k _ hk).1.1
  refine Wp.bind (j := 3) (B := (7 * L.length + 1) + (12 + 14)) (by unfold BODY_MAX; omega) ?_
  run_simp [hp]
  refine Wp.seq (Q := FWalk g L (c.l "va") c.l c.id) (Nat.le_refl _)
    (free_walk rfl L [] _ rfl rfl (fun x h1 h2 h3 h4 => by simp [upd_apply, h1, h2, h4])
      (by simp [upd_apply]) rfl (by simpa [upd_apply] using hSt.chL) (by simp)
      (Or.inl ⟨rfl, by simp [upd_apply]⟩)) ?_
  rintro g' c1 ⟨rfl, hp1, hid1, hfr1, A, B, hL, hlow, hB, hAp⟩
  subst hL
  have hva1 : c1.l "va" = c.l "va" := hfr1 "va" (by decide) (by decide) (by decide) (by decide)
  have hend1 : c1.l "end" = c.l "end" := hfr1 "end" (by decide) (by decide) (by decide) (by decide)
  have hPrev : c1.l "prev" ≠ 0 → ∃ A', A = A' ++ [c1.l "prev"] := by
    intro h
    rcases hAp with ⟨-, h0⟩ | h'
    · exact absurd h0 h
    · exact h'
  have hNx : c1.l "nx" ≠ 0 → ∃ B', B = c1.l "nx" :: B' ∧ c.l "va" ≤ g' "base" (c1.l "nx") := by
    intro h
    rcases hB with ⟨-, h0⟩ | ⟨B', hB', -, hge⟩
    · exact absurd h0 h
    · exact ⟨B', hB', hge⟩
  have hple : c1.l "prev" ≠ 0 →
      g' "base" (c1.l "prev") + g' "np" (c1.l "prev") * 4096 ≤ c.l "va" := by
    intro h
    obtain ⟨A', rfl⟩ := hPrev h
    have hlo := hlow (c1.l "prev") (by simp)
    have hdj := (hA.held k _ hk).2 (ivOf g' (c1.l "prev")) (List.mem_map.2 ⟨_, by simp, rfl⟩)
    simp only [Dj, ivOf] at hdj
    omega
  have hnge : c1.l "nx" ≠ 0 → c.l "va" + c.l "npages" * 4096 ≤ g' "base" (c1.l "nx") := by
    intro h
    obtain ⟨B', rfl, hge⟩ := hNx h
    have hm : ivOf g' (c1.l "nx") ∈ imap g' (A ++ c1.l "nx" :: B') :=
      List.mem_map.2 ⟨_, by simp, rfl⟩
    have hdj := (hA.held k _ hk).2 _ hm
    have hq : 1 ≤ g' "np" (c1.l "nx") := (hA.ivs.ok _ hm).1
    simp only [Dj, ivOf] at hdj
    omega
  refine Wp.seq (Q := FMid g' c1) (B2 := 14) (Nat.le_refl _)
    (free_mid hp1 (fun h => by have := hple h; rw [hva1]; omega)
      (fun h => by have := hnge h; rw [hend1, hend]; omega)) ?_
  rintro g2 c2 ⟨rfl, hp2, hid2, hfr2, hpe0, hpe1, hnb1⟩
  have h2 : ∀ x, x ≠ "pe" → x ≠ "pb" → x ≠ "pn" → x ≠ "nb" → x ≠ "prev" → x ≠ "e" → x ≠ "eb" →
      x ≠ "nx" → c2.l x = c.l x := fun x a b c d e f g h => (hfr2 x a b c d).trans (hfr1 x e f g h)
  have h2prev : c2.l "prev" = c1.l "prev" := hfr2 "prev" (by decide) (by decide) (by decide) (by decide)
  have h2nx : c2.l "nx" = c1.l "nx" := hfr2 "nx" (by decide) (by decide) (by decide) (by decide)
  have h2va : c2.l "va" = c.l "va" := h2 "va" (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have h2np : c2.l "npages" = c.l "npages" := h2 "npages" (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2end : c2.l "end" = c.l "end" := h2 "end" (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have hv : ∀ l1, (∀ x, x = "bt" ∨ x = "dn" → l1 x = c2.l x) →
      view { pc := 148, id := c2.id, l := l1 } = ⟨none, (V k).dn⟩ := by
    intro l1 h1
    have hbt := h2 "bt" (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
    have hdn := h2 "dn" (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
    rw [hV]
    simp [view, heldPc, hid2, hid1, h1, hbt, hdn, hnb, hp]
  have hfin : ∀ l1, (∀ x, x = "bt" ∨ x = "dn" → l1 x = c2.l x) → ∀ gf,
      Stable gf (upd V k ⟨none, (V k).dn⟩) → Post V k gf { pc := 148, id := c2.id, l := l1 } := by
    intro l1 h1 gf hs
    refine ⟨by simp [relPc], by simp [CpuOK], ?_⟩
    rw [hv l1 h1]; exact hs
  have hjn := junction (nx := c1.l "nx") hSt.chL (by
    rcases hB with h | ⟨B', hB', -, -⟩
    · exact Or.inl h
    · exact Or.inr ⟨B', hB'⟩)
  by_cases hJ1 : c1.l "prev" ≠ 0 ∧ c2.l "pe" = c.l "va"
  · obtain ⟨hp0, hpeq⟩ := hJ1
    obtain ⟨A', rfl⟩ := hPrev hp0
    obtain ⟨hpn, hpe⟩ := hpe1 hp0
    have e1 : g2 "base" (c1.l "prev") + g2 "np" (c1.l "prev") * 4096 = c.l "va" := by
      rw [← hpe, hpeq]
    by_cases hJ2 : c1.l "nx" ≠ 0 ∧ c2.l "nb" = c.l "end"
    · -- both neighbours
      obtain ⟨hn0, hnbeq⟩ := hJ2
      obtain ⟨B', rfl, -⟩ := hNx hn0
      have e2 : c.l "va" + c.l "npages" * 4096 = g2 "base" (c1.l "nx") := by
        rw [← hnb1 hn0, hnbeq, hend]
      have e : (A' ++ [c1.l "prev"]) ++ c1.l "nx" :: B' = A' ++ c1.l "prev" :: c1.l "nx" :: B' := by
        simp
      rw [e] at hSt hA hR
      refine ⟨13, by omega, ?_⟩
      run_simp [hp2, h2prev, h2nx, h2va, h2np, h2end, hp0, hn0, hpeq, hnbeq, hpn]
      have hst := stable_free_both k hSt hA hR hk e1 e2 rfl rfl (g2 "nfree" 0 + c.l "npages")
      exact And.intro (hfin _ (by intro x hx; rcases hx with rfl | rfl <;> simp [upd_apply]) _ hst.1)
        (fun _ => hst.2)
    · -- the one below only
      have hJ2' : (¬ c1.l "nx" = 0 ∧ c2.l "nb" = c.l "end") = False := eq_false hJ2
      have hB' : ∀ q, q ∈ imap g2 B → c.l "va" + c.l "npages" * 4096 < q.1 := by
        refine above_of_head (nx := c1.l "nx") hA ?_
        rcases hB with ⟨hB0, -⟩ | ⟨B', hB', hn0, -⟩
        · exact Or.inl hB0
        · refine Or.inr ⟨B', hB', ?_⟩
          have h1 := hnge hn0
          have h2' : c2.l "nb" ≠ c.l "end" := fun h => hJ2 ⟨hn0, h⟩
          rw [hnb1 hn0, hend] at h2'
          omega
      have e : (A' ++ [c1.l "prev"]) ++ B = A' ++ c1.l "prev" :: B := by simp
      rw [e] at hSt hA hR
      refine ⟨6, by omega, ?_⟩
      run_simp [hp2, h2prev, h2nx, h2va, h2np, h2end, hp0, hpeq, hJ2', hpn]
      have hst := stable_free_below k hSt hA hR hk e1 hB' (g2 "nfree" 0 + c.l "npages")
      exact And.intro (hfin _ (by intro x hx; rcases hx with rfl | rfl <;> simp [upd_apply]) _ hst.1)
        (fun _ => hst.2)
  · have hJ1' : (¬ c1.l "prev" = 0 ∧ c2.l "pe" = c.l "va") = False := eq_false hJ1
    have hA' : ∀ a, a ∈ imap g2 A → a.1 + a.2 * 4096 < c.l "va" := by
      refine below_of_last (p := c1.l "prev") hA ?_
      rcases hAp with ⟨hA0, -⟩ | ⟨A', hA'⟩
      · exact Or.inl hA0
      · have hp0 : c1.l "prev" ≠ 0 := hSt.chL.mem_ne_zero (by rw [hA']; simp)
        refine Or.inr ⟨A', hA', ?_⟩
        have h1 := hple hp0
        have h2' : c2.l "pe" ≠ c.l "va" := fun h => hJ1 ⟨hp0, h⟩
        rw [(hpe1 hp0).2] at h2'
        omega
    by_cases hJ2 : c1.l "nx" ≠ 0 ∧ c2.l "nb" = c.l "end"
    · -- the one above only
      obtain ⟨hn0, hnbeq⟩ := hJ2
      obtain ⟨B', rfl, -⟩ := hNx hn0
      have e2 : c.l "va" + c.l "npages" * 4096 = g2 "base" (c1.l "nx") := by
        rw [← hnb1 hn0, hnbeq, hend]
      refine ⟨8, by omega, ?_⟩
      run_simp [hp2, h2prev, h2nx, h2va, h2np, h2end, hJ1', hn0, hnbeq]
      have hst := stable_free_above k hSt hA hR hk e2 hA' (g2 "nfree" 0 + c.l "npages")
      exact And.intro (hfin _ (by intro x hx; rcases hx with rfl | rfl <;> simp [upd_apply]) _ hst.1)
        (fun _ => hst.2)
    · -- neither: a record from the pool
      have hJ2' : (¬ c1.l "nx" = 0 ∧ c2.l "nb" = c.l "end") = False := eq_false hJ2
      have hB' : ∀ q, q ∈ imap g2 B → c.l "va" + c.l "npages" * 4096 < q.1 := by
        refine above_of_head (nx := c1.l "nx") hA ?_
        rcases hB with ⟨hB0, -⟩ | ⟨B', hB', hn0, -⟩
        · exact Or.inl hB0
        · refine Or.inr ⟨B', hB', ?_⟩
          have h1 := hnge hn0
          have h2' : c2.l "nb" ≠ c.l "end" := fun h => hJ2 ⟨hn0, h⟩
          rw [hnb1 hn0, hend] at h2'
          omega
      by_cases hpool : g2 "pool" 0 = 0
      · -- the pool is empty: the bad path, which the model lets fall
        refine ⟨8, by omega, ?_⟩
        run_simp [hp2, h2prev, h2nx, h2va, h2np, h2end, hJ1', hJ2', hpool]
        exact And.intro (hfin _ (by intro x hx; rcases hx with rfl | rfl <;> simp [upd_apply]) _
          (stable_free_drop k ⟨_, _, hSt, hA, hR⟩ _)) (fun hne => absurd hpool hne)
      · obtain ⟨-, P', hP, -, -⟩ := hSt.chP.uncons hpool
        subst hP
        by_cases hp0 : c1.l "prev" = 0
        · -- a new first extent
          have hA0 : A = [] := by
            rcases hAp with ⟨hA0, -⟩ | ⟨A', hA'⟩
            · exact hA0
            · exact absurd hp0 (hSt.chL.mem_ne_zero (by rw [hA']; simp))
          subst hA0
          simp only [List.nil_append] at hSt hA hR hB'
          refine ⟨14, by omega, ?_⟩
          run_simp [hp2, h2prev, h2nx, h2va, h2np, h2end, hJ1', hJ2', hpool, hp0]
          have hst := stable_free_head k hSt hA hR hk hB' rfl (hjn.1 rfl) (g2 "nfree" 0 + c.l "npages")
          exact And.intro (hfin _ (by intro x hx; rcases hx with rfl | rfl <;> simp [upd_apply]) _ hst.1)
            (fun _ => hst.2)
        · -- a new extent after `prev`
          obtain ⟨A', rfl⟩ := hPrev hp0
          have hnx := hjn.2 A' _ rfl
          have e : (A' ++ [c1.l "prev"]) ++ B = A' ++ c1.l "prev" :: B := by simp
          rw [e] at hSt hA hR
          have hpne : ¬ c2.l "pe" = c.l "va" := fun h => hJ1 ⟨hp0, h⟩
          refine ⟨13, by omega, ?_⟩
          run_simp [hp2, h2prev, h2nx, h2va, h2np, h2end, hpne, hJ2', hpool, hp0]
          have hst := stable_free_mid k hSt hA hR hk hA' hB' rfl hnx (g2 "nfree" 0 + c.l "npages")
          exact And.intro (hfin _ (by intro x hx; rcases hx with rfl | rfl <;> simp [upd_apply]) _ hst.1)
            (fun _ => hst.2)

theorem free_run {n : Nat} {g : Store} {c : Cpu} {V : Fin n → View} (k : Fin n)
    (hp : c.pc = 88) (hS : Stable g V) (hV : V k = view c)
    (hh : (view c).hold = some (c.l "va", c.l "npages")) (hnb : ¬ (c.id = 0 ∧ c.l "bt" = 0))
    (hend : c.l "end" = c.l "va" + c.l "npages" * 4096) :
    ∃ m, m ≤ BODY_MAX ∧ Wp m g c (Post V k) := by
  obtain ⟨m, hm, hw⟩ := free_run_cov k hp hS hV hh hnb hend
  exact ⟨m, hm, Wp.mono (fun _ _ h => h.1) hw⟩

end VM.KvaRegion
