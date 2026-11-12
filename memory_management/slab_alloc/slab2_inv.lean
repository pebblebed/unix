-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Tactics
import memory_management.slab_alloc.slab2
import memory_management.slab_alloc.slab2_list

/-!
# memory_management/slab_alloc/slab2_inv.lean

The redesigned slab's invariant clause for a CPU inside a section's
body, and the bodies as sequential programs (HACKING.md, recipe 13,
with slab_inv.lean's two extensions: the section cut where it calls
the frame allocator, and a run that touches no object in another
hand). The program is slab2.lean's `progA`, the lists
slab2_list.lean's `Stable`.

The bodies. `slab_alloc`'s is 39 to 67: the carve of a frame just
taken (39 to 54) and the pop (55 to 67), entered at 39 from the head
that takes the frame (27 to 37, by pc) or at 55 with the class's list
not empty. `slab_free`'s is 105 to 151, entered from the read of the
frame's owner word (101, 102, by pc): the class's size, the test of
the remainder, the walk of the frame's free objects, the push, and
the frame's joining its class's list or going back to the frame
allocator. A bad path (114, 121) is inside the body and writes
nothing; the first (103) is before it.

A CPU's view (`view`): the object in its hand, from the release of
the `slab_alloc` that returned it to the body of the `slab_free` that
takes it back, with its class; the frame it has taken and not begun
to carve; the head it has just read, and, while it takes a frame,
that the class's list was empty; the frame whose owner word it has
just read as the slab's.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000

namespace MemoryManagement.Slab2
open Model

/-! ## Roles by pc -/

/-- Inside a section's body. -/
def critBody (pc : Nat) : Prop := (39 ≤ pc ∧ pc ≤ 67) ∨ (105 ≤ pc ∧ pc ≤ 151)
/-- At the release that ends a body. -/
def relPc (pc : Nat) : Prop := pc = 68 ∨ pc = 152
/-- Owns the lock: from the compare-and-swap that took it to the
exchange that frees it. -/
def holdsL (c : Cpu) : Prop :=
  (c.pc = 23 ∧ c.l "old" = 0) ∨ c.pc = 24 ∨ (27 ≤ c.pc ∧ c.pc ≤ 36) ∨ (39 ≤ c.pc ∧ c.pc ≤ 68) ∨
  (c.pc = 97 ∧ c.l "old" = 0) ∨ c.pc = 98 ∨ (101 ≤ c.pc ∧ c.pc ≤ 152)

instance : DecidablePred critBody := fun pc => by unfold critBody; infer_instance

/-- The object in a CPU's hand: `o` from slab_alloc's release, then
`p` where the test says it is the CPU's own, up to slab_free's body. -/
def hv (c : Cpu) : Nat :=
  if 68 ≤ c.pc ∧ c.pc ≤ 74 then c.l "o"
  else if (c.pc = 75 ∨ c.pc = 76 ∨ (87 ≤ c.pc ∧ c.pc ≤ 104)) ∧ c.l "hd" ≠ 0 then c.l "p" else 0

/-- What the lists read of a CPU. -/
def view (c : Cpu) : View :=
  { hold := hv c,
    hc := if hv c ≠ 0 then c.l "c" else 0,
    grow := if (c.pc = 32 ∧ c.l "ow" = 0) ∨ c.pc = 35 then c.l "f" else 0,
    top := if c.pc = 28 then some (c.l "c", c.l "f")
           else if 29 ≤ c.pc ∧ c.pc ≤ 35 then some (c.l "c", 0) else none,
    own := if c.pc = 102 ∧ c.l "ow" = 2 then c.l "f" else 0 }

/-- What one CPU's locals satisfy outside the sections' bodies. The
last clause is the dead pcs: the jumps after a return. -/
def CpuOK (c : Cpu) : Prop :=
  ((19 ≤ c.pc ∧ c.pc ≤ 36 ∨ c.pc = 68 ∨ 93 ≤ c.pc ∧ c.pc ≤ 104 ∨ c.pc = 152) → c.l "l" = 1) ∧
  ((c.pc = 20 ∨ c.pc = 94) → c.l "me" = c.id) ∧
  ((21 ≤ c.pc ∧ c.pc ≤ 26 ∨ 95 ≤ c.pc ∧ c.pc ≤ 100) → c.l "self" = c.id + 1) ∧
  ((9 ≤ c.pc ∧ c.pc ≤ 37) → c.l "o" = 0) ∧
  ((12 ≤ c.pc ∧ c.pc ≤ 17) → 1 ≤ c.l "size" ∧ c.l "size" ≤ 2048) ∧
  ((c.pc = 14 ∨ c.pc = 15 ∨ 17 ≤ c.pc ∧ c.pc ≤ 36) → c.l "c" < 8 ∧ c.l "sz" = SZ (c.l "c")) ∧
  ((c.pc = 15 ∨ c.pc = 16) → c.l "sz" < c.l "size") ∧
  (c.pc = 16 → 1 ≤ c.l "c" ∧ c.l "c" < 8 ∧ c.l "sz" = SZ (c.l "c" - 1)) ∧
  ((18 ≤ c.pc ∧ c.pc ≤ 36) → c.l "size" ≤ c.l "sz") ∧
  ((68 ≤ c.pc ∧ c.pc ≤ 74) → c.l "o" ≠ 0 → c.l "size" ≤ SZ (c.l "c")) ∧
  (c.pc = 31 → IsFrame (c.l "f")) ∧
  ((70 ≤ c.pc ∧ c.pc ≤ 74) → c.l "o" ≠ 0) ∧
  (c.pc = 74 → c.l "p" = c.l "o") ∧
  ((5 ≤ c.pc ∧ c.pc ≤ 38 ∨ 68 ≤ c.pc ∧ c.pc ≤ 73 ∨ 77 ≤ c.pc ∧ c.pc ≤ 86 ∨ c.pc = 103 ∨
    c.pc = 104) → c.l "hd" = 0) ∧
  (c.pc = 89 → c.l "off" = c.l "p" % 4096) ∧
  ((90 ≤ c.pc ∧ c.pc ≤ 104) → c.l "f" = frameOf (c.l "p")) ∧
  ((92 ≤ c.pc ∧ c.pc ≤ 104) → c.l "off" = c.l "p" - c.l "f") ∧
  ((88 ≤ c.pc ∧ c.pc ≤ 104) → c.l "p" ≠ 0) ∧
  (c.pc = 34 → c.l "f" = 0) ∧
  (c.pc = 13 → c.l "c" = 0) ∧
  (c.pc = 102 → c.l "hd" ≠ 0 → c.l "ow" = 2) ∧
  (c.pc = 91 → c.l "base" = c.l "f") ∧
  (c.pc = 102 → c.l "ow" = 2 → c.l "f" ≠ 0) ∧
  ((c.pc = 11 ∨ c.pc = 25 ∨ c.pc = 38 ∨ c.pc = 99) → False)

/-! ## The program by pc

One lemma per instruction, so a run or a step looks its instruction up
without walking `progA_eq` (generated from it). -/

@[simp] theorem at_0 : progA[0]? = some (.xchg "_" (Ref.at "current" .cpu) (.add .cpu (.lit 1))) := by rw [progA_eq]; rfl
@[simp] theorem at_1 : progA[1]? = some (.xchg "_" (Ref.at "state" (.add .cpu (.lit 1))) (.lit 1)) := by rw [progA_eq]; rfl
@[simp] theorem at_2 : progA[2]? = some (.br .tt 155) := by rw [progA_eq]; rfl
@[simp] theorem at_3 : progA[3]? = some (.assign "p" (.lit 0)) := by rw [progA_eq]; rfl
@[simp] theorem at_4 : progA[4]? = some (.assign "hd" (.lit 0)) := by rw [progA_eq]; rfl
@[simp] theorem at_5 : progA[5]? = some (.choose "op" (.lit 4)) := by rw [progA_eq]; rfl
@[simp] theorem at_6 : progA[6]? = some (.br (.eq (.var "op") (.lit 0)) 77) := by rw [progA_eq]; rfl
@[simp] theorem at_7 : progA[7]? = some (.choose "size" (.add (.sym "KMALLOC_MAX" 2048) (.lit 2))) := by rw [progA_eq]; rfl
@[simp] theorem at_8 : progA[8]? = some (.assign "o" (.lit 0)) := by rw [progA_eq]; rfl
@[simp] theorem at_9 : progA[9]? = some (.br (.or (.eq (.var "size") (.lit 0)) (.lt (.sym "KMALLOC_MAX" 2048) (.var "size"))) 12) := by rw [progA_eq]; rfl
@[simp] theorem at_10 : progA[10]? = some (.jmp 69) := by rw [progA_eq]; rfl
@[simp] theorem at_11 : progA[11]? = some (.jmp 12) := by rw [progA_eq]; rfl
@[simp] theorem at_12 : progA[12]? = some (.assign "c" (.lit 0)) := by rw [progA_eq]; rfl
@[simp] theorem at_13 : progA[13]? = some (.assign "sz" (.sym "SLAB_MIN" 16)) := by rw [progA_eq]; rfl
@[simp] theorem at_14 : progA[14]? = some (.br (.lt (.var "sz") (.var "size")) 18) := by rw [progA_eq]; rfl
@[simp] theorem at_15 : progA[15]? = some (.assign "c" (.add (.var "c") (.lit 1))) := by rw [progA_eq]; rfl
@[simp] theorem at_16 : progA[16]? = some (.assign "sz" (.add (.var "sz") (.var "sz"))) := by rw [progA_eq]; rfl
@[simp] theorem at_17 : progA[17]? = some (.jmp 14) := by rw [progA_eq]; rfl
@[simp] theorem at_18 : progA[18]? = some (.assign "l" (.sym "&slab_lock" 1)) := by rw [progA_eq]; rfl
@[simp] theorem at_19 : progA[19]? = some (.assign "me" .cpu) := by rw [progA_eq]; rfl
@[simp] theorem at_20 : progA[20]? = some (.load "self" (Ref.at "current" (.var "me"))) := by rw [progA_eq]; rfl
@[simp] theorem at_21 : progA[21]? = some (.br .tt 27) := by rw [progA_eq]; rfl
@[simp] theorem at_22 : progA[22]? = some (.cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self")) := by rw [progA_eq]; rfl
@[simp] theorem at_23 : progA[23]? = some (.br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 26) := by rw [progA_eq]; rfl
@[simp] theorem at_24 : progA[24]? = some (.jmp 27) := by rw [progA_eq]; rfl
@[simp] theorem at_25 : progA[25]? = some (.jmp 26) := by rw [progA_eq]; rfl
@[simp] theorem at_26 : progA[26]? = some (.jmp 21) := by rw [progA_eq]; rfl
@[simp] theorem at_27 : progA[27]? = some (.load "f" (Ref.at "pl" (.var "c"))) := by rw [progA_eq]; rfl
@[simp] theorem at_28 : progA[28]? = some (.br (.eq (.var "f") (.sym "FRAME_NONE" 0)) 55) := by rw [progA_eq]; rfl
@[simp] theorem at_29 : progA[29]? = some (.choose "f" (.lit 1024)) := by rw [progA_eq]; rfl
@[simp] theorem at_30 : progA[30]? = some (.assign "f" (.mul (.add (.var "f") (.lit 1)) (.sym "FRAME_SIZE" 4096))) := by rw [progA_eq]; rfl
@[simp] theorem at_31 : progA[31]? = some (.cas "ow" (Ref.at "fown" (.var "f")) (.lit 0) (.sym "FRAME_OWNER_SLAB" 2)) := by rw [progA_eq]; rfl
@[simp] theorem at_32 : progA[32]? = some (.br (.ne (.var "ow") (.lit 0)) 35) := by rw [progA_eq]; rfl
@[simp] theorem at_33 : progA[33]? = some (.assign "f" (.sym "FRAME_NONE" 0)) := by rw [progA_eq]; rfl
@[simp] theorem at_34 : progA[34]? = some (.jmp 35) := by rw [progA_eq]; rfl
@[simp] theorem at_35 : progA[35]? = some (.br (.eq (.var "f") (.sym "FRAME_NONE" 0)) 39) := by rw [progA_eq]; rfl
@[simp] theorem at_36 : progA[36]? = some (.xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0)) := by rw [progA_eq]; rfl
@[simp] theorem at_37 : progA[37]? = some (.jmp 69) := by rw [progA_eq]; rfl
@[simp] theorem at_38 : progA[38]? = some (.jmp 39) := by rw [progA_eq]; rfl
@[simp] theorem at_39 : progA[39]? = some (.store (Ref.at "faux" (.var "f")) (.var "c")) := by rw [progA_eq]; rfl
@[simp] theorem at_40 : progA[40]? = some (.assign "base" (.var "f")) := by rw [progA_eq]; rfl
@[simp] theorem at_41 : progA[41]? = some (.store (Ref.at "mhead" (.var "f")) (.lit 0)) := by rw [progA_eq]; rfl
@[simp] theorem at_42 : progA[42]? = some (.assign "off" (.lit 0)) := by rw [progA_eq]; rfl
@[simp] theorem at_43 : progA[43]? = some (.br (.lt (.add (.var "off") (.var "sz")) (.add (.sym "FRAME_SIZE" 4096) (.lit 1))) 50) := by rw [progA_eq]; rfl
@[simp] theorem at_44 : progA[44]? = some (.assign "o" (.add (.var "base") (.var "off"))) := by rw [progA_eq]; rfl
@[simp] theorem at_45 : progA[45]? = some (.load "h" (Ref.at "mhead" (.var "f"))) := by rw [progA_eq]; rfl
@[simp] theorem at_46 : progA[46]? = some (.store (Ref.at "onext" (.var "o")) (.var "h")) := by rw [progA_eq]; rfl
@[simp] theorem at_47 : progA[47]? = some (.store (Ref.at "mhead" (.var "f")) (.var "o")) := by rw [progA_eq]; rfl
@[simp] theorem at_48 : progA[48]? = some (.assign "off" (.add (.var "off") (.var "sz"))) := by rw [progA_eq]; rfl
@[simp] theorem at_49 : progA[49]? = some (.jmp 43) := by rw [progA_eq]; rfl
@[simp] theorem at_50 : progA[50]? = some (.store (Ref.at "minuse" (.var "f")) (.lit 0)) := by rw [progA_eq]; rfl
@[simp] theorem at_51 : progA[51]? = some (.store (Ref.at "mprev" (.var "f")) (.sym "FRAME_NONE" 0)) := by rw [progA_eq]; rfl
@[simp] theorem at_52 : progA[52]? = some (.store (Ref.at "mnext" (.var "f")) (.sym "FRAME_NONE" 0)) := by rw [progA_eq]; rfl
@[simp] theorem at_53 : progA[53]? = some (.store (Ref.at "pl" (.var "c")) (.var "f")) := by rw [progA_eq]; rfl
@[simp] theorem at_54 : progA[54]? = some (.jmp 55) := by rw [progA_eq]; rfl
@[simp] theorem at_55 : progA[55]? = some (.load "o" (Ref.at "mhead" (.var "f"))) := by rw [progA_eq]; rfl
@[simp] theorem at_56 : progA[56]? = some (.load "h" (Ref.at "onext" (.var "o"))) := by rw [progA_eq]; rfl
@[simp] theorem at_57 : progA[57]? = some (.store (Ref.at "mhead" (.var "f")) (.var "h")) := by rw [progA_eq]; rfl
@[simp] theorem at_58 : progA[58]? = some (.load "n" (Ref.at "minuse" (.var "f"))) := by rw [progA_eq]; rfl
@[simp] theorem at_59 : progA[59]? = some (.store (Ref.at "minuse" (.var "f")) (.add (.var "n") (.lit 1))) := by rw [progA_eq]; rfl
@[simp] theorem at_60 : progA[60]? = some (.br (.eq (.var "h") (.lit 0)) 68) := by rw [progA_eq]; rfl
@[simp] theorem at_61 : progA[61]? = some (.load "nx" (Ref.at "mnext" (.var "f"))) := by rw [progA_eq]; rfl
@[simp] theorem at_62 : progA[62]? = some (.store (Ref.at "pl" (.var "c")) (.var "nx")) := by rw [progA_eq]; rfl
@[simp] theorem at_63 : progA[63]? = some (.br (.ne (.var "nx") (.sym "FRAME_NONE" 0)) 66) := by rw [progA_eq]; rfl
@[simp] theorem at_64 : progA[64]? = some (.store (Ref.at "mprev" (.var "nx")) (.sym "FRAME_NONE" 0)) := by rw [progA_eq]; rfl
@[simp] theorem at_65 : progA[65]? = some (.jmp 66) := by rw [progA_eq]; rfl
@[simp] theorem at_66 : progA[66]? = some (.store (Ref.at "mnext" (.var "f")) (.sym "FRAME_NONE" 0)) := by rw [progA_eq]; rfl
@[simp] theorem at_67 : progA[67]? = some (.jmp 68) := by rw [progA_eq]; rfl
@[simp] theorem at_68 : progA[68]? = some (.xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0)) := by rw [progA_eq]; rfl
@[simp] theorem at_69 : progA[69]? = some (.br (.ne (.var "o") (.lit 0)) 76) := by rw [progA_eq]; rfl
@[simp] theorem at_70 : progA[70]? = some (.label "held") := by rw [progA_eq]; rfl
@[simp] theorem at_71 : progA[71]? = some (.choose "x" (.lit 18446744073709551616)) := by rw [progA_eq]; rfl
@[simp] theorem at_72 : progA[72]? = some (.store (Ref.at "onext" (.var "o")) (.var "x")) := by rw [progA_eq]; rfl
@[simp] theorem at_73 : progA[73]? = some (.assign "p" (.var "o")) := by rw [progA_eq]; rfl
@[simp] theorem at_74 : progA[74]? = some (.assign "hd" (.lit 1)) := by rw [progA_eq]; rfl
@[simp] theorem at_75 : progA[75]? = some (.jmp 76) := by rw [progA_eq]; rfl
@[simp] theorem at_76 : progA[76]? = some (.jmp 87) := by rw [progA_eq]; rfl
@[simp] theorem at_77 : progA[77]? = some (.br (.eq (.var "op") (.lit 1)) 81) := by rw [progA_eq]; rfl
@[simp] theorem at_78 : progA[78]? = some (.choose "p" (.lit 18446744073709551616)) := by rw [progA_eq]; rfl
@[simp] theorem at_79 : progA[79]? = some (.label "wild") := by rw [progA_eq]; rfl
@[simp] theorem at_80 : progA[80]? = some (.jmp 87) := by rw [progA_eq]; rfl
@[simp] theorem at_81 : progA[81]? = some (.choose "ef" (.lit 1024)) := by rw [progA_eq]; rfl
@[simp] theorem at_82 : progA[82]? = some (.assign "ef" (.mul (.add (.var "ef") (.lit 1)) (.sym "FRAME_SIZE" 4096))) := by rw [progA_eq]; rfl
@[simp] theorem at_83 : progA[83]? = some (.br (.eq (.var "op") (.lit 2)) 86) := by rw [progA_eq]; rfl
@[simp] theorem at_84 : progA[84]? = some (.cas "eo" (Ref.at "fown" (.var "ef")) (.lit 0) (.sym "FRAME_OWNER_TEST" 3)) := by rw [progA_eq]; rfl
@[simp] theorem at_85 : progA[85]? = some (.jmp 87) := by rw [progA_eq]; rfl
@[simp] theorem at_86 : progA[86]? = some (.cas "eo" (Ref.at "fown" (.var "ef")) (.sym "FRAME_OWNER_TEST" 3) (.lit 0)) := by rw [progA_eq]; rfl
@[simp] theorem at_87 : progA[87]? = some (.br (.ne (.var "p") (.lit 0)) 154) := by rw [progA_eq]; rfl
@[simp] theorem at_88 : progA[88]? = some (.assign "off" (.mod (.var "p") (.sym "FRAME_SIZE" 4096))) := by rw [progA_eq]; rfl
@[simp] theorem at_89 : progA[89]? = some (.assign "f" (.sub (.var "p") (.var "off"))) := by rw [progA_eq]; rfl
@[simp] theorem at_90 : progA[90]? = some (.assign "base" (.var "f")) := by rw [progA_eq]; rfl
@[simp] theorem at_91 : progA[91]? = some (.assign "off" (.sub (.var "p") (.var "base"))) := by rw [progA_eq]; rfl
@[simp] theorem at_92 : progA[92]? = some (.assign "l" (.sym "&slab_lock" 1)) := by rw [progA_eq]; rfl
@[simp] theorem at_93 : progA[93]? = some (.assign "me" .cpu) := by rw [progA_eq]; rfl
@[simp] theorem at_94 : progA[94]? = some (.load "self" (Ref.at "current" (.var "me"))) := by rw [progA_eq]; rfl
@[simp] theorem at_95 : progA[95]? = some (.br .tt 101) := by rw [progA_eq]; rfl
@[simp] theorem at_96 : progA[96]? = some (.cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self")) := by rw [progA_eq]; rfl
@[simp] theorem at_97 : progA[97]? = some (.br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 100) := by rw [progA_eq]; rfl
@[simp] theorem at_98 : progA[98]? = some (.jmp 101) := by rw [progA_eq]; rfl
@[simp] theorem at_99 : progA[99]? = some (.jmp 100) := by rw [progA_eq]; rfl
@[simp] theorem at_100 : progA[100]? = some (.jmp 95) := by rw [progA_eq]; rfl
@[simp] theorem at_101 : progA[101]? = some (.load "ow" (Ref.at "fown" (.var "f"))) := by rw [progA_eq]; rfl
@[simp] theorem at_102 : progA[102]? = some (.br (.ne (.var "ow") (.sym "FRAME_OWNER_SLAB" 2)) 105) := by rw [progA_eq]; rfl
@[simp] theorem at_103 : progA[103]? = some (.prim "slab_bad_free") := by rw [progA_eq]; rfl
@[simp] theorem at_104 : progA[104]? = some (.jmp 152) := by rw [progA_eq]; rfl
@[simp] theorem at_105 : progA[105]? = some (.load "c" (Ref.at "faux" (.var "f"))) := by rw [progA_eq]; rfl
@[simp] theorem at_106 : progA[106]? = some (.assign "sz" (.sym "SLAB_MIN" 16)) := by rw [progA_eq]; rfl
@[simp] theorem at_107 : progA[107]? = some (.assign "i" (.lit 0)) := by rw [progA_eq]; rfl
@[simp] theorem at_108 : progA[108]? = some (.br (.lt (.var "i") (.var "c")) 112) := by rw [progA_eq]; rfl
@[simp] theorem at_109 : progA[109]? = some (.assign "sz" (.add (.var "sz") (.var "sz"))) := by rw [progA_eq]; rfl
@[simp] theorem at_110 : progA[110]? = some (.assign "i" (.add (.var "i") (.lit 1))) := by rw [progA_eq]; rfl
@[simp] theorem at_111 : progA[111]? = some (.jmp 108) := by rw [progA_eq]; rfl
@[simp] theorem at_112 : progA[112]? = some (.assign "r" (.mod (.var "off") (.var "sz"))) := by rw [progA_eq]; rfl
@[simp] theorem at_113 : progA[113]? = some (.br (.ne (.var "r") (.lit 0)) 116) := by rw [progA_eq]; rfl
@[simp] theorem at_114 : progA[114]? = some (.prim "slab_bad_free") := by rw [progA_eq]; rfl
@[simp] theorem at_115 : progA[115]? = some (.jmp 152) := by rw [progA_eq]; rfl
@[simp] theorem at_116 : progA[116]? = some (.load "x" (Ref.at "mhead" (.var "f"))) := by rw [progA_eq]; rfl
@[simp] theorem at_117 : progA[117]? = some (.br (.and (.ne (.var "x") (.lit 0)) (.ne (.var "x") (.var "p"))) 120) := by rw [progA_eq]; rfl
@[simp] theorem at_118 : progA[118]? = some (.load "x" (Ref.at "onext" (.var "x"))) := by rw [progA_eq]; rfl
@[simp] theorem at_119 : progA[119]? = some (.jmp 117) := by rw [progA_eq]; rfl
@[simp] theorem at_120 : progA[120]? = some (.br (.ne (.var "x") (.lit 0)) 123) := by rw [progA_eq]; rfl
@[simp] theorem at_121 : progA[121]? = some (.prim "slab_bad_free") := by rw [progA_eq]; rfl
@[simp] theorem at_122 : progA[122]? = some (.jmp 152) := by rw [progA_eq]; rfl
@[simp] theorem at_123 : progA[123]? = some (.load "h" (Ref.at "mhead" (.var "f"))) := by rw [progA_eq]; rfl
@[simp] theorem at_124 : progA[124]? = some (.store (Ref.at "onext" (.var "p")) (.var "h")) := by rw [progA_eq]; rfl
@[simp] theorem at_125 : progA[125]? = some (.store (Ref.at "mhead" (.var "f")) (.var "p")) := by rw [progA_eq]; rfl
@[simp] theorem at_126 : progA[126]? = some (.load "n" (Ref.at "minuse" (.var "f"))) := by rw [progA_eq]; rfl
@[simp] theorem at_127 : progA[127]? = some (.assign "n" (.sub (.var "n") (.lit 1))) := by rw [progA_eq]; rfl
@[simp] theorem at_128 : progA[128]? = some (.store (Ref.at "minuse" (.var "f")) (.var "n")) := by rw [progA_eq]; rfl
@[simp] theorem at_129 : progA[129]? = some (.br (.eq (.var "h") (.lit 0)) 138) := by rw [progA_eq]; rfl
@[simp] theorem at_130 : progA[130]? = some (.load "nx" (Ref.at "pl" (.var "c"))) := by rw [progA_eq]; rfl
@[simp] theorem at_131 : progA[131]? = some (.store (Ref.at "mnext" (.var "f")) (.var "nx")) := by rw [progA_eq]; rfl
@[simp] theorem at_132 : progA[132]? = some (.store (Ref.at "mprev" (.var "f")) (.sym "FRAME_NONE" 0)) := by rw [progA_eq]; rfl
@[simp] theorem at_133 : progA[133]? = some (.br (.ne (.var "nx") (.sym "FRAME_NONE" 0)) 136) := by rw [progA_eq]; rfl
@[simp] theorem at_134 : progA[134]? = some (.store (Ref.at "mprev" (.var "nx")) (.var "f")) := by rw [progA_eq]; rfl
@[simp] theorem at_135 : progA[135]? = some (.jmp 136) := by rw [progA_eq]; rfl
@[simp] theorem at_136 : progA[136]? = some (.store (Ref.at "pl" (.var "c")) (.var "f")) := by rw [progA_eq]; rfl
@[simp] theorem at_137 : progA[137]? = some (.jmp 152) := by rw [progA_eq]; rfl
@[simp] theorem at_138 : progA[138]? = some (.br (.eq (.var "n") (.lit 0)) 152) := by rw [progA_eq]; rfl
@[simp] theorem at_139 : progA[139]? = some (.load "pv" (Ref.at "mprev" (.var "f"))) := by rw [progA_eq]; rfl
@[simp] theorem at_140 : progA[140]? = some (.load "nx" (Ref.at "mnext" (.var "f"))) := by rw [progA_eq]; rfl
@[simp] theorem at_141 : progA[141]? = some (.br (.or (.ne (.var "pv") (.sym "FRAME_NONE" 0)) (.ne (.var "nx") (.sym "FRAME_NONE" 0))) 151) := by rw [progA_eq]; rfl
@[simp] theorem at_142 : progA[142]? = some (.br (.ne (.var "pv") (.sym "FRAME_NONE" 0)) 145) := by rw [progA_eq]; rfl
@[simp] theorem at_143 : progA[143]? = some (.store (Ref.at "mnext" (.var "pv")) (.var "nx")) := by rw [progA_eq]; rfl
@[simp] theorem at_144 : progA[144]? = some (.jmp 146) := by rw [progA_eq]; rfl
@[simp] theorem at_145 : progA[145]? = some (.store (Ref.at "pl" (.var "c")) (.var "nx")) := by rw [progA_eq]; rfl
@[simp] theorem at_146 : progA[146]? = some (.br (.ne (.var "nx") (.sym "FRAME_NONE" 0)) 149) := by rw [progA_eq]; rfl
@[simp] theorem at_147 : progA[147]? = some (.store (Ref.at "mprev" (.var "nx")) (.var "pv")) := by rw [progA_eq]; rfl
@[simp] theorem at_148 : progA[148]? = some (.jmp 149) := by rw [progA_eq]; rfl
@[simp] theorem at_149 : progA[149]? = some (.xchg "_" (Ref.at "fown" (.var "f")) (.lit 0)) := by rw [progA_eq]; rfl
@[simp] theorem at_150 : progA[150]? = some (.jmp 151) := by rw [progA_eq]; rfl
@[simp] theorem at_151 : progA[151]? = some (.jmp 152) := by rw [progA_eq]; rfl
@[simp] theorem at_152 : progA[152]? = some (.xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0)) := by rw [progA_eq]; rfl
@[simp] theorem at_153 : progA[153]? = some (.jmp 154) := by rw [progA_eq]; rfl
@[simp] theorem at_154 : progA[154]? = some (.jmp 2) := by rw [progA_eq]; rfl

/-! ## A section's body as a sequential program -/

/-- The words the bodies read. -/
def regName (x : String) : Bool :=
  x == "pl" || x == "onext" || x == "faux" || x == "mhead" || x == "minuse" || x == "mprev" ||
  x == "mnext"

/-- An instruction a body may hold: no choice, no switch, loads only
of the slab's words, stores only to them, the lock's locals left
alone, and one read-modify-write: the exchange that clears a frame's
owner word (the frame's return). A bad path's primitive is a step
that does nothing. -/
def seqOK : Instr → Bool
  | .assign x _ => x != "l" && x != "me" && x != "self" && x != "old"
  | .load x r => x != "l" && x != "me" && x != "self" && x != "old" && regName r.name
  | .store r _ => regName r.name
  | .xchg x r _ => x == "_" && r.name == "fown"
  | .br _ _ | .jmp _ | .prim _ => true
  | _ => false

/-- What a body's exchange reads: the owner word of a frame that is
the slab's. A run is of steps that read so; that is what lets a run
be carried over other CPUs' steps, which change the owner words of
frames that are not the slab's (`Agree`). -/
def rdOK (g : Store) (c : Cpu) : Instr → Bool
  | .xchg _ r _ => g r.name (r.eval c) == 2
  | _ => true

/-- One step of a CPU inside a body, on memory and the CPU alone. -/
def exec1 (g : Store) (c : Cpu) : Option (Store × Cpu) :=
  if critBody c.pc then
    match progA[c.pc]? with
    | some ins => if seqOK ins && rdOK g c ins then some (execInstr g c 0 ins) else none
    | none => none
  else none

/-- The object whose first word an instruction reads or writes. -/
def touch (c : Cpu) : Instr → Option Nat
  | .load _ r => if r.name = "onext" then some (r.eval c) else none
  | .store r _ => if r.name = "onext" then some (r.eval c) else none
  | _ => none

def touched (c : Cpu) : Option Nat := (progA[c.pc]?).bind (touch c)

/-- What a body's pcs say of whose pointer slab_free was given: a
bad path is taken only for one that is not the caller's own, and the
push is begun only for one that is. -/
def bodyOK (c : Cpu) : Prop :=
  ((c.pc = 114 ∨ c.pc = 121) → c.l "hd" = 0) ∧ (c.pc = 124 → c.l "hd" ≠ 0)

/-- After exactly `m` steps of the body, none of which touches an
object of `F` and each at a pc `bodyOK` allows, `post`. -/
def Wp (F : Nat → Prop) : Nat → Store → Cpu → (Store → Cpu → Prop) → Prop
  | 0, g, c, post => post g c
  | m + 1, g, c, post =>
    match exec1 g c with
    | some r => ((∀ i, touched c = some i → ¬ F i) ∧ bodyOK c) ∧ Wp F m r.1 r.2 post
    | none => False

variable {F : Nat → Prop}

theorem Wp.succ {m : Nat} {g : Store} {c : Cpu} {post : Store → Cpu → Prop}
    (h : Wp F (m + 1) g c post) :
    ∃ r, exec1 g c = some r ∧ ((∀ i, touched c = some i → ¬ F i) ∧ bodyOK c) ∧
      Wp F m r.1 r.2 post := by
  unfold Wp at h
  cases he : exec1 g c with
  | none => simp [he] at h
  | some r => exact ⟨r, rfl, by simpa [he] using h⟩

theorem Wp.mono {post post' : Store → Cpu → Prop} (hpp : ∀ g c, post g c → post' g c) :
    ∀ {m : Nat} {g : Store} {c : Cpu}, Wp F m g c post → Wp F m g c post'
  | 0, _, _, h => hpp _ _ h
  | m + 1, g, c, h => by
    obtain ⟨r, he, hs, hw⟩ := h.succ
    unfold Wp; simp only [he]; exact ⟨hs, Wp.mono hpp hw⟩

/-- A run of `j` steps into a run of at most `B` is a run of at most
`j + B`. -/
theorem Wp.bind {post : Store → Cpu → Prop} {B B' : Nat} :
    ∀ {j : Nat} {g : Store} {c : Cpu}, j + B ≤ B' →
      Wp F j g c (fun g' c' => ∃ m, m ≤ B ∧ Wp F m g' c' post) → ∃ m, m ≤ B' ∧ Wp F m g c post
  | 0, _, _, hB, h => by
    obtain ⟨m, hm, hw⟩ := h
    exact ⟨m, by omega, hw⟩
  | j + 1, g, c, hB, h => by
    obtain ⟨r, he, hs, hw⟩ := h.succ
    obtain ⟨m, hm, hw'⟩ := Wp.bind (B' := B' - 1) (by omega) hw
    refine ⟨m + 1, by omega, ?_⟩
    unfold Wp; simp only [he]; exact ⟨hs, hw'⟩

/-- A run of at most `B1` into a run of at most `B2`. -/
theorem Wp.seq {post Q : Store → Cpu → Prop} {B1 B2 B' : Nat} {g : Store} {c : Cpu}
    (hB : B1 + B2 ≤ B') (h1 : ∃ m, m ≤ B1 ∧ Wp F m g c Q)
    (h2 : ∀ g' c', Q g' c' → ∃ m, m ≤ B2 ∧ Wp F m g' c' post) : ∃ m, m ≤ B' ∧ Wp F m g c post := by
  obtain ⟨m, hm, hw⟩ := h1
  exact Wp.bind (j := m) (B := B2) (by omega) (Wp.mono h2 hw)

/-- Run the next steps of a body by computation. -/
macro "run_simp" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [Wp, exec1, touched, touch, bodyOK, critBody, seqOK, rdOK, regName, execInstr, Expr.eval,
      Cond.eval, Ref.eval, Ref.scalar, Ref.at, upd_apply, Store.set_def, $ls,*])

theorem exec1_body {g : Store} {c : Cpu} {r : Store × Cpu} (h : exec1 g c = some r) :
    critBody c.pc := by
  unfold exec1 at h
  split at h
  · assumption
  · cases h

/-- A step of the body is the system's step. -/
theorem exec1_step {n : Nat} {s : Sys n} {k : Fin n} {r : Store × Cpu}
    (h : exec1 s.g (s.cpu k) = some r) (v : Nat) :
    step progA s k v = { s with g := r.1, cpu := upd s.cpu k r.2 } := by
  unfold exec1 at h
  split at h
  · cases hi : progA[(s.cpu k).pc]? with
    | none => simp [hi] at h
    | some ins =>
      simp only [hi] at h
      by_cases hs : seqOK ins = true
      · by_cases hrd : rdOK s.g (s.cpu k) ins = true
        · simp only [hs, hrd, Bool.and_self, ite_true, Option.some.injEq] at h
          subst h
          cases ins <;> simp [seqOK] at hs <;> simp [step, hi, execInstr]
        · simp [hs, hrd] at h
      · simp [hs] at h
  · cases h

theorem regName_cases {x : String} (h : regName x = true) :
    x = "pl" ∨ x = "onext" ∨ x = "faux" ∨ x = "mhead" ∨ x = "minuse" ∨ x = "mprev" ∨
    x = "mnext" := by
  have h' : (((((x = "pl" ∨ x = "onext") ∨ x = "faux") ∨ x = "mhead") ∨ x = "minuse") ∨
      x = "mprev") ∨ x = "mnext" := by simpa [regName] using h
  rcases h' with (((((e | e) | e) | e) | e) | e) | e <;> simp [e]

/-- A step of the body leaves every word that is not the slab's or a
frame's owner word, the lock's locals and the CPU's index alone. -/
theorem exec1_frame {g : Store} {c : Cpu} {r : Store × Cpu} (h : exec1 g c = some r) :
    (∀ x i, regName x = false → x ≠ "fown" → r.1 x i = g x i) ∧ r.2.l "l" = c.l "l" ∧
    r.2.l "old" = c.l "old" ∧ r.2.id = c.id := by
  unfold exec1 at h
  split at h
  · cases hi : progA[c.pc]? with
    | none => simp [hi] at h
    | some ins =>
      simp only [hi] at h
      by_cases hs : seqOK ins = true
      · by_cases hrd : rdOK g c ins = true
        · simp only [hs, hrd, Bool.and_self, ite_true, Option.some.injEq] at h
          subst h
          cases ins <;> simp [seqOK] at hs <;> simp [execInstr, upd_apply, hs]
          case assign x e => exact ⟨fun h => absurd h.symm hs.1.1.1, fun h => absurd h.symm hs.2⟩
          case load x r =>
            exact ⟨fun h => absurd h.symm hs.1.1.1.1, fun h => absurd h.symm hs.1.2⟩
          case store r e =>
            intro x i hx hx'
            have : x ≠ r.name := fun e => by rw [e, hs] at hx; cases hx
            simp [Store.set_def, this]
          case xchg x r e =>
            exact fun y i _ hy' e _ => absurd e hy'
        · simp [hs, hrd] at h
      · simp [hs] at h
  · cases h

/-- Two memories that agree on the slab's words, but for the first
words of the objects of `F`, and on which frames are the slab's. -/
def Agree (F : Nat → Prop) (g g2 : Store) : Prop :=
  (∀ x i, regName x = true → x ≠ "onext" → g2 x i = g x i) ∧
  (∀ i, ¬ F i → g2 "onext" i = g "onext" i) ∧ (∀ f, g2 "fown" f = 2 ↔ g "fown" f = 2)

/-- The body reads only the slab's words, and no first word of an
object of `F`. -/
theorem exec1_congr {g g2 : Store} {c : Cpu} {r : Store × Cpu} (ha : Agree F g g2)
    (h : exec1 g c = some r) (hsafe : ∀ i, touched c = some i → ¬ F i) :
    ∃ r2, exec1 g2 c = some r2 ∧ r2.2 = r.2 ∧ Agree F r.1 r2.1 := by
  unfold exec1 at h ⊢
  split at h
  · rename_i hb
    simp only [hb, ite_true]
    cases hi : progA[c.pc]? with
    | none => simp [hi] at h
    | some ins =>
      simp only [hi] at h ⊢
      by_cases hs : seqOK ins = true
      · by_cases hrd : rdOK g c ins = true
        · have hrd2 : rdOK g2 c ins = true := by
            cases ins <;> simp [seqOK] at hs <;> simp [rdOK] at hrd ⊢
            case xchg x r e => rw [hs.2] at hrd ⊢; exact (ha.2.2 _).2 hrd
          simp only [hs, hrd, hrd2, Bool.and_self, ite_true, Option.some.injEq] at h ⊢
          subst h
          refine ⟨_, rfl, ?_, ?_⟩
          · cases ins <;> simp [seqOK] at hs <;> simp [execInstr]
            case load x r =>
              by_cases e : r.name = "onext"
              · have hf := hsafe (r.eval c) (by simp [touched, hi, touch, e])
                rw [e, ha.2.1 _ hf]
              · rw [ha.1 _ _ hs.2 e]
            case xchg x r e =>
              simp only [rdOK, beq_iff_eq] at hrd hrd2
              rw [hrd, hrd2]
          · cases ins <;> simp [seqOK] at hs <;> simp only [execInstr] <;> try exact ha
            case store r e =>
              obtain ⟨h1, h2, h3⟩ := ha
              have hne : "fown" ≠ r.name := fun e => by rw [← e] at hs; revert hs; decide
              refine ⟨fun x i hx hx' => ?_, fun i hi' => ?_, fun f => ?_⟩
              · simp only [Store.set_def]; rw [h1 x i hx hx']
              · simp only [Store.set_def]; rw [h2 i hi']
              · simp only [Store.set_def, hne, false_and, ite_false]; exact h3 f
            case xchg x r e =>
              obtain ⟨h1, h2, h3⟩ := ha
              have hn : r.name = "fown" := hs.2
              refine ⟨fun y i hy hy' => ?_, fun i hi' => ?_, fun f => ?_⟩
              · have : y ≠ r.name := fun e => by rw [e, hn] at hy; revert hy; decide
                simp only [Store.set_def, this, false_and, ite_false]; exact h1 y i hy hy'
              · simp only [Store.set_def, hn]
                have hne : ¬ ("onext" = "fown") := by decide
                simp only [hne, false_and, ite_false]; exact h2 i hi'
              · simp only [Store.set_def, hn]
                by_cases e1 : f = r.eval c
                · simp [e1]
                · simp only [e1, and_false, ite_false]; exact h3 f
        · simp [hs, hrd] at h
      · simp [hs] at h
  · cases h

theorem Wp.congr {post : Store → Cpu → Prop}
    (hpost : ∀ g g2 c, Agree F g g2 → post g c → post g2 c) :
    ∀ {m : Nat} {g g2 : Store} {c : Cpu}, Agree F g g2 → Wp F m g c post → Wp F m g2 c post
  | 0, _, _, _, ha, h => hpost _ _ _ ha h
  | m + 1, g, g2, c, ha, h => by
    obtain ⟨r, he, hs, hw⟩ := h.succ
    obtain ⟨r2, he2, hc, ha2⟩ := exec1_congr ha he hs.1
    unfold Wp; simp only [he2]; rw [hc]; exact ⟨hs, Wp.congr hpost ha2 hw⟩

/-! ## The invariant's clause for a CPU in a body -/

/-- The objects in other CPUs' hands: what a run of `k` must not
touch. -/
def Others {n : Nat} (V : Fin n → View) (k : Fin n) (i : Nat) : Prop :=
  ∃ j, j ≠ k ∧ (V j).hold = i ∧ i ≠ 0

/-- Where a run from inside a body ends: at a release, with the CPU's
facts for that pc and `Stable` under its view there. -/
def Post {n : Nat} (V : Fin n → View) (k : Fin n) (g' : Store) (c' : Cpu) : Prop :=
  relPc c'.pc ∧ CpuOK c' ∧ Stable g' (upd V k (view c'))

theorem others_upd {n : Nat} {V : Fin n → View} {k : Fin n} {v : View} {i : Nat}
    (h : Others V k i) : ∃ j, j ≠ k ∧ (upd V k v j).hold = i ∧ i ≠ 0 := by
  obtain ⟨j, hjk, hj, hi⟩ := h
  exact ⟨j, hjk, by simpa [upd_apply, hjk] using hj, hi⟩

/-- A free object is in no hand. -/
theorem Lists.free_unheld {n : Nat} {g : Store} {V : Fin n → View} {L P : Nat → List Nat}
    (h : Lists g V L P) {f o : Nat} (hf : SF g V f) (ho : o ∈ L f) (j : Fin n) :
    (V j).hold ≠ o := fun e => by
  have ho0 : o ≠ 0 := ((h.fr f hf).slot o ho).ne_zero hf.2.2.1 hf.1
  obtain ⟨-, -, d, -⟩ := h.held j (e ▸ ho0)
  rw [e, h.free_frame hf ho] at d
  exact d ho

theorem upd_upd {α : Type} [DecidableEq α] {β : Type} (f : α → β) (k : α) (a b : β) :
    upd (upd f k a) k b = upd f k b := by
  funext x; by_cases e : x = k <;> simp [upd_apply, e]

/-- A run that ends slab_alloc's body with the object `o` of class
`cl` in hand. -/
theorem pop_post {n : Nat} {V : Fin n → View} (k : Fin n) {g' : Store} {c' : Cpu} {o cl : Nat}
    (hpc : c'.pc = 68) (ho : c'.l "o" = o) (ho0 : o ≠ 0) (hcc : c'.l "c" = cl)
    (hl : c'.l "l" = 1) (hhd : c'.l "hd" = 0) (hfit : c'.l "size" ≤ SZ cl)
    (hS : Stable g' (upd V k ⟨o, cl, 0, none, 0⟩)) : Post V k g' c' := by
  refine ⟨Or.inl hpc, by simp [CpuOK, hpc, hl, hhd, hcc, hfit], ?_⟩
  have : view c' = ⟨o, cl, 0, none, 0⟩ := by simp [view, hv, hpc, ho, ho0, hcc]
  rw [this]; exact hS

/-- The pop: the first free object of the class's first frame. -/
theorem pop_run {n : Nat} {g : Store} {c : Cpu} {V : Fin n → View} {L P : Nat → List Nat}
    (k : Fin n) (hp : c.pc = 55) (hL : Lists g (upd V k View.idle) L P)
    (hq : ∀ j, j ≠ k → (V j).grow = 0 ∧ (V j).top = none ∧ (V j).own = 0)
    (hc : c.l "c" < 8) (hpl : g "pl" (c.l "c") = c.l "f") (hf0 : c.l "f" ≠ 0)
    (hl : c.l "l" = 1) (hhd : c.l "hd" = 0) (hfit : c.l "size" ≤ SZ (c.l "c")) :
    ∃ m, m ≤ 13 ∧ Wp (Others V k) m g c (Post V k) := by
  have hq' : ∀ j, j ≠ k → (upd V k View.idle j).grow = 0 ∧ (upd V k View.idle j).top = none ∧
      (upd V k View.idle j).own = 0 := fun j hj => by simpa [upd_apply, hj] using hq j hj
  obtain ⟨hdl, -⟩ := hL.dl _ hc
  have hfP : c.l "f" ∈ P (c.l "c") := by
    rcases hdl.head with ⟨e, -⟩ | ⟨-, r, hr⟩
    · exact absurd (hpl ▸ e) hf0
    · rw [hr, hpl]; exact List.mem_cons_self
  obtain ⟨hsf, hfc, hmh⟩ := hL.cls hc hfP
  have hoL : g "mhead" (c.l "f") ∈ L (c.l "f") := (hL.fr _ hsf).ch.head_mem hmh
  have hnF : ¬ Others V k (g "mhead" (c.l "f")) := by
    intro hF
    obtain ⟨j, -, hj, -⟩ := others_upd (v := View.idle) hF
    exact hL.free_unheld hsf hoL j hj
  by_cases hh : g "onext" (g "mhead" (c.l "f")) = 0
  · by_cases hnx : g "mnext" (c.l "f") = 0
    · refine ⟨11, by omega, ?_⟩
      run_simp [hp, hnF, hh, hnx]
      refine pop_post k (o := g "mhead" (c.l "f")) (cl := c.l "c") rfl (by simp [upd_apply]) hmh
        (by simp [upd_apply]) (by simp [upd_apply, hl])
        (by simp [upd_apply, hhd]) (by simpa [upd_apply] using hfit) ?_
      have := hL.pop_last k hq' (by simp [View.idle]) (by simp [View.idle]) hc hpl hf0 hh
        (g' := (((g.set "mhead" (c.l "f") 0).set "minuse" (c.l "f") (g "minuse" (c.l "f") + 1)).set
          "pl" (c.l "c") 0).set "mnext" (c.l "f") 0)
        (fun x => by simp [Store.set_def]) (fun x => by simp [Store.set_def])
        (fun x => by simp [Store.set_def]) (fun x => by simp [Store.set_def, hh])
        (fun x => by simp [Store.set_def]) (fun x => by simp [Store.set_def, hnx])
        (fun x => by simp [Store.set_def]) (fun x => by simp [Store.set_def, hnx])
      rwa [upd_upd, hfc] at this
    · refine ⟨13, by omega, ?_⟩
      run_simp [hp, hnF, hh, hnx]
      refine pop_post k (o := g "mhead" (c.l "f")) (cl := c.l "c") rfl (by simp [upd_apply]) hmh
        (by simp [upd_apply]) (by simp [upd_apply, hl])
        (by simp [upd_apply, hhd]) (by simpa [upd_apply] using hfit) ?_
      have := hL.pop_last k hq' (by simp [View.idle]) (by simp [View.idle]) hc hpl hf0 hh
        (g' := ((((g.set "mhead" (c.l "f") 0).set "minuse" (c.l "f") (g "minuse" (c.l "f") + 1)).set
          "pl" (c.l "c") (g "mnext" (c.l "f"))).set "mprev" (g "mnext" (c.l "f")) 0).set
          "mnext" (c.l "f") 0)
        (fun x => by simp [Store.set_def]) (fun x => by simp [Store.set_def])
        (fun x => by simp [Store.set_def]) (fun x => by simp [Store.set_def, hh])
        (fun x => by simp [Store.set_def]) (fun x => by simp [Store.set_def])
        (fun x => by simp [Store.set_def]) (fun x => by simp [Store.set_def, hnx])
      rwa [upd_upd, hfc] at this
  · refine ⟨6, by omega, ?_⟩
    run_simp [hp, hnF, hh]
    refine pop_post k (o := g "mhead" (c.l "f")) (cl := c.l "c") rfl (by simp [upd_apply]) hmh
        (by simp [upd_apply]) (by simp [upd_apply, hl])
      (by simp [upd_apply, hhd]) (by simpa [upd_apply] using hfit) ?_
    have := hL.pop_keep k hq' (by simp [View.idle]) (by simp [View.idle]) hc hpl hf0 hh
      (g' := (g.set "mhead" (c.l "f") (g "onext" (g "mhead" (c.l "f")))).set "minuse" (c.l "f")
        (g "minuse" (c.l "f") + 1))
      (fun x => by simp [Store.set_def]) (fun x => by simp [Store.set_def])
      (fun x => by simp [Store.set_def]) (fun x => by simp [Store.set_def])
      (fun x => by simp [Store.set_def]) (fun x => by simp [Store.set_def])
      (fun x => by simp [Store.set_def]) (fun x => by simp [Store.set_def])
    rwa [upd_upd, hfc] at this

/-! ## The carve -/

/-- A frame being carved: `i` of its objects are on its chain, and
memory is as `g0` but for the frame's class and head and the first
words of its objects. -/
structure CarveSt (g0 g : Store) (f cl i : Nat) (Lk : List Nat) : Prop where
  same : ∀ w x, (w = "onext" → ¬ Slot cl f x) → (w = "mhead" → x ≠ f) → (w = "faux" → x ≠ f) →
    g w x = g0 w x
  faux : g "faux" f = cl
  ch : Chain (Nxt g) (g "mhead" f) Lk
  nd : Lk.Nodup
  sl : ∀ o, o ∈ Lk → ∃ j, j < i ∧ o = f + j * SZ cl
  len : Lk.length = i

/-- Where the carve ends: at pc 50 with every object of the frame on
its chain. `l0` is the locals the carve does not write. -/
def Carved (g0 : Store) (f cl : Nat) (l0 : String → Nat) (i0 : Nat) (g' : Store) (c' : Cpu) :
    Prop :=
  c'.pc = 50 ∧ c'.id = i0 ∧ (∀ x, x ≠ "o" → x ≠ "h" → x ≠ "off" → c'.l x = l0 x) ∧
  ∃ Lf, CarveSt g0 g' f cl (NO cl) Lf

/-- The carve with `i` objects done and `r` to go: seven steps an
object. -/
theorem carve_walk {F : Nat → Prop} {g0 : Store} {f cl : Nat} {l0 : String → Nat} {i0 : Nat}
    (hf0 : f ≠ 0) (hcl : cl < 8) (hnF : ∀ x, Slot cl f x → ¬ F x)
    (h0s : l0 "sz" = SZ cl) (h0b : l0 "base" = f) (h0f : l0 "f" = f) :
    ∀ (r i : Nat) (Lk : List Nat) (g : Store) (c : Cpu), c.pc = 43 → c.id = i0 →
      (∀ x, x ≠ "o" → x ≠ "h" → x ≠ "off" → c.l x = l0 x) →
      c.l "off" = i * SZ cl → i + r = NO cl → c.l "off" + r * SZ cl = 4096 →
      CarveSt g0 g f cl i Lk →
      ∃ m, m ≤ 7 * r + 1 ∧ Wp F m g c (Carved g0 f cl l0 i0)
  | 0, i, Lk, g, c, hp, hid, hfr, hoff, hir, htot, hst => by
    have hs : c.l "sz" = SZ cl := by rw [hfr "sz" (by decide) (by decide) (by decide), h0s]
    have hsz := SZ_cases hcl
    have hlt : ¬ c.l "off" + SZ cl < 4097 := by omega
    refine ⟨1, by omega, ?_⟩
    run_simp [hp, hs, hlt]
    have e : i = NO cl := by omega
    exact ⟨rfl, hid, hfr, Lk, e ▸ hst⟩
  | r + 1, i, Lk, g, c, hp, hid, hfr, hoff, hir, htot, hst => by
    have hs : c.l "sz" = SZ cl := by rw [hfr "sz" (by decide) (by decide) (by decide), h0s]
    have hb : c.l "base" = f := by rw [hfr "base" (by decide) (by decide) (by decide), h0b]
    have hff : c.l "f" = f := by rw [hfr "f" (by decide) (by decide) (by decide), h0f]
    have hsz := SZ_cases hcl
    rw [Nat.succ_mul] at htot
    have hlt : c.l "off" + SZ cl < 4097 := by omega
    have hslot : Slot cl f (f + c.l "off") := ⟨i, by omega, by rw [hoff]⟩
    have hfresh : f + c.l "off" ∉ Lk := fun hm => by
      obtain ⟨j, hj, e⟩ := hst.sl _ hm
      rw [hoff] at e
      have : j * SZ cl = i * SZ cl := by omega
      have hpos : 0 < SZ cl := by omega
      exact absurd (Nat.eq_of_mul_eq_mul_right hpos this) (by omega)
    refine Wp.bind (j := 7) (B := 7 * r + 1) (by omega) ?_
    run_simp [hp, hs, hb, hff, hlt, hnF _ hslot]
    refine carve_walk hf0 hcl hnF h0s h0b h0f r (i + 1) ((f + c.l "off") :: Lk) _ _ rfl hid
      (fun x h1 h2 h3 => ?_) ?_ (by omega) ?_ ?_
    · simp [upd_apply, h1, h2, h3, hfr x h1 h2 h3]
    · simp [upd_apply, hoff, Nat.succ_mul]
    · simp [upd_apply]; omega
    · exact
        { same := fun w x h1 h2 h3 => by
            have e1 : ¬ (w = "onext" ∧ x = f + c.l "off") := fun ⟨a, b⟩ => h1 a (b ▸ hslot)
            have e2 : ¬ (w = "mhead" ∧ x = f) := fun ⟨a, b⟩ => h2 a b
            simp only [Store.set_def, e1, e2, ite_false]
            exact hst.same w x h1 h2 h3
          faux := by simp [Store.set_def]; exact hst.faux
          ch := by
            simp only [Store.set_def]; simp
            refine Chain.cons (h' := g "mhead" f) (by omega) (by simp [Nxt, Store.set_def]) ?_
            exact hst.ch.congr_on (R' := Nxt _) (fun a ha b => by
              have hne : a ≠ f + c.l "off" := fun e => hfresh (e ▸ ha)
              simp [Nxt, Store.set_def, hne])
          nd := List.nodup_cons.2 ⟨hfresh, hst.nd⟩
          sl := fun o ho => by
            rcases List.mem_cons.1 ho with e | ho
            · exact ⟨i, by omega, by rw [e, hoff]⟩
            · obtain ⟨j, hj, e⟩ := hst.sl o ho
              exact ⟨j, by omega, e⟩
          len := by simp [hst.len] }

theorem NO_SZ {c : Nat} (h : c < 8) : NO c * SZ c = 4096 := by
  rcases SZ_cases h with ⟨-, e, e'⟩ | ⟨-, e, e'⟩ | ⟨-, e, e'⟩ | ⟨-, e, e'⟩ | ⟨-, e, e'⟩ |
    ⟨-, e, e'⟩ | ⟨-, e, e'⟩ | ⟨-, e, e'⟩ <;> rw [e, e']

/-- The bound on a body, in model steps: seven for each object carved
from a frame, at most 256 of them, and twenty-three around the carve.
slab_free's body, with its walk of two steps an object, is shorter. -/
def BODY_MAX : Nat := 23 + 7 * 256

/-- The grow's body and the pop after it, from the store of the
frame's class to the release. -/
theorem grow_run {n : Nat} {g : Store} {c : Cpu} {V : Fin n → View} {L P : Nat → List Nat}
    (k : Fin n) (hp : c.pc = 39) (hL : Lists g (upd V k ⟨0, 0, c.l "f", none, 0⟩) L P)
    (hf0 : c.l "f" ≠ 0)
    (hq : ∀ j, j ≠ k → (V j).grow = 0 ∧ (V j).top = none ∧ (V j).own = 0)
    (hc : c.l "c" < 8) (hsz : c.l "sz" = SZ (c.l "c")) (hpl : g "pl" (c.l "c") = 0)
    (hl : c.l "l" = 1) (hhd : c.l "hd" = 0) (hfit : c.l "size" ≤ SZ (c.l "c")) :
    ∃ m, m ≤ BODY_MAX ∧ Wp (Others V k) m g c (Post V k) := by
  have hq' : ∀ j, j ≠ k → (upd V k ⟨0, 0, c.l "f", none, 0⟩ j).grow = 0 ∧
      (upd V k ⟨0, 0, c.l "f", none, 0⟩ j).top = none ∧
      (upd V k ⟨0, 0, c.l "f", none, 0⟩ j).own = 0 := fun j hj => by
    simpa [upd_apply, hj] using hq j hj
  obtain ⟨hfr, -, -⟩ := hL.grow k (by simpa using hf0)
  simp only [upd_same] at hfr
  have hnF : ∀ x, Slot (c.l "c") (c.l "f") x → ¬ Others V k x := fun x hx hF => by
    obtain ⟨j, -, hj, hx0⟩ := others_upd (v := ⟨0, 0, c.l "f", none, 0⟩) hF
    obtain ⟨a, -, -, -⟩ := hL.held j (hj ▸ hx0)
    rw [hj, hx.frame hc hfr] at a
    exact a.2.2.2 k (by simp)
  have hno := SZ_cases hc
  refine Wp.bind (j := 4) (B := (7 * NO (c.l "c") + 1) + 18) (by unfold BODY_MAX; omega) ?_
  run_simp [hp]
  refine Wp.seq (Q := Carved g (c.l "f") (c.l "c") (upd c.l "base" (c.l "f")) c.id)
    (Nat.le_refl _)
    (carve_walk hf0 hc hnF (by simp [upd_apply, hsz]) (by simp [upd_apply]) (by simp [upd_apply])
      (NO (c.l "c")) 0 [] _ _ rfl rfl (fun x h1 h2 h3 => by simp [upd_apply, h3])
      (by simp [upd_apply]) (by simp) (by simp [upd_apply]; exact NO_SZ hc)
      { same := fun w x h1 h2 h3 => by
          have e1 : ¬ (w = "faux" ∧ x = c.l "f") := fun ⟨a, b⟩ => h3 a b
          have e2 : ¬ (w = "mhead" ∧ x = c.l "f") := fun ⟨a, b⟩ => h2 a b
          simp [Store.set_def, e1, e2]
        faux := by simp [Store.set_def]
        ch := by simp [Store.set_def]; exact Chain.nil
        nd := List.nodup_nil
        sl := fun o ho => by simp at ho
        len := rfl }) ?_
  rintro g' c' ⟨hp', hid', hfr', Lf, hst⟩
  have hcf : c'.l "f" = c.l "f" := by
    rw [hfr' "f" (by decide) (by decide) (by decide)]; simp [upd_apply]
  have hcc : c'.l "c" = c.l "c" := by
    rw [hfr' "c" (by decide) (by decide) (by decide)]; simp [upd_apply]
  have hl' : c'.l "l" = 1 := by
    rw [hfr' "l" (by decide) (by decide) (by decide)]; simp [upd_apply, hl]
  have hhd' : c'.l "hd" = 0 := by
    rw [hfr' "hd" (by decide) (by decide) (by decide)]; simp [upd_apply, hhd]
  have hsize' : c'.l "size" = c.l "size" := by
    rw [hfr' "size" (by decide) (by decide) (by decide)]; simp [upd_apply]
  refine Wp.bind (j := 5) (B := 13) (Nat.le_refl _) ?_
  run_simp [hp', hcf, hcc]
  have hL3 := hL.grown k hq' (c := c.l "c") (f := c.l "f") (hd := g' "mhead" (c.l "f")) (Lf := Lf)
    (g' := (((g'.set "minuse" (c.l "f") 0).set "mprev" (c.l "f") 0).set "mnext" (c.l "f") 0).set
      "pl" (c.l "c") (c.l "f"))
    (by simp) hf0 hc hpl
    (fun x => by
      simp [Store.set_def]
      exact hst.same "fown" x (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (fun h => absurd h (by decide)))
    (fun x => by
      by_cases e : x = c.l "f"
      · simp [Store.set_def, e, hst.faux]
      · simp [Store.set_def, e]
        exact hst.same "faux" x (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (fun _ => e))
    (fun x hx => by
      simp [Store.set_def]
      exact hst.same "onext" x (fun _ => hx) (fun h => absurd h (by decide)) (fun h => absurd h (by decide)))
    (fun x => by
      by_cases e : x = c.l "f"
      · simp [Store.set_def, e]
      · simp [Store.set_def, e]
        exact hst.same "mhead" x (fun h => absurd h (by decide)) (fun _ => e) (fun h => absurd h (by decide)))
    (fun x => by
      by_cases e : x = c.l "f"
      · simp [Store.set_def, e]
      · simp [Store.set_def, e]
        exact hst.same "minuse" x (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (fun h => absurd h (by decide)))
    (fun x => by
      by_cases e : x = c.l "c"
      · simp [Store.set_def, e]
      · simp [Store.set_def, e]
        exact hst.same "pl" x (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (fun h => absurd h (by decide)))
    (fun x => by
      by_cases e : x = c.l "f"
      · simp [Store.set_def, e]
      · simp [Store.set_def, e]
        exact hst.same "mnext" x (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (fun h => absurd h (by decide)))
    (fun x => by
      by_cases e : x = c.l "f"
      · simp [Store.set_def, e]
      · simp [Store.set_def, e]
        exact hst.same "mprev" x (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (fun h => absurd h (by decide)))
    (hst.ch.congr_on (R' := Nxt _) (fun a _ b => by simp [Nxt, Store.set_def]))
    hst.nd hst.sl hst.len
  simp only [upd_same, upd_upd] at hL3
  exact pop_run k rfl hL3 hq (by rw [hcc]; exact hc) (by simp [Store.set_def, hcc, hcf])
    (by rw [hcf]; exact hf0) hl' hhd' (by rw [hsize', hcc]; exact hfit)

/-! ## slab_free's body -/

/-- The class's size, by doubling: four steps a class. -/
theorem size_walk {F : Nat → Prop} {cl : Nat} : ∀ (r i : Nat) (g : Store) (c : Cpu),
    c.pc = 108 → c.l "c" = cl → i + r = cl → c.l "i" = i → c.l "sz" = SZ i →
    ∃ m, m ≤ 4 * r + 1 ∧ Wp F m g c (fun g' c' => g' = g ∧ c'.pc = 112 ∧ c'.id = c.id ∧
      c'.l "sz" = SZ cl ∧ ∀ x, x ≠ "sz" → x ≠ "i" → c'.l x = c.l x)
  | 0, i, g, c, hp, hc, hir, hi, hs => by
    have hlt : ¬ c.l "i" < c.l "c" := by omega
    refine ⟨1, by omega, ?_⟩
    run_simp [hp, hlt]
    have e : i = cl := by omega
    exact e ▸ hs
  | r + 1, i, g, c, hp, hc, hir, hi, hs => by
    have hlt : c.l "i" < c.l "c" := by omega
    refine Wp.bind (j := 4) (B := 4 * r + 1) (by omega) ?_
    run_simp [hp, hlt]
    obtain ⟨m, hm, hw⟩ := size_walk (F := F) (cl := cl) r (i + 1) g
      { pc := 108, id := c.id, l := upd (upd c.l "sz" (c.l "sz" + c.l "sz")) "i" (c.l "i" + 1) }
      rfl (by simp [upd_apply, hc]) (by omega) (by simp [upd_apply, hi])
      (by simp [upd_apply, hs, SZ_succ])
    exact ⟨m, hm, Wp.mono (fun g' c' ⟨a, b, d, e, f⟩ => ⟨a, b, d, e, fun x h1 h2 => by
      rw [f x h1 h2]; simp [upd_apply, h1, h2]⟩) hw⟩

/-- The walk of a frame's free objects for `p`: three steps an
object. It ends with `x` 0 and `p` not among them, or `x` not 0 and
`p` one of them. -/
theorem walk_run {F : Nat → Prop} {p : Nat} : ∀ (Ls : List Nat) (x : Nat) (g : Store) (c : Cpu),
    c.pc = 117 → c.l "p" = p → c.l "x" = x → Chain (Nxt g) x Ls → (∀ o, o ∈ Ls → ¬ F o) →
    ∃ m, m ≤ 3 * Ls.length + 1 ∧ Wp F m g c (fun g' c' => g' = g ∧ c'.pc = 120 ∧ c'.id = c.id ∧
      (∀ y, y ≠ "x" → c'.l y = c.l y) ∧
      ((c'.l "x" = 0 ∧ p ∉ Ls) ∨ (c'.l "x" ≠ 0 ∧ p ∈ Ls)))
  | [], x, g, c, hp, hpp, hx, hch, _ => by
    have hx0 : c.l "x" = 0 := by rw [hx]; cases hch; rfl
    refine ⟨1, by simp, ?_⟩
    run_simp [hp, hx0]
  | a :: T, x, g, c, hp, hpp, hx, hch, hF => by
    cases hch with
    | cons h0 hr hc' =>
      rename_i h'
      have hr' : g "onext" a = h' := hr
      by_cases e : a = p
      · subst e
        refine ⟨1, by simp, ?_⟩
        run_simp [hp, hx, hpp]
        exact h0
      · refine Wp.bind (j := 3) (B := 3 * T.length + 1) (by simp; omega) ?_
        run_simp [hp, hx, hpp, e, h0, hF a List.mem_cons_self, hr']
        obtain ⟨m, hm, hw⟩ := walk_run (F := F) (p := p) T h' g
          { pc := 117, id := c.id, l := upd c.l "x" h' } rfl (by simp [upd_apply, hpp])
          (by simp [upd_apply]) hc' (fun o ho => hF o (List.mem_cons_of_mem _ ho))
        refine ⟨m, hm, Wp.mono (fun g' c' ⟨a1, b, d, f, q⟩ => ⟨a1, b, d, fun y hy => by
          rw [f y hy]; simp [upd_apply, hy], ?_⟩) hw⟩
        rcases q with ⟨q1, q2⟩ | ⟨q1, q2⟩
        · exact Or.inl ⟨q1, fun e' => e e'.symm, q2⟩
        · exact Or.inr ⟨q1, Or.inr q2⟩

/-- Where the bad path of the remainder ends: at the release, with
nothing written. -/
def ScanBad (g : Store) (c : Cpu) (g' : Store) (c' : Cpu) : Prop :=
  g' = g ∧ c'.pc = 152 ∧ c'.id = c.id ∧ c'.l "l" = c.l "l"

/-- Where the walk ends: at the test of what it found, with nothing
written, the class read, and `x` 0 exactly when `p` is not a free
object of the frame. -/
def ScanEnd (g : Store) (c : Cpu) (cl p : Nat) (Lf : List Nat) (g' : Store) (c' : Cpu) : Prop :=
  g' = g ∧ c'.pc = 120 ∧ c'.id = c.id ∧ c'.l "c" = cl ∧
  (∀ y, y ≠ "c" → y ≠ "sz" → y ≠ "i" → y ≠ "r" → y ≠ "x" → c'.l y = c.l y) ∧
  ((c'.l "x" = 0 ∧ p ∉ Lf) ∨ (c'.l "x" ≠ 0 ∧ p ∈ Lf))

/-- slab_free's body to the end of the walk: the class's size, the
test of the remainder, the walk. -/
theorem free_scan {F : Nat → Prop} {g : Store} {c : Cpu} {f p cl : Nat} {Lf : List Nat}
    (hp : c.pc = 105) (hf : c.l "f" = f) (hpp : c.l "p" = p) (hcl : g "faux" f = cl)
    (hc8 : cl < 8) (hch : Chain (Nxt g) (g "mhead" f) Lf) (hF : ∀ o, o ∈ Lf → ¬ F o)
    (hlen : Lf.length ≤ 256) :
    (c.l "hd" = 0 → c.l "off" % SZ cl ≠ 0 → ∃ m, m ≤ 36 ∧ Wp F m g c (ScanBad g c)) ∧
    (c.l "off" % SZ cl = 0 → ∃ m, m ≤ 36 + 3 * 256 ∧ Wp F m g c (ScanEnd g c cl p Lf)) := by
  have key : ∃ m, m ≤ 3 + (4 * cl + 1) ∧ Wp F m g c (fun g' c' => g' = g ∧ c'.pc = 112 ∧
      c'.id = c.id ∧ c'.l "sz" = SZ cl ∧ c'.l "c" = cl ∧
      ∀ x, x ≠ "sz" → x ≠ "i" → x ≠ "c" → c'.l x = c.l x) := by
    refine Wp.bind (j := 3) (B := 4 * cl + 1) (Nat.le_refl _) ?_
    run_simp [hp, hf, hcl]
    obtain ⟨m, hm, hw⟩ := size_walk (F := F) (cl := cl) cl 0 g
      { pc := 108, id := c.id, l := upd (upd (upd c.l "c" cl) "sz" 16) "i" 0 }
      rfl (by simp [upd_apply]) (by simp) (by simp [upd_apply]) (by simp [upd_apply, SZ_zero])
    exact ⟨m, hm, Wp.mono (fun g' c' ⟨a, b, d, e, q⟩ => ⟨a, b, d, e,
      by rw [q "c" (by decide) (by decide)]; simp [upd_apply],
      fun x h1 h2 h3 => by rw [q x h1 h2]; simp [upd_apply, h1, h2, h3]⟩) hw⟩
  constructor
  · intro hhd hr
    refine Wp.seq (B1 := 3 + (4 * cl + 1)) (B2 := 4) (by omega) key ?_
    rintro g' c' ⟨rfl, hp', hid', hs', hc', hfr'⟩
    refine ⟨4, Nat.le_refl _, ?_⟩
    have ho : c'.l "off" = c.l "off" := hfr' "off" (by decide) (by decide) (by decide)
    have hhd' : c'.l "hd" = 0 := by rw [hfr' "hd" (by decide) (by decide) (by decide)]; exact hhd
    have hne : ¬ c'.l "off" % SZ cl = 0 := by rw [ho]; exact hr
    run_simp [hp', hs', hne, hhd']
    exact ⟨rfl, rfl, hid', by simpa [upd_apply] using hfr' "l" (by decide) (by decide) (by decide)⟩
  · intro hr
    refine Wp.seq (B1 := 3 + (4 * cl + 1)) (B2 := 3 + (3 * 256 + 1)) (by omega) key ?_
    rintro g' c' ⟨rfl, hp', hid', hs', hc', hfr'⟩
    have ho : c'.l "off" = c.l "off" := hfr' "off" (by decide) (by decide) (by decide)
    have hff : c'.l "f" = f := by rw [hfr' "f" (by decide) (by decide) (by decide)]; exact hf
    have hp2 : c'.l "p" = p := by rw [hfr' "p" (by decide) (by decide) (by decide)]; exact hpp
    have he : c'.l "off" % SZ cl = 0 := by rw [ho]; exact hr
    refine Wp.bind (j := 3) (B := 3 * 256 + 1) (Nat.le_refl _) ?_
    run_simp [hp', hs', he, hff]
    obtain ⟨m, hm, hw⟩ := walk_run (F := F) (p := p) Lf (g' "mhead" f) g'
      { pc := 117, id := c'.id, l := upd (upd c'.l "r" 0) "x" (g' "mhead" f) }
      rfl (by simp [upd_apply, hp2]) (by simp [upd_apply]) hch hF
    refine ⟨m, by omega, Wp.mono (fun g'' c'' ⟨a, b, d, q, r⟩ => ⟨a, b, d.trans hid', ?_, ?_, r⟩) hw⟩
    · rw [q "c" (by decide)]; simp [upd_apply, hc']
    · intro y h1 h2 h3 h4 h5
      rw [q y h5]; simp [upd_apply, h4, h5]
      exact hfr' y h2 h3 h1

/-- A run that ends slab_free's body with nothing in hand. -/
theorem free_post {n : Nat} {V : Fin n → View} (k : Fin n) {g' : Store} {c' : Cpu}
    (hpc : c'.pc = 152) (hl : c'.l "l" = 1) (hS : Stable g' (upd V k View.idle)) :
    Post V k g' c' := by
  refine ⟨Or.inr hpc, by simp [CpuOK, hpc, hl], ?_⟩
  have : view c' = View.idle := by simp [view, hv, hpc, View.idle]
  rw [this]; exact hS

/-- slab_free's body for any number at all that is in no other
hand: the bad path, with nothing written. -/
theorem free_run_wild {n : Nat} {g : Store} {c : Cpu} {V : Fin n → View} {L P : Nat → List Nat}
    (k : Fin n) (hp : c.pc = 105) (hL : Lists g (upd V k View.idle) L P)
    (hsf : SF g (upd V k View.idle) (c.l "f")) (hfp : c.l "f" = frameOf (c.l "p"))
    (hoff : c.l "off" = c.l "p" - c.l "f") (hp0 : c.l "p" ≠ 0) (hl : c.l "l" = 1)
    (hhd : c.l "hd" = 0) (hdisc : ∀ j, j ≠ k → (V j).hold ≠ c.l "p") :
    ∃ m, m ≤ BODY_MAX ∧ Wp (Others V k) m g c (Post V k) := by
  have hfr := hL.fr _ hsf
  have hc8 := hsf.2.2.1
  have hno := SZ_cases hc8
  have hlen : (L (c.l "f")).length ≤ 256 := by have := hfr.cnt; omega
  have hF : ∀ o, o ∈ L (c.l "f") → ¬ Others V k o := fun o ho hF => by
    obtain ⟨j, -, hj, -⟩ := others_upd (v := View.idle) hF
    exact hL.free_unheld hsf ho j hj
  obtain ⟨hbad, hend⟩ := free_scan (F := Others V k) (p := c.l "p") hp rfl rfl rfl hc8 hfr.ch hF hlen
  by_cases hr : c.l "off" % SZ (g "faux" (c.l "f")) = 0
  · refine Wp.seq (B2 := 3) (by unfold BODY_MAX; omega) (hend hr) ?_
    rintro g' c' ⟨rfl, hp', hid', hc', hfr', hx⟩
    have hl' : c'.l "l" = 1 := by
      rw [hfr' "l" (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hl
    rcases hx with ⟨hx0, hnm⟩ | ⟨hx0, -⟩
    · exfalso
      have hfp' := hfp
      unfold frameOf at hfp'
      have hslot : Slot (g' "faux" (c.l "f")) (c.l "f") (c.l "p") :=
        Slot.of_mod hc8 (by omega) (by have := hsf.1.2; omega) (by rw [← hoff]; exact hr)
      rcases hL.cover _ hsf _ hslot with hm | ⟨j, hj⟩
      · exact hnm hm
      · by_cases ej : j = k
        · subst ej; simp [View.idle] at hj; exact hp0 hj.symm
        · simp [upd_apply, ej] at hj; exact hdisc j ej hj
    · refine ⟨3, Nat.le_refl _, ?_⟩
      have hhd' : c'.l "hd" = 0 := by
        rw [hfr' "hd" (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hhd
      run_simp [hp', hx0, hhd']
      exact free_post k rfl (by simpa using hl') ⟨L, P, hL⟩
  · refine Wp.seq (B2 := 0) (by unfold BODY_MAX; omega) (hbad hhd hr) ?_
    rintro g' c' ⟨rfl, hp', hid', hl'⟩
    exact ⟨0, Nat.le_refl _, free_post k hp' (by rw [hl', hl]) ⟨L, P, hL⟩⟩

/-- slab_free's body for the caller's own object: the push, and the
frame's joining its class's list or going back to the frame
allocator. -/
theorem free_run_own {n : Nat} {g : Store} {c : Cpu} {V : Fin n → View} {L P : Nat → List Nat}
    (k : Fin n) {hc0 : Nat} (hp : c.pc = 105)
    (hL : Lists g (upd V k ⟨c.l "p", hc0, 0, none, 0⟩) L P)
    (hq : ∀ j, j ≠ k → (V j).grow = 0 ∧ (V j).top = none ∧ (V j).own = 0)
    (hfp : c.l "f" = frameOf (c.l "p")) (hoff : c.l "off" = c.l "p" - c.l "f")
    (hp0 : c.l "p" ≠ 0) (hl : c.l "l" = 1) (hhd : c.l "hd" ≠ 0) :
    ∃ m, m ≤ BODY_MAX ∧ Wp (Others V k) m g c (Post V k) := by
  have hq' : ∀ j, j ≠ k → (upd V k ⟨c.l "p", hc0, 0, none, 0⟩ j).grow = 0 ∧
      (upd V k ⟨c.l "p", hc0, 0, none, 0⟩ j).top = none ∧
      (upd V k ⟨c.l "p", hc0, 0, none, 0⟩ j).own = 0 := fun j hj => by
    simpa [upd_apply, hj] using hq j hj
  obtain ⟨hsf, hslot, hnl, -⟩ := hL.held k (by simpa using hp0)
  simp only [upd_same] at hsf hslot hnl
  have hfr := hL.fr _ hsf
  have hc8 := hsf.2.2.1
  have hno := SZ_cases hc8
  have hlen : (L (frameOf (c.l "p"))).length ≤ 256 := by have := hfr.cnt; omega
  have hF : ∀ o, o ∈ L (frameOf (c.l "p")) → ¬ Others V k o := fun o ho hF => by
    obtain ⟨j, -, hj, -⟩ := others_upd (v := ⟨c.l "p", hc0, 0, none, 0⟩) hF
    exact hL.free_unheld hsf ho j hj
  have hnFp : ¬ Others V k (c.l "p") := fun hF => by
    obtain ⟨j, hjk, hj, -⟩ := others_upd (v := ⟨c.l "p", hc0, 0, none, 0⟩) hF
    have := hL.apart k j (fun e => hjk e.symm) (by simpa using hp0)
    simp only [upd_same] at this
    exact this hj.symm
  obtain ⟨-, hend⟩ := free_scan (F := Others V k) (p := c.l "p") hp hfp rfl rfl hc8 hfr.ch hF hlen
  have hr : c.l "off" % SZ (g "faux" (frameOf (c.l "p"))) = 0 := by
    have := (hslot.bounds hc8).2.2
    rw [hoff, hfp]; exact this
  refine Wp.seq (B2 := 21) (by unfold BODY_MAX; omega) (hend hr) ?_
  rintro g' c' ⟨rfl, hp', hid', hc', hfr', hx⟩
  have hx0 : c'.l "x" = 0 := by
    rcases hx with ⟨a, -⟩ | ⟨-, hm⟩
    · exact a
    · exact absurd hm hnl
  have hf' : c'.l "f" = frameOf (c.l "p") := by
    rw [hfr' "f" (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hfp
  have hp2 : c'.l "p" = c.l "p" := hfr' "p" (by decide) (by decide) (by decide) (by decide) (by decide)
  have hl' : c'.l "l" = 1 := by
    rw [hfr' "l" (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hl
  have hhd' : c'.l "hd" ≠ 0 := by
    rw [hfr' "hd" (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hhd
  have hvv : upd V k View.idle = upd (upd V k ⟨c.l "p", hc0, 0, none, 0⟩) k View.idle := by
    rw [upd_upd]
  by_cases hm0 : g' "mhead" (frameOf (c.l "p")) = 0
  · -- the frame was full: it joins its class's list
    have hfn : frameOf (c.l "p") ∉ P (g' "faux" (frameOf (c.l "p"))) := fun hx =>
      (hL.cls hc8 hx).2.2 hm0
    by_cases hnx : g' "pl" (g' "faux" (frameOf (c.l "p"))) = 0
    · refine ⟨14, by omega, ?_⟩
      run_simp [hp', hx0, hf', hp2, hc', hm0, hnx, hnFp, hhd']
      refine free_post k rfl (by simpa [upd_apply] using hl') ?_
      rw [hvv]
      exact hL.push_join k hq' (by simp) (p := c.l "p") (by simp) hp0 hm0 (fun x => by simp [Store.set_def, hm0, hnx]) (fun x => by simp [Store.set_def, hm0, hnx]) (fun x => by simp [Store.set_def, hm0, hnx]) (fun x => by simp [Store.set_def, hm0, hnx]) (fun x => by simp [Store.set_def, hm0, hnx]) (fun x => by simp [Store.set_def, hm0, hnx]) (fun x => by simp [Store.set_def, hm0, hnx])
        (fun x => by simp [Store.set_def, hm0, hnx])
    · have hne : g' "pl" (g' "faux" (frameOf (c.l "p"))) ≠ frameOf (c.l "p") := fun e => by
        rcases (hL.dl _ hc8).1.head with ⟨e0, -⟩ | ⟨-, r, hr⟩
        · exact hnx e0
        · exact hfn (by rw [hr, e]; exact List.mem_cons_self)
      refine ⟨16, by omega, ?_⟩
      run_simp [hp', hx0, hf', hp2, hc', hm0, hnx, hnFp, hhd']
      refine free_post k rfl (by simpa [upd_apply] using hl') ?_
      rw [hvv]
      exact hL.push_join k hq' (by simp) (p := c.l "p") (by simp) hp0 hm0 (fun x => by simp [Store.set_def, hm0, hnx]) (fun x => by simp [Store.set_def, hm0, hnx]) (fun x => by simp [Store.set_def, hm0, hnx]) (fun x => by simp [Store.set_def, hm0, hnx]) (fun x => by simp [Store.set_def, hm0, hnx]) (fun x => by simp [Store.set_def, hm0, hnx]) (fun x => by simp [Store.set_def, hm0, hnx])
        (fun x => by
          by_cases e : x = frameOf (c.l "p")
          · simp [Store.set_def, e, Ne.symm hne, hm0, hnx]
          · simp [Store.set_def, e, hnx, hm0])
  · by_cases hn : g' "minuse" (frameOf (c.l "p")) - 1 = 0
    · by_cases hpv : g' "mprev" (frameOf (c.l "p")) = 0
      · by_cases hnx : g' "mnext" (frameOf (c.l "p")) = 0
        · -- the class's only listed frame: kept
          refine ⟨13, by omega, ?_⟩
          run_simp [hp', hx0, hf', hp2, hc', hm0, hn, hpv, hnx, hnFp, hhd']
          refine free_post k rfl (by simpa [upd_apply] using hl') ?_
          rw [hvv]
          exact hL.push_keep k hq' (by simp) (p := c.l "p") (by simp) hp0 hm0 (fun x => by simp [Store.set_def, hm0, hn, hpv, hnx]) (fun x => by simp [Store.set_def, hm0, hn, hpv, hnx]) (fun x => by simp [Store.set_def, hm0, hn, hpv, hnx]) (fun x => by simp [Store.set_def, hm0, hn, hpv, hnx]) (fun x => by simp [Store.set_def, hm0, hn, hpv, hnx]) (fun x => by simp [Store.set_def, hm0, hn, hpv, hnx]) (fun x => by simp [Store.set_def, hm0, hn, hpv, hnx]) (fun x => by simp [Store.set_def, hm0, hn, hpv, hnx])
        · -- the head of the list goes back
          refine ⟨20, by omega, ?_⟩
          run_simp [hp', hx0, hf', hp2, hc', hm0, hn, hpv, hnx, hnFp, hhd', hsf.2.1]
          refine free_post k rfl (by simpa [upd_apply] using hl') ?_
          rw [hvv]
          exact hL.push_ret k hq' (by simp) (p := c.l "p") (by simp) hp0 hm0 hn (fun x => by simp [Store.set_def, hm0, hn, hpv, hnx]) (fun x => by simp [Store.set_def, hm0, hn, hpv, hnx])
            (fun x hx => by simp [Store.set_def, hx, hm0, hn, hpv, hnx]) (fun x hx => by simp [Store.set_def, hx, hm0, hn, hpv, hnx])
            (fun x hx => by simp [Store.set_def, hx, hm0, hn, hpv, hnx]) (fun x => by simp [Store.set_def, hm0, hn, hpv, hnx])
            (fun x => by simp [Store.set_def, hm0, hn, hpv, hnx]) (fun x => by simp [Store.set_def, hm0, hn, hpv, hnx])
      · by_cases hnx : g' "mnext" (frameOf (c.l "p")) = 0
        · -- the last of the list goes back
          refine ⟨19, by omega, ?_⟩
          run_simp [hp', hx0, hf', hp2, hc', hm0, hn, hpv, hnx, hnFp, hhd', hsf.2.1]
          refine free_post k rfl (by simpa [upd_apply] using hl') ?_
          rw [hvv]
          exact hL.push_ret k hq' (by simp) (p := c.l "p") (by simp) hp0 hm0 hn (fun x => by simp [Store.set_def, hm0, hn, hpv, hnx]) (fun x => by simp [Store.set_def, hm0, hn, hpv, hnx])
            (fun x hx => by simp [Store.set_def, hx, hm0, hn, hpv, hnx]) (fun x hx => by simp [Store.set_def, hx, hm0, hn, hpv, hnx])
            (fun x hx => by simp [Store.set_def, hx, hm0, hn, hpv, hnx]) (fun x => by simp [Store.set_def, hm0, hn, hpv, hnx])
            (fun x => by simp [Store.set_def, hm0, hn, hpv, hnx]) (fun x => by simp [Store.set_def, hm0, hn, hpv, hnx])
        · -- a frame between two goes back
          refine ⟨21, by omega, ?_⟩
          run_simp [hp', hx0, hf', hp2, hc', hm0, hn, hpv, hnx, hnFp, hhd', hsf.2.1]
          refine free_post k rfl (by simpa [upd_apply] using hl') ?_
          rw [hvv]
          exact hL.push_ret k hq' (by simp) (p := c.l "p") (by simp) hp0 hm0 hn (fun x => by simp [Store.set_def, hm0, hn, hpv, hnx]) (fun x => by simp [Store.set_def, hm0, hn, hpv, hnx])
            (fun x hx => by simp [Store.set_def, hx, hm0, hn, hpv, hnx]) (fun x hx => by simp [Store.set_def, hx, hm0, hn, hpv, hnx])
            (fun x hx => by simp [Store.set_def, hx, hm0, hn, hpv, hnx]) (fun x => by simp [Store.set_def, hm0, hn, hpv, hnx])
            (fun x => by simp [Store.set_def, hm0, hn, hpv, hnx]) (fun x => by simp [Store.set_def, hm0, hn, hpv, hnx])
    · -- the frame keeps an object out
      refine ⟨9, by omega, ?_⟩
      run_simp [hp', hx0, hf', hp2, hc', hm0, hn, hnFp, hhd']
      refine free_post k rfl (by simpa [upd_apply] using hl') ?_
      rw [hvv]
      exact hL.push_keep k hq' (by simp) (p := c.l "p") (by simp) hp0 hm0 (fun x => by simp [Store.set_def, hm0, hn]) (fun x => by simp [Store.set_def, hm0, hn]) (fun x => by simp [Store.set_def, hm0, hn]) (fun x => by simp [Store.set_def, hm0, hn]) (fun x => by simp [Store.set_def, hm0, hn]) (fun x => by simp [Store.set_def, hm0, hn]) (fun x => by simp [Store.set_def, hm0, hn]) (fun x => by simp [Store.set_def, hm0, hn])

end MemoryManagement.Slab2
