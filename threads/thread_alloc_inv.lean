-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Tactics
import threads.thread_alloc
import threads.thread_alloc_list

/-!
# threads/thread_alloc_inv.lean

The thread cache's invariant, and its three sections as sequential
runs (HACKING.md, the module recipe, 13; vm/kva_region_inv.lean and
memory_management/slab_alloc/slab_inv.lean are what this follows).

Every word of the cache is written inside the lock's sections, by
code with no choice in it, so of a CPU inside a section's body the
invariant says: run alone from here it reaches its release within
`m` steps, `m` at most `BODY_MAX`, and `Stable` holds there with its
view the one it has at the release (`Wp`, `Post`).

As in the slab, a word of the structure is also a client's: a
record's link is the cache's while the record is cached and the
zombie list's while it is out (threads/thread_life.lean pushes an
exited thread through it). So a run carries the set of records in
other hands and proves at every step that it touches none (`F`,
`Wp`'s first conjunct).

A CPU's view (`view`): the record in its hand, from the step that
made it or the release of the pop that returned it to the last
instruction of the push that caches it.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000

namespace Threads.Alloc
open Model

variable {cap : Nat}

/-! ## Roles by pc -/

/-- Inside a section, its release included: the boot's push, the
take, the pop, the drop of a place given back, thread_free's push
and its drop. -/
def inCrit (pc : Nat) : Prop :=
  (18 ≤ pc ∧ pc ≤ 23) ∨ (34 ≤ pc ∧ pc ≤ 38) ∨ (48 ≤ pc ∧ pc ≤ 56) ∨ (78 ≤ pc ∧ pc ≤ 80) ∨
  (98 ≤ pc ∧ pc ≤ 103) ∨ (112 ≤ pc ∧ pc ≤ 114)
/-- Inside the body of a section that writes the cache: before its
release. The take's and the drops' sections write the live count
alone and are not bodies here: their steps are argued one pc at a
time (thread_alloc_step.lean, thread_alloc_cap.lean). -/
def critBody (pc : Nat) : Prop := (18 ≤ pc ∧ pc ≤ 22) ∨ (48 ≤ pc ∧ pc ≤ 55) ∨ (98 ≤ pc ∧ pc ≤ 102)
/-- At a release. -/
def relPc (pc : Nat) : Prop := pc = 23 ∨ pc = 56 ∨ pc = 103
/-- Holds a ticket: from the fetch-add to the release. -/
def holding (pc : Nat) : Prop :=
  (13 ≤ pc ∧ pc ≤ 23) ∨ (29 ≤ pc ∧ pc ≤ 38) ∨ (43 ≤ pc ∧ pc ≤ 56) ∨ (73 ≤ pc ∧ pc ≤ 80) ∨
  (93 ≤ pc ∧ pc ≤ 103) ∨ (107 ≤ pc ∧ pc ≤ 114)
/-- `sv` was just read from `lk_owner`. -/
def freshSv (pc : Nat) : Prop :=
  pc = 14 ∨ pc = 17 ∨ pc = 30 ∨ pc = 33 ∨ pc = 44 ∨ pc = 47 ∨ pc = 74 ∨ pc = 77 ∨ pc = 94 ∨
  pc = 97 ∨ pc = 108 ∨ pc = 111
/-- Where `t` is the record in the CPU's hand, or THREAD_NONE. -/
def heldPc (pc : Nat) : Prop :=
  (4 ≤ pc ∧ pc ≤ 22) ∨ (56 ≤ pc ∧ pc ≤ 83) ∨ (85 ≤ pc ∧ pc ≤ 102)

instance : DecidablePred critBody := fun pc => by unfold critBody; infer_instance
instance : DecidablePred heldPc := fun pc => by unfold heldPc; infer_instance

/-- The record in a CPU's hand: the one `unit_new` just made, in `u`
until it is assigned; else `t` where it is one. -/
def view (c : Cpu) : Nat :=
  if (c.pc = 7 ∧ c.l "ub" = 0) ∨ c.pc = 8 ∨ (c.pc = 65 ∧ c.l "ub" = 0) ∨ c.pc = 66 then c.l "u"
  else if heldPc c.pc then c.l "t" else 0

/-- What one CPU's locals satisfy outside the sections' bodies. The
fourth clause is "Creation never blocks": the refill is reached only
by a caller that may block. -/
def CpuOK (c : Cpu) : Prop :=
  ((4 ≤ c.pc ∧ c.pc ≤ 8 ∨ 59 ≤ c.pc ∧ c.pc ≤ 66) → c.l "t" = 0) ∧
  ((6 ≤ c.pc ∧ c.pc ≤ 8 ∨ 64 ≤ c.pc ∧ c.pc ≤ 66) → c.l "u" ≠ 0) ∧
  ((11 ≤ c.pc ∧ c.pc ≤ 17 ∨ 88 ≤ c.pc ∧ c.pc ≤ 97) → c.l "t" ≠ 0) ∧
  ((61 ≤ c.pc ∧ c.pc ≤ 68) → c.l "mb" ≠ 0)

/-! ## The program by pc

One lemma per instruction, so a run or a step looks its instruction up
without walking `prog_eq` (generated from it). -/

@[simp] theorem at_0 : (prog cap)[0]? = some (.br .tt 119) := by rw [prog_eq]; rfl
@[simp] theorem at_1 : (prog cap)[1]? = some (.choose "op" (.lit 2)) := by rw [prog_eq]; rfl
@[simp] theorem at_2 : (prog cap)[2]? = some (.br (.eq (.var "op") (.lit 0)) 27) := by rw [prog_eq]; rfl
@[simp] theorem at_3 : (prog cap)[3]? = some (.assign "t" (.sym "THREAD_NONE" 0)) := by rw [prog_eq]; rfl
@[simp] theorem at_4 : (prog cap)[4]? = some (.choose "u" (.lit 64)) := by rw [prog_eq]; rfl
@[simp] theorem at_5 : (prog cap)[5]? = some (.assign "u" (.add (.var "u") (.lit 1))) := by rw [prog_eq]; rfl
@[simp] theorem at_6 : (prog cap)[6]? = some (.cas "ub" (Ref.at "born" (.var "u")) (.lit 0) (.lit 1)) := by rw [prog_eq]; rfl
@[simp] theorem at_7 : (prog cap)[7]? = some (.br (.eq (.var "ub") (.lit 0)) 10) := by rw [prog_eq]; rfl
@[simp] theorem at_8 : (prog cap)[8]? = some (.assign "t" (.var "u")) := by rw [prog_eq]; rfl
@[simp] theorem at_9 : (prog cap)[9]? = some (.jmp 10) := by rw [prog_eq]; rfl
@[simp] theorem at_10 : (prog cap)[10]? = some (.br (.ne (.var "t") (.sym "THREAD_NONE" 0)) 26) := by rw [prog_eq]; rfl
@[simp] theorem at_11 : (prog cap)[11]? = some (.prim "preempt_disable") := by rw [prog_eq]; rfl
@[simp] theorem at_12 : (prog cap)[12]? = some (.fetchAdd "tk" (Ref.scalar "lk_next") (.lit 1)) := by rw [prog_eq]; rfl
@[simp] theorem at_13 : (prog cap)[13]? = some (.load "sv" (Ref.scalar "lk_owner")) := by rw [prog_eq]; rfl
@[simp] theorem at_14 : (prog cap)[14]? = some (.br (.ne (.var "sv") (.var "tk")) 18) := by rw [prog_eq]; rfl
@[simp] theorem at_15 : (prog cap)[15]? = some (.prim "pause") := by rw [prog_eq]; rfl
@[simp] theorem at_16 : (prog cap)[16]? = some (.load "sv" (Ref.scalar "lk_owner")) := by rw [prog_eq]; rfl
@[simp] theorem at_17 : (prog cap)[17]? = some (.jmp 14) := by rw [prog_eq]; rfl
@[simp] theorem at_18 : (prog cap)[18]? = some (.load "h" (Ref.scalar "chead")) := by rw [prog_eq]; rfl
@[simp] theorem at_19 : (prog cap)[19]? = some (.store (Ref.at "cnext" (.var "t")) (.var "h")) := by rw [prog_eq]; rfl
@[simp] theorem at_20 : (prog cap)[20]? = some (.store (Ref.scalar "chead") (.var "t")) := by rw [prog_eq]; rfl
@[simp] theorem at_21 : (prog cap)[21]? = some (.load "nf" (Ref.scalar "cfree")) := by rw [prog_eq]; rfl
@[simp] theorem at_22 : (prog cap)[22]? = some (.store (Ref.scalar "cfree") (.add (.var "nf") (.lit 1))) := by rw [prog_eq]; rfl
@[simp] theorem at_23 : (prog cap)[23]? = some (.fetchAdd "_" (Ref.scalar "lk_owner") (.lit 1)) := by rw [prog_eq]; rfl
@[simp] theorem at_24 : (prog cap)[24]? = some (.prim "preempt_enable") := by rw [prog_eq]; rfl
@[simp] theorem at_25 : (prog cap)[25]? = some (.jmp 26) := by rw [prog_eq]; rfl
@[simp] theorem at_26 : (prog cap)[26]? = some (.jmp 118) := by rw [prog_eq]; rfl
@[simp] theorem at_27 : (prog cap)[27]? = some (.prim "preempt_disable") := by rw [prog_eq]; rfl
@[simp] theorem at_28 : (prog cap)[28]? = some (.fetchAdd "tk" (Ref.scalar "lk_next") (.lit 1)) := by rw [prog_eq]; rfl
@[simp] theorem at_29 : (prog cap)[29]? = some (.load "sv" (Ref.scalar "lk_owner")) := by rw [prog_eq]; rfl
@[simp] theorem at_30 : (prog cap)[30]? = some (.br (.ne (.var "sv") (.var "tk")) 34) := by rw [prog_eq]; rfl
@[simp] theorem at_31 : (prog cap)[31]? = some (.prim "pause") := by rw [prog_eq]; rfl
@[simp] theorem at_32 : (prog cap)[32]? = some (.load "sv" (Ref.scalar "lk_owner")) := by rw [prog_eq]; rfl
@[simp] theorem at_33 : (prog cap)[33]? = some (.jmp 30) := by rw [prog_eq]; rfl
@[simp] theorem at_34 : (prog cap)[34]? = some (.load "nl" (Ref.scalar "clive")) := by rw [prog_eq]; rfl
@[simp] theorem at_35 : (prog cap)[35]? = some (.br (.lt (.var "nl") (.sym "thread_cap" cap)) 38) := by rw [prog_eq]; rfl
@[simp] theorem at_36 : (prog cap)[36]? = some (.store (Ref.scalar "clive") (.add (.var "nl") (.lit 1))) := by rw [prog_eq]; rfl
@[simp] theorem at_37 : (prog cap)[37]? = some (.jmp 38) := by rw [prog_eq]; rfl
@[simp] theorem at_38 : (prog cap)[38]? = some (.fetchAdd "_" (Ref.scalar "lk_owner") (.lit 1)) := by rw [prog_eq]; rfl
@[simp] theorem at_39 : (prog cap)[39]? = some (.prim "preempt_enable") := by rw [prog_eq]; rfl
@[simp] theorem at_40 : (prog cap)[40]? = some (.br (.lt (.var "nl") (.sym "thread_cap" cap)) 84) := by rw [prog_eq]; rfl
@[simp] theorem at_41 : (prog cap)[41]? = some (.prim "preempt_disable") := by rw [prog_eq]; rfl
@[simp] theorem at_42 : (prog cap)[42]? = some (.fetchAdd "tk" (Ref.scalar "lk_next") (.lit 1)) := by rw [prog_eq]; rfl
@[simp] theorem at_43 : (prog cap)[43]? = some (.load "sv" (Ref.scalar "lk_owner")) := by rw [prog_eq]; rfl
@[simp] theorem at_44 : (prog cap)[44]? = some (.br (.ne (.var "sv") (.var "tk")) 48) := by rw [prog_eq]; rfl
@[simp] theorem at_45 : (prog cap)[45]? = some (.prim "pause") := by rw [prog_eq]; rfl
@[simp] theorem at_46 : (prog cap)[46]? = some (.load "sv" (Ref.scalar "lk_owner")) := by rw [prog_eq]; rfl
@[simp] theorem at_47 : (prog cap)[47]? = some (.jmp 44) := by rw [prog_eq]; rfl
@[simp] theorem at_48 : (prog cap)[48]? = some (.load "t" (Ref.scalar "chead")) := by rw [prog_eq]; rfl
@[simp] theorem at_49 : (prog cap)[49]? = some (.br (.ne (.var "t") (.sym "THREAD_NONE" 0)) 56) := by rw [prog_eq]; rfl
@[simp] theorem at_50 : (prog cap)[50]? = some (.load "h" (Ref.at "cnext" (.var "t"))) := by rw [prog_eq]; rfl
@[simp] theorem at_51 : (prog cap)[51]? = some (.store (Ref.scalar "chead") (.var "h")) := by rw [prog_eq]; rfl
@[simp] theorem at_52 : (prog cap)[52]? = some (.store (Ref.at "cnext" (.var "t")) (.sym "THREAD_NONE" 0)) := by rw [prog_eq]; rfl
@[simp] theorem at_53 : (prog cap)[53]? = some (.load "nf" (Ref.scalar "cfree")) := by rw [prog_eq]; rfl
@[simp] theorem at_54 : (prog cap)[54]? = some (.store (Ref.scalar "cfree") (.sub (.var "nf") (.lit 1))) := by rw [prog_eq]; rfl
@[simp] theorem at_55 : (prog cap)[55]? = some (.jmp 56) := by rw [prog_eq]; rfl
@[simp] theorem at_56 : (prog cap)[56]? = some (.fetchAdd "_" (Ref.scalar "lk_owner") (.lit 1)) := by rw [prog_eq]; rfl
@[simp] theorem at_57 : (prog cap)[57]? = some (.prim "preempt_enable") := by rw [prog_eq]; rfl
@[simp] theorem at_58 : (prog cap)[58]? = some (.br (.eq (.var "t") (.sym "THREAD_NONE" 0)) 70) := by rw [prog_eq]; rfl
@[simp] theorem at_59 : (prog cap)[59]? = some (.choose "mb" (.lit 2)) := by rw [prog_eq]; rfl
@[simp] theorem at_60 : (prog cap)[60]? = some (.br (.ne (.var "mb") (.lit 0)) 69) := by rw [prog_eq]; rfl
@[simp] theorem at_61 : (prog cap)[61]? = some (.label "refill") := by rw [prog_eq]; rfl
@[simp] theorem at_62 : (prog cap)[62]? = some (.choose "u" (.lit 64)) := by rw [prog_eq]; rfl
@[simp] theorem at_63 : (prog cap)[63]? = some (.assign "u" (.add (.var "u") (.lit 1))) := by rw [prog_eq]; rfl
@[simp] theorem at_64 : (prog cap)[64]? = some (.cas "ub" (Ref.at "born" (.var "u")) (.lit 0) (.lit 1)) := by rw [prog_eq]; rfl
@[simp] theorem at_65 : (prog cap)[65]? = some (.br (.eq (.var "ub") (.lit 0)) 68) := by rw [prog_eq]; rfl
@[simp] theorem at_66 : (prog cap)[66]? = some (.assign "t" (.var "u")) := by rw [prog_eq]; rfl
@[simp] theorem at_67 : (prog cap)[67]? = some (.jmp 68) := by rw [prog_eq]; rfl
@[simp] theorem at_68 : (prog cap)[68]? = some (.jmp 69) := by rw [prog_eq]; rfl
@[simp] theorem at_69 : (prog cap)[69]? = some (.jmp 70) := by rw [prog_eq]; rfl
@[simp] theorem at_70 : (prog cap)[70]? = some (.br (.eq (.var "t") (.sym "THREAD_NONE" 0)) 83) := by rw [prog_eq]; rfl
@[simp] theorem at_71 : (prog cap)[71]? = some (.prim "preempt_disable") := by rw [prog_eq]; rfl
@[simp] theorem at_72 : (prog cap)[72]? = some (.fetchAdd "tk" (Ref.scalar "lk_next") (.lit 1)) := by rw [prog_eq]; rfl
@[simp] theorem at_73 : (prog cap)[73]? = some (.load "sv" (Ref.scalar "lk_owner")) := by rw [prog_eq]; rfl
@[simp] theorem at_74 : (prog cap)[74]? = some (.br (.ne (.var "sv") (.var "tk")) 78) := by rw [prog_eq]; rfl
@[simp] theorem at_75 : (prog cap)[75]? = some (.prim "pause") := by rw [prog_eq]; rfl
@[simp] theorem at_76 : (prog cap)[76]? = some (.load "sv" (Ref.scalar "lk_owner")) := by rw [prog_eq]; rfl
@[simp] theorem at_77 : (prog cap)[77]? = some (.jmp 74) := by rw [prog_eq]; rfl
@[simp] theorem at_78 : (prog cap)[78]? = some (.load "nl" (Ref.scalar "clive")) := by rw [prog_eq]; rfl
@[simp] theorem at_79 : (prog cap)[79]? = some (.store (Ref.scalar "clive") (.sub (.var "nl") (.lit 1))) := by rw [prog_eq]; rfl
@[simp] theorem at_80 : (prog cap)[80]? = some (.fetchAdd "_" (Ref.scalar "lk_owner") (.lit 1)) := by rw [prog_eq]; rfl
@[simp] theorem at_81 : (prog cap)[81]? = some (.prim "preempt_enable") := by rw [prog_eq]; rfl
@[simp] theorem at_82 : (prog cap)[82]? = some (.jmp 83) := by rw [prog_eq]; rfl
@[simp] theorem at_83 : (prog cap)[83]? = some (.jmp 85) := by rw [prog_eq]; rfl
@[simp] theorem at_84 : (prog cap)[84]? = some (.assign "t" (.sym "THREAD_NONE" 0)) := by rw [prog_eq]; rfl
@[simp] theorem at_85 : (prog cap)[85]? = some (.br (.ne (.var "t") (.sym "THREAD_NONE" 0)) 87) := by rw [prog_eq]; rfl
@[simp] theorem at_86 : (prog cap)[86]? = some (.jmp 87) := by rw [prog_eq]; rfl
@[simp] theorem at_87 : (prog cap)[87]? = some (.br (.ne (.var "t") (.sym "THREAD_NONE" 0)) 118) := by rw [prog_eq]; rfl
@[simp] theorem at_88 : (prog cap)[88]? = some (.label "live") := by rw [prog_eq]; rfl
@[simp] theorem at_89 : (prog cap)[89]? = some (.choose "x" (.lit 18446744073709551616)) := by rw [prog_eq]; rfl
@[simp] theorem at_90 : (prog cap)[90]? = some (.store (Ref.at "cnext" (.var "t")) (.var "x")) := by rw [prog_eq]; rfl
@[simp] theorem at_91 : (prog cap)[91]? = some (.prim "preempt_disable") := by rw [prog_eq]; rfl
@[simp] theorem at_92 : (prog cap)[92]? = some (.fetchAdd "tk" (Ref.scalar "lk_next") (.lit 1)) := by rw [prog_eq]; rfl
@[simp] theorem at_93 : (prog cap)[93]? = some (.load "sv" (Ref.scalar "lk_owner")) := by rw [prog_eq]; rfl
@[simp] theorem at_94 : (prog cap)[94]? = some (.br (.ne (.var "sv") (.var "tk")) 98) := by rw [prog_eq]; rfl
@[simp] theorem at_95 : (prog cap)[95]? = some (.prim "pause") := by rw [prog_eq]; rfl
@[simp] theorem at_96 : (prog cap)[96]? = some (.load "sv" (Ref.scalar "lk_owner")) := by rw [prog_eq]; rfl
@[simp] theorem at_97 : (prog cap)[97]? = some (.jmp 94) := by rw [prog_eq]; rfl
@[simp] theorem at_98 : (prog cap)[98]? = some (.load "h" (Ref.scalar "chead")) := by rw [prog_eq]; rfl
@[simp] theorem at_99 : (prog cap)[99]? = some (.store (Ref.at "cnext" (.var "t")) (.var "h")) := by rw [prog_eq]; rfl
@[simp] theorem at_100 : (prog cap)[100]? = some (.store (Ref.scalar "chead") (.var "t")) := by rw [prog_eq]; rfl
@[simp] theorem at_101 : (prog cap)[101]? = some (.load "nf" (Ref.scalar "cfree")) := by rw [prog_eq]; rfl
@[simp] theorem at_102 : (prog cap)[102]? = some (.store (Ref.scalar "cfree") (.add (.var "nf") (.lit 1))) := by rw [prog_eq]; rfl
@[simp] theorem at_103 : (prog cap)[103]? = some (.fetchAdd "_" (Ref.scalar "lk_owner") (.lit 1)) := by rw [prog_eq]; rfl
@[simp] theorem at_104 : (prog cap)[104]? = some (.prim "preempt_enable") := by rw [prog_eq]; rfl
@[simp] theorem at_105 : (prog cap)[105]? = some (.prim "preempt_disable") := by rw [prog_eq]; rfl
@[simp] theorem at_106 : (prog cap)[106]? = some (.fetchAdd "tk" (Ref.scalar "lk_next") (.lit 1)) := by rw [prog_eq]; rfl
@[simp] theorem at_107 : (prog cap)[107]? = some (.load "sv" (Ref.scalar "lk_owner")) := by rw [prog_eq]; rfl
@[simp] theorem at_108 : (prog cap)[108]? = some (.br (.ne (.var "sv") (.var "tk")) 112) := by rw [prog_eq]; rfl
@[simp] theorem at_109 : (prog cap)[109]? = some (.prim "pause") := by rw [prog_eq]; rfl
@[simp] theorem at_110 : (prog cap)[110]? = some (.load "sv" (Ref.scalar "lk_owner")) := by rw [prog_eq]; rfl
@[simp] theorem at_111 : (prog cap)[111]? = some (.jmp 108) := by rw [prog_eq]; rfl
@[simp] theorem at_112 : (prog cap)[112]? = some (.load "nl" (Ref.scalar "clive")) := by rw [prog_eq]; rfl
@[simp] theorem at_113 : (prog cap)[113]? = some (.store (Ref.scalar "clive") (.sub (.var "nl") (.lit 1))) := by rw [prog_eq]; rfl
@[simp] theorem at_114 : (prog cap)[114]? = some (.fetchAdd "_" (Ref.scalar "lk_owner") (.lit 1)) := by rw [prog_eq]; rfl
@[simp] theorem at_115 : (prog cap)[115]? = some (.prim "preempt_enable") := by rw [prog_eq]; rfl
@[simp] theorem at_116 : (prog cap)[116]? = some (.fetchAdd "_" (Ref.scalar "reaped") (.lit 1)) := by rw [prog_eq]; rfl
@[simp] theorem at_117 : (prog cap)[117]? = some (.jmp 118) := by rw [prog_eq]; rfl
@[simp] theorem at_118 : (prog cap)[118]? = some (.jmp 0) := by rw [prog_eq]; rfl

/-- The program is one text whatever the cap, but for the two
compares with it. -/
theorem prog_set : prog cap =
    ((prog 0).set 35 (.br (.lt (.var "nl") (.sym "thread_cap" cap)) 38)).set 40
      (.br (.lt (.var "nl") (.sym "thread_cap" cap)) 84) := by
  rw [prog_eq, prog_eq]; rfl

/-- So a section's body is the same instructions at every cap. -/
theorem prog_crit {pc : Nat} (h : critBody pc) : (prog 0)[pc]? = (prog cap)[pc]? := by
  unfold critBody at h
  rw [prog_set (cap := cap), List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]

/-! ## A section's body as a sequential program -/

/-- The words the bodies read and write. -/
def regName (x : String) : Bool := x == "chead" || x == "cnext" || x == "cfree"

/-- An instruction a body may hold: no choice, no switch, no
read-modify-write, memory only at the cache's words, and the lock's
locals left alone. -/
def seqOK : Instr → Bool
  | .assign x _ => x != "tk" && x != "sv"
  | .load x r => x != "tk" && x != "sv" && regName r.name
  | .store r _ => regName r.name
  | .br _ _ | .jmp _ => true
  | _ => false

/-- One step of a CPU inside a body, on memory and the CPU alone. -/
def exec1 (g : Store) (c : Cpu) : Option (Store × Cpu) :=
  if critBody c.pc then
    match (prog 0)[c.pc]? with
    | some ins => if seqOK ins then some (execInstr g c 0 ins) else none
    | none => none
  else none

/-- The record whose link an instruction reads or writes. -/
def touch (c : Cpu) : Instr → Option Nat
  | .load _ r => if r.name = "cnext" then some (r.eval c) else none
  | .store r _ => if r.name = "cnext" then some (r.eval c) else none
  | _ => none

def touched (c : Cpu) : Option Nat := ((prog 0)[c.pc]?).bind (touch c)

/-- After exactly `m` steps of the body, each of which touches only
records that were made and none of `F`, `post`. -/
def Wp (F : Nat → Prop) : Nat → Store → Cpu → (Store → Cpu → Prop) → Prop
  | 0, g, c, post => post g c
  | m + 1, g, c, post =>
    match exec1 g c with
    | some r => (∀ i, touched c = some i → ¬ F i ∧ g "born" i = 1) ∧ Wp F m r.1 r.2 post
    | none => False

variable {F : Nat → Prop}

theorem Wp.succ {m : Nat} {g : Store} {c : Cpu} {post : Store → Cpu → Prop}
    (h : Wp F (m + 1) g c post) :
    ∃ r, exec1 g c = some r ∧ (∀ i, touched c = some i → ¬ F i ∧ g "born" i = 1) ∧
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
  `(tactic| simp [Wp, exec1, touched, touch, critBody, seqOK, regName, execInstr, Expr.eval,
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
    step (prog cap) s k v = { s with g := r.1, cpu := upd s.cpu k r.2 } := by
  unfold exec1 at h
  split at h
  · rename_i hc
    rw [prog_crit (cap := cap) hc] at h
    cases hi : (prog cap)[(s.cpu k).pc]? with
    | none => simp [hi] at h
    | some ins =>
      simp only [hi] at h
      by_cases hs : seqOK ins = true
      · simp only [hs, ite_true, Option.some.injEq] at h
        subst h
        cases ins <;> simp [seqOK] at hs <;> simp [step, hi, execInstr]
      · simp [hs] at h
  · cases h

/-- A step of the body leaves every word that is not the cache's, the
lock's locals and the CPU's index alone. -/
theorem exec1_frame {g : Store} {c : Cpu} {r : Store × Cpu} (h : exec1 g c = some r) :
    (∀ x i, regName x = false → r.1 x i = g x i) ∧ r.2.l "tk" = c.l "tk" ∧
    r.2.l "sv" = c.l "sv" ∧ r.2.id = c.id := by
  unfold exec1 at h
  split at h
  · cases hi : (prog 0)[c.pc]? with
    | none => simp [hi] at h
    | some ins =>
      simp only [hi] at h
      by_cases hs : seqOK ins = true
      · simp only [hs, ite_true, Option.some.injEq] at h
        subst h
        cases ins <;> simp [seqOK] at hs <;> simp [execInstr, upd_apply, hs]
        case assign x e => exact ⟨fun h => absurd h.symm hs.1, fun h => absurd h.symm hs.2⟩
        case load x r =>
          exact ⟨fun h => absurd h.symm hs.1.1, fun h => absurd h.symm hs.1.2⟩
        case store r e =>
          intro x i hx
          have : x ≠ r.name := fun e => by rw [e, hs] at hx; cases hx
          simp [Store.set_def, this]
      · simp [hs] at h
  · cases h

/-- Two memories that agree on the cache's words, but for the links
of the records of `F`, the second with every record made in the
first still made. -/
def Agree (F : Nat → Prop) (g g2 : Store) : Prop :=
  (∀ i, g2 "chead" i = g "chead" i) ∧ (∀ i, g2 "cfree" i = g "cfree" i) ∧
  (∀ i, ¬ F i → g2 "cnext" i = g "cnext" i) ∧ (∀ t, g "born" t = 1 → g2 "born" t = 1)

theorem regName_cases {x : String} (h : regName x = true) :
    x = "chead" ∨ x = "cnext" ∨ x = "cfree" := by
  have h' : (x = "chead" ∨ x = "cnext") ∨ x = "cfree" := by simpa [regName] using h
  rcases h' with (e | e) | e <;> simp [e]

/-- The body reads only the cache's words, and no link of a
record of `F`. -/
theorem exec1_congr {g g2 : Store} {c : Cpu} {r : Store × Cpu} (ha : Agree F g g2)
    (h : exec1 g c = some r) (hsafe : ∀ i, touched c = some i → ¬ F i ∧ g "born" i = 1) :
    ∃ r2, exec1 g2 c = some r2 ∧ r2.2 = r.2 ∧ Agree F r.1 r2.1 := by
  unfold exec1 at h ⊢
  split at h
  · rename_i hb
    simp only [hb, ite_true]
    cases hi : (prog 0)[c.pc]? with
    | none => simp [hi] at h
    | some ins =>
      simp only [hi] at h ⊢
      by_cases hs : seqOK ins = true
      · simp only [hs, ite_true, Option.some.injEq] at h ⊢
        subst h
        refine ⟨_, rfl, ?_, ?_⟩
        · cases ins <;> simp [seqOK] at hs <;> simp [execInstr]
          case load x r =>
            rcases regName_cases hs.2 with e | e | e
            · rw [e, ha.1]
            · have hf := (hsafe (r.eval c) (by simp [touched, hi, touch, e])).1
              rw [e, ha.2.2.1 _ hf]
            · rw [e, ha.2.1]
        · cases ins <;> simp [seqOK] at hs <;> simp only [execInstr] <;> try exact ha
          case store r e =>
            obtain ⟨h1, h2, h3, h4⟩ := ha
            have hne : ¬ ("born" = r.name) := fun e => by
              rcases regName_cases hs with e' | e' | e' <;> rw [e'] at e <;> simp at e
            refine ⟨fun i => ?_, fun i => ?_, fun i hi' => ?_, fun f hf => ?_⟩
            · simp only [Store.set_def]; rw [h1]
            · simp only [Store.set_def]; rw [h2]
            · simp only [Store.set_def]; rw [h3 i hi']
            · simp only [Store.set_def, hne, false_and, ite_false] at hf ⊢; exact h4 f hf
      · simp [hs] at h
  · cases h

theorem Wp.congr {post : Store → Cpu → Prop}
    (hpost : ∀ g g2 c, Agree F g g2 → post g c → post g2 c) :
    ∀ {m : Nat} {g g2 : Store} {c : Cpu}, Agree F g g2 → Wp F m g c post → Wp F m g2 c post
  | 0, _, _, _, ha, h => hpost _ _ _ ha h
  | m + 1, g, g2, c, ha, h => by
    obtain ⟨r, he, hs, hw⟩ := h.succ
    obtain ⟨r2, he2, hc, ha2⟩ := exec1_congr ha he hs
    unfold Wp; simp only [he2]; rw [hc]
    exact ⟨fun i hi => ⟨(hs i hi).1, ha.2.2.2 i (hs i hi).2⟩, Wp.congr hpost ha2 hw⟩

/-- A run forbidden less is a run. -/
theorem Wp.monoF {F' : Nat → Prop} {post : Store → Cpu → Prop} (hF : ∀ i, F' i → F i) :
    ∀ {m : Nat} {g : Store} {c : Cpu}, Wp F m g c post → Wp F' m g c post
  | 0, _, _, h => h
  | m + 1, g, c, h => by
    obtain ⟨r, he, hs, hw⟩ := h.succ
    unfold Wp; simp only [he]
    exact ⟨fun i hi => ⟨fun hf => (hs i hi).1 (hF i hf), (hs i hi).2⟩, Wp.monoF hF hw⟩

theorem set_born_comm (g : Store) {x : String} (hx : x ≠ "born") (u i v : Nat) :
    (g.set "born" u 1).set x i v = (g.set x i v).set "born" u 1 := by
  funext a b
  simp only [Store.set_def]
  by_cases h1 : a = x ∧ b = i
  · obtain ⟨rfl, rfl⟩ := h1; simp [hx]
  · simp [h1]

/-- A body's step does not read or write `born`. -/
theorem exec1_born {g : Store} {c : Cpu} {r : Store × Cpu} (u : Nat) (h : exec1 g c = some r) :
    exec1 (g.set "born" u 1) c = some (r.1.set "born" u 1, r.2) := by
  unfold exec1 at h ⊢
  split at h
  · rename_i hb
    simp only [hb, ite_true]
    cases hi : (prog 0)[c.pc]? with
    | none => simp [hi] at h
    | some ins =>
      simp only [hi] at h ⊢
      by_cases hs : seqOK ins = true
      · simp only [hs, ite_true, Option.some.injEq] at h ⊢
        subst h
        cases ins <;> simp [seqOK] at hs <;> simp [execInstr]
        case load x r =>
          have hne : r.name ≠ "born" := fun e => by
            rcases regName_cases hs.2 with e' | e' | e' <;> rw [e'] at e <;> simp at e
          simp [Store.set_def, hne]
        case store r e =>
          have hne : r.name ≠ "born" := fun e => by
            rcases regName_cases hs with e' | e' | e' <;> rw [e'] at e <;> simp at e
          exact set_born_comm g hne _ _ _
      · simp [hs] at h
  · cases h

/-- The run of a CPU inside a section when another makes a record:
the same run, the record made at its end too, and the new record not
touched. -/
theorem Wp.claim {post : Store → Cpu → Prop} {u : Nat} :
    ∀ {m : Nat} {g : Store} {c : Cpu}, g "born" u = 0 → Wp F m g c post →
      Wp (fun i => F i ∨ i = u) m (g.set "born" u 1) c
        (fun g' c' => ∃ g0, g' = g0.set "born" u 1 ∧ g0 "born" u = 0 ∧ post g0 c')
  | 0, g, _, h0, h => ⟨g, rfl, h0, h⟩
  | m + 1, g, c, h0, h => by
    obtain ⟨r, he, hs, hw⟩ := h.succ
    have hr0 : r.1 "born" u = 0 := by rw [(exec1_frame he).1 _ _ (by decide)]; exact h0
    unfold Wp; simp only [exec1_born u he]
    refine ⟨fun i hi => ⟨fun hf => ?_, ?_⟩, Wp.claim hr0 hw⟩
    · rcases hf with hf | hf
      · exact (hs i hi).1 hf
      · have := (hs i hi).2; rw [hf, h0] at this; cases this
    · have := (hs i hi).2
      simp only [Store.set_def]; split
      · rfl
      · exact this


/-! ## The invariant's clause for a CPU in a section -/

/-- The bound on a section's body, in model steps: the pop's eight.
TCACHE_MAX (concurrency/LOCKORDER) is one more, the release. -/
def BODY_MAX : Nat := 8

/-- The records in other CPUs' hands: what a run of `k` must not
touch. -/
def Others {n : Nat} (V : Fin n → Nat) (k : Fin n) (i : Nat) : Prop :=
  ∃ j, j ≠ k ∧ V j = i ∧ i ≠ 0

/-- Where a run from inside a section ends: at a release, with the
CPU's facts for that pc and `Stable` under its view there. -/
def Post {n : Nat} (V : Fin n → Nat) (k : Fin n) (g' : Store) (c' : Cpu) : Prop :=
  relPc c'.pc ∧ CpuOK c' ∧ Stable g' (upd V k (view c'))

theorem others_upd {n : Nat} {V : Fin n → Nat} {k : Fin n} {v : Nat} {i : Nat}
    (h : Others V k i) : ∃ j, j ≠ k ∧ upd V k v j = i ∧ i ≠ 0 := by
  obtain ⟨j, hjk, hj, hi⟩ := h
  exact ⟨j, hjk, by simpa [upd_apply, hjk] using hj, hi⟩

theorem not_others_self {n : Nat} {g : Store} {V : Fin n → Nat} {k : Fin n} {t : Nat}
    (hS : Stable g (upd V k t)) (ht : t ≠ 0) : ¬ Others V k t := by
  intro hF
  obtain ⟨j, hjk, hj, -⟩ := others_upd (v := t) hF
  have := hS.held_apart (i := k) (j := j) (fun e => hjk e.symm) (by simpa using ht)
  simp only [upd_same] at this
  exact this hj.symm

/-- The boot's push: five steps. -/
theorem push_run18 {n : Nat} {g : Store} {c : Cpu} {V : Fin n → Nat} (k : Fin n)
    (hp : c.pc = 18) (hS : Stable g (upd V k (c.l "t"))) (ht : c.l "t" ≠ 0) :
    Wp (Others V k) 5 g c (Post V k) := by
  have hnF := not_others_self hS ht
  have hb : g "born" (c.l "t") = 1 := by simpa using hS.held_born k (by simpa using ht)
  run_simp [hp, hnF, hb]
  refine ⟨by simp [relPc], by simp [CpuOK], ?_⟩
  have hv : ∀ l1, view { pc := 23, id := c.id, l := l1 } = 0 := by intro l1; simp [view, heldPc]
  rw [hv]
  have := hS.push (t := c.l "t") k (by simp) ht
  rwa [upd_upd] at this

/-- thread_free's push: five steps. -/
theorem push_run98 {n : Nat} {g : Store} {c : Cpu} {V : Fin n → Nat} (k : Fin n)
    (hp : c.pc = 98) (hS : Stable g (upd V k (c.l "t"))) (ht : c.l "t" ≠ 0) :
    Wp (Others V k) 5 g c (Post V k) := by
  have hnF := not_others_self hS ht
  have hb : g "born" (c.l "t") = 1 := by simpa using hS.held_born k (by simpa using ht)
  run_simp [hp, hnF, hb]
  refine ⟨by simp [relPc], by simp [CpuOK], ?_⟩
  have hv : ∀ l1, view { pc := 103, id := c.id, l := l1 } = 0 := by intro l1; simp [view, heldPc]
  rw [hv]
  have := hS.push (t := c.l "t") k (by simp) ht
  rwa [upd_upd] at this

/-- The pop: two steps when the cache is empty, eight when not. -/
theorem pop_run {n : Nat} {g : Store} {c : Cpu} {V : Fin n → Nat} (k : Fin n)
    (hp : c.pc = 48) (hS : Stable g (upd V k 0)) :
    ∃ m, m ≤ BODY_MAX ∧ Wp (Others V k) m g c (Post V k) := by
  have hv : ∀ l1 : String → Nat, view { pc := 56, id := c.id, l := l1 } = l1 "t" := by
    intro l1; simp [view, heldPc]
  by_cases h0 : g "chead" 0 = 0
  · refine ⟨2, by decide, ?_⟩
    run_simp [hp, h0]
    refine ⟨by simp [relPc], by simp [CpuOK], ?_⟩
    rw [hv]; simpa [upd_apply, h0] using hS
  · have hnF : ¬ Others V k (g "chead" 0) := by
      intro hF
      obtain ⟨j, -, hj, -⟩ := others_upd (v := 0) hF
      exact hS.head_free h0 j hj
    have hb : g "born" (g "chead" 0) = 1 := hS.head_born h0
    refine ⟨8, by decide, ?_⟩
    run_simp [hp, h0, hnF, hb]
    refine ⟨by simp [relPc], by simp [CpuOK], ?_⟩
    rw [hv]
    have := hS.pop (t := g "chead" 0) k (by simp) rfl h0
    rw [upd_upd] at this
    simpa [upd_apply] using this

end Threads.Alloc
