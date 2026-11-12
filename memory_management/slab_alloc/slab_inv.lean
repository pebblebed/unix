-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Tactics
import memory_management.slab_alloc.slab
import memory_management.slab_alloc.slab_list

/-!
# memory_management/slab_alloc/slab_inv.lean

The slab's invariant, and its three sections' bodies as sequential
runs (HACKING.md, the module recipe, 13; vm/kva_region_inv.lean is
the worked example this follows).

A section of the slab is not all sequential: the grow asks the frame
allocator for a frame in the middle of `slab_alloc`'s, a step with a
choice in it and a word (the frame's owner) that other owners of
frames write. So a section is cut in two. Its head, from the lock's
compare-and-swap to the last test before the lists are written, is
proved by pc: the load of the class's head and its test (25, 26), the
claim of a frame (27 to 33), the free's check of the frame's owner
(73, 74). Nothing is written to the lists there, and `Stable` holds
with the CPU's view saying what it has read or claimed. Its body, the
part that writes the lists, is a run with no choice: the carve of a
claimed frame and the pop (37 to 52), the pop alone (51, 52), the
push of a freed object (77 to 80). Of a CPU inside a body the
invariant says: run alone from here it reaches its release within
`m` steps, `m` at most `BODY_MAX`, and `Stable` holds there with its
view the one it has at the release (`Wp`, `Post`).

One thing the region allocator's runs did not have: a word of the
lists is also a word of a client. A free object's link is the
object's first word, and a held object's first word is its holder's
to write, at any time, whoever is inside a section. So a run carries
the set of objects it must not touch (`F`: the objects other CPUs
hold) and proves at every step that it does not (`Wp`'s first
conjunct); two memories that differ only there, and in words that are
not the slab's, give the same run (`Agree`, `Wp.congr`).

A client's view (`view`, slab_list.lean's `View`): the object it
holds, from the release of the `slab_alloc` that returned it to the
last instruction of the `slab_free` that returns it, with the class
its size asked for; the frame it has claimed and not begun to carve;
the head it has just read.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000

namespace MemoryManagement.Slab
open Model

/-! ## Roles by pc -/

/-- Inside a section's body: the carve and the pop, the push. -/
def critBody (pc : Nat) : Prop := (37 ≤ pc ∧ pc ≤ 52) ∨ (77 ≤ pc ∧ pc ≤ 80)
/-- At the release that ends a body. -/
def relPc (pc : Nat) : Prop := pc = 53 ∨ pc = 81
/-- Owns the lock: from the compare-and-swap that took it to the
exchange that frees it. -/
def holdsL (c : Cpu) : Prop :=
  (c.pc = 21 ∧ c.l "old" = 0) ∨ c.pc = 22 ∨ (25 ≤ c.pc ∧ c.pc ≤ 34) ∨ (37 ≤ c.pc ∧ c.pc ≤ 53) ∨
  (c.pc = 69 ∧ c.l "old" = 0) ∨ c.pc = 70 ∨ (73 ≤ c.pc ∧ c.pc ≤ 81)

instance : DecidablePred critBody := fun pc => by unfold critBody; infer_instance

/-- What the lists read of a CPU. -/
def view (c : Cpu) : View :=
  { hold := if 53 ≤ c.pc ∧ c.pc ≤ 80 then c.l "o" else 0,
    hc := if 53 ≤ c.pc ∧ c.pc ≤ 80 ∧ c.l "o" ≠ 0 then c.l "c" else 0,
    grow := if (c.pc = 30 ∧ c.l "ow" = 0) ∨ c.pc = 33 then c.l "f" else 0,
    goff := 0,
    top := if c.pc = 26 then some (c.l "c", c.l "o") else none }

/-- What one CPU's locals satisfy outside the sections' bodies. The
last clause is the dead pcs: the jumps after a return, and the two
bad paths (the test's free of a null pointer, the free of a pointer
outside a slab frame). -/
def CpuOK (c : Cpu) : Prop :=
  ((17 ≤ c.pc ∧ c.pc ≤ 34 ∨ c.pc = 53 ∨ 65 ≤ c.pc ∧ c.pc ≤ 76 ∨ c.pc = 81) → c.l "l" = 1) ∧
  ((c.pc = 18 ∨ c.pc = 66) → c.l "me" = c.id) ∧
  ((19 ≤ c.pc ∧ c.pc ≤ 24 ∨ 67 ≤ c.pc ∧ c.pc ≤ 72) → c.l "self" = c.id + 1) ∧
  ((7 ≤ c.pc ∧ c.pc ≤ 8 ∨ 27 ≤ c.pc ∧ c.pc ≤ 35) → c.l "o" = 0) ∧
  ((10 ≤ c.pc ∧ c.pc ≤ 15) → 1 ≤ c.l "size" ∧ c.l "size" ≤ 2048) ∧
  ((c.pc = 12 ∨ c.pc = 13 ∨ 15 ≤ c.pc ∧ c.pc ≤ 34) → c.l "c" < 8 ∧ c.l "sz" = SZ (c.l "c")) ∧
  ((c.pc = 13 ∨ c.pc = 14) → c.l "sz" < c.l "size") ∧
  (c.pc = 14 → 1 ≤ c.l "c" ∧ c.l "c" < 8 ∧ c.l "sz" = SZ (c.l "c" - 1)) ∧
  ((16 ≤ c.pc ∧ c.pc ≤ 34) → c.l "size" ≤ c.l "sz") ∧
  ((53 ≤ c.pc ∧ c.pc ≤ 76) → c.l "o" ≠ 0 → c.l "size" ≤ SZ (c.l "c")) ∧
  (c.pc = 29 → IsFrame (c.l "f")) ∧
  ((55 ≤ c.pc ∧ c.pc ≤ 76) → c.l "o" ≠ 0) ∧
  ((59 ≤ c.pc ∧ c.pc ≤ 76) → c.l "p" = c.l "o") ∧
  (c.pc = 63 → c.l "off" = c.l "p" % 4096) ∧
  ((64 ≤ c.pc ∧ c.pc ≤ 76) → c.l "f" = frameOf (c.l "p")) ∧
  (c.pc = 74 → c.l "ow" = 2) ∧
  (c.pc = 32 → c.l "f" = 0) ∧
  (c.pc = 11 → c.l "c" = 0) ∧
  ((c.pc = 9 ∨ c.pc = 23 ∨ c.pc = 36 ∨ c.pc = 60 ∨ c.pc = 61 ∨ c.pc = 71 ∨ c.pc = 75 ∨ c.pc = 76) → False)

/-! ## The program by pc

One lemma per instruction, so a run or a step looks its instruction up
without walking `progA_eq` (generated from it). -/

@[simp] theorem at_0 : progA[0]? = some (.xchg "_" (Ref.at "current" .cpu) (.add .cpu (.lit 1))) := by rw [progA_eq]; rfl
@[simp] theorem at_1 : progA[1]? = some (.xchg "_" (Ref.at "state" (.add .cpu (.lit 1))) (.lit 1)) := by rw [progA_eq]; rfl
@[simp] theorem at_2 : progA[2]? = some (.br .tt 91) := by rw [progA_eq]; rfl
@[simp] theorem at_3 : progA[3]? = some (.choose "op" (.lit 3)) := by rw [progA_eq]; rfl
@[simp] theorem at_4 : progA[4]? = some (.br (.eq (.var "op") (.lit 0)) 84) := by rw [progA_eq]; rfl
@[simp] theorem at_5 : progA[5]? = some (.choose "size" (.add (.sym "KMALLOC_MAX" 2048) (.lit 2))) := by rw [progA_eq]; rfl
@[simp] theorem at_6 : progA[6]? = some (.assign "o" (.lit 0)) := by rw [progA_eq]; rfl
@[simp] theorem at_7 : progA[7]? = some (.br (.or (.eq (.var "size") (.lit 0)) (.lt (.sym "KMALLOC_MAX" 2048) (.var "size"))) 10) := by rw [progA_eq]; rfl
@[simp] theorem at_8 : progA[8]? = some (.jmp 54) := by rw [progA_eq]; rfl
@[simp] theorem at_9 : progA[9]? = some (.jmp 10) := by rw [progA_eq]; rfl
@[simp] theorem at_10 : progA[10]? = some (.assign "c" (.lit 0)) := by rw [progA_eq]; rfl
@[simp] theorem at_11 : progA[11]? = some (.assign "sz" (.sym "SLAB_MIN" 16)) := by rw [progA_eq]; rfl
@[simp] theorem at_12 : progA[12]? = some (.br (.lt (.var "sz") (.var "size")) 16) := by rw [progA_eq]; rfl
@[simp] theorem at_13 : progA[13]? = some (.assign "c" (.add (.var "c") (.lit 1))) := by rw [progA_eq]; rfl
@[simp] theorem at_14 : progA[14]? = some (.assign "sz" (.add (.var "sz") (.var "sz"))) := by rw [progA_eq]; rfl
@[simp] theorem at_15 : progA[15]? = some (.jmp 12) := by rw [progA_eq]; rfl
@[simp] theorem at_16 : progA[16]? = some (.assign "l" (.sym "&slab_lock" 1)) := by rw [progA_eq]; rfl
@[simp] theorem at_17 : progA[17]? = some (.assign "me" .cpu) := by rw [progA_eq]; rfl
@[simp] theorem at_18 : progA[18]? = some (.load "self" (Ref.at "current" (.var "me"))) := by rw [progA_eq]; rfl
@[simp] theorem at_19 : progA[19]? = some (.br .tt 25) := by rw [progA_eq]; rfl
@[simp] theorem at_20 : progA[20]? = some (.cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self")) := by rw [progA_eq]; rfl
@[simp] theorem at_21 : progA[21]? = some (.br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 24) := by rw [progA_eq]; rfl
@[simp] theorem at_22 : progA[22]? = some (.jmp 25) := by rw [progA_eq]; rfl
@[simp] theorem at_23 : progA[23]? = some (.jmp 24) := by rw [progA_eq]; rfl
@[simp] theorem at_24 : progA[24]? = some (.jmp 19) := by rw [progA_eq]; rfl
@[simp] theorem at_25 : progA[25]? = some (.load "o" (Ref.at "fl" (.var "c"))) := by rw [progA_eq]; rfl
@[simp] theorem at_26 : progA[26]? = some (.br (.eq (.var "o") (.lit 0)) 51) := by rw [progA_eq]; rfl
@[simp] theorem at_27 : progA[27]? = some (.choose "f" (.lit 1024)) := by rw [progA_eq]; rfl
@[simp] theorem at_28 : progA[28]? = some (.assign "f" (.mul (.add (.var "f") (.lit 1)) (.sym "FRAME_SIZE" 4096))) := by rw [progA_eq]; rfl
@[simp] theorem at_29 : progA[29]? = some (.cas "ow" (Ref.at "fown" (.var "f")) (.lit 0) (.sym "FRAME_OWNER_SLAB" 2)) := by rw [progA_eq]; rfl
@[simp] theorem at_30 : progA[30]? = some (.br (.ne (.var "ow") (.lit 0)) 33) := by rw [progA_eq]; rfl
@[simp] theorem at_31 : progA[31]? = some (.assign "f" (.sym "FRAME_NONE" 0)) := by rw [progA_eq]; rfl
@[simp] theorem at_32 : progA[32]? = some (.jmp 33) := by rw [progA_eq]; rfl
@[simp] theorem at_33 : progA[33]? = some (.br (.eq (.var "f") (.sym "FRAME_NONE" 0)) 37) := by rw [progA_eq]; rfl
@[simp] theorem at_34 : progA[34]? = some (.xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0)) := by rw [progA_eq]; rfl
@[simp] theorem at_35 : progA[35]? = some (.jmp 54) := by rw [progA_eq]; rfl
@[simp] theorem at_36 : progA[36]? = some (.jmp 37) := by rw [progA_eq]; rfl
@[simp] theorem at_37 : progA[37]? = some (.store (Ref.at "faux" (.var "f")) (.var "c")) := by rw [progA_eq]; rfl
@[simp] theorem at_38 : progA[38]? = some (.assign "base" (.var "f")) := by rw [progA_eq]; rfl
@[simp] theorem at_39 : progA[39]? = some (.assign "off" (.lit 0)) := by rw [progA_eq]; rfl
@[simp] theorem at_40 : progA[40]? = some (.br (.lt (.add (.var "off") (.var "sz")) (.add (.sym "FRAME_SIZE" 4096) (.lit 1))) 47) := by rw [progA_eq]; rfl
@[simp] theorem at_41 : progA[41]? = some (.assign "o" (.add (.var "base") (.var "off"))) := by rw [progA_eq]; rfl
@[simp] theorem at_42 : progA[42]? = some (.load "h" (Ref.at "fl" (.var "c"))) := by rw [progA_eq]; rfl
@[simp] theorem at_43 : progA[43]? = some (.store (Ref.at "onext" (.var "o")) (.var "h")) := by rw [progA_eq]; rfl
@[simp] theorem at_44 : progA[44]? = some (.store (Ref.at "fl" (.var "c")) (.var "o")) := by rw [progA_eq]; rfl
@[simp] theorem at_45 : progA[45]? = some (.assign "off" (.add (.var "off") (.var "sz"))) := by rw [progA_eq]; rfl
@[simp] theorem at_46 : progA[46]? = some (.jmp 40) := by rw [progA_eq]; rfl
@[simp] theorem at_47 : progA[47]? = some (.load "nt" (Ref.at "taken" (.var "c"))) := by rw [progA_eq]; rfl
@[simp] theorem at_48 : progA[48]? = some (.store (Ref.at "taken" (.var "c")) (.add (.var "nt") (.lit 1))) := by rw [progA_eq]; rfl
@[simp] theorem at_49 : progA[49]? = some (.load "o" (Ref.at "fl" (.var "c"))) := by rw [progA_eq]; rfl
@[simp] theorem at_50 : progA[50]? = some (.jmp 51) := by rw [progA_eq]; rfl
@[simp] theorem at_51 : progA[51]? = some (.load "h" (Ref.at "onext" (.var "o"))) := by rw [progA_eq]; rfl
@[simp] theorem at_52 : progA[52]? = some (.store (Ref.at "fl" (.var "c")) (.var "h")) := by rw [progA_eq]; rfl
@[simp] theorem at_53 : progA[53]? = some (.xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0)) := by rw [progA_eq]; rfl
@[simp] theorem at_54 : progA[54]? = some (.br (.ne (.var "o") (.lit 0)) 83) := by rw [progA_eq]; rfl
@[simp] theorem at_55 : progA[55]? = some (.label "held") := by rw [progA_eq]; rfl
@[simp] theorem at_56 : progA[56]? = some (.choose "x" (.lit 18446744073709551616)) := by rw [progA_eq]; rfl
@[simp] theorem at_57 : progA[57]? = some (.store (Ref.at "onext" (.var "o")) (.var "x")) := by rw [progA_eq]; rfl
@[simp] theorem at_58 : progA[58]? = some (.assign "p" (.var "o")) := by rw [progA_eq]; rfl
@[simp] theorem at_59 : progA[59]? = some (.br (.eq (.var "p") (.lit 0)) 62) := by rw [progA_eq]; rfl
@[simp] theorem at_60 : progA[60]? = some (.jmp 82) := by rw [progA_eq]; rfl
@[simp] theorem at_61 : progA[61]? = some (.jmp 62) := by rw [progA_eq]; rfl
@[simp] theorem at_62 : progA[62]? = some (.assign "off" (.mod (.var "p") (.sym "FRAME_SIZE" 4096))) := by rw [progA_eq]; rfl
@[simp] theorem at_63 : progA[63]? = some (.assign "f" (.sub (.var "p") (.var "off"))) := by rw [progA_eq]; rfl
@[simp] theorem at_64 : progA[64]? = some (.assign "l" (.sym "&slab_lock" 1)) := by rw [progA_eq]; rfl
@[simp] theorem at_65 : progA[65]? = some (.assign "me" .cpu) := by rw [progA_eq]; rfl
@[simp] theorem at_66 : progA[66]? = some (.load "self" (Ref.at "current" (.var "me"))) := by rw [progA_eq]; rfl
@[simp] theorem at_67 : progA[67]? = some (.br .tt 73) := by rw [progA_eq]; rfl
@[simp] theorem at_68 : progA[68]? = some (.cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self")) := by rw [progA_eq]; rfl
@[simp] theorem at_69 : progA[69]? = some (.br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 72) := by rw [progA_eq]; rfl
@[simp] theorem at_70 : progA[70]? = some (.jmp 73) := by rw [progA_eq]; rfl
@[simp] theorem at_71 : progA[71]? = some (.jmp 72) := by rw [progA_eq]; rfl
@[simp] theorem at_72 : progA[72]? = some (.jmp 67) := by rw [progA_eq]; rfl
@[simp] theorem at_73 : progA[73]? = some (.load "ow" (Ref.at "fown" (.var "f"))) := by rw [progA_eq]; rfl
@[simp] theorem at_74 : progA[74]? = some (.br (.ne (.var "ow") (.sym "FRAME_OWNER_SLAB" 2)) 77) := by rw [progA_eq]; rfl
@[simp] theorem at_75 : progA[75]? = some (.prim "slab_bad_free") := by rw [progA_eq]; rfl
@[simp] theorem at_76 : progA[76]? = some (.jmp 77) := by rw [progA_eq]; rfl
@[simp] theorem at_77 : progA[77]? = some (.load "c" (Ref.at "faux" (.var "f"))) := by rw [progA_eq]; rfl
@[simp] theorem at_78 : progA[78]? = some (.load "h" (Ref.at "fl" (.var "c"))) := by rw [progA_eq]; rfl
@[simp] theorem at_79 : progA[79]? = some (.store (Ref.at "onext" (.var "p")) (.var "h")) := by rw [progA_eq]; rfl
@[simp] theorem at_80 : progA[80]? = some (.store (Ref.at "fl" (.var "c")) (.var "p")) := by rw [progA_eq]; rfl
@[simp] theorem at_81 : progA[81]? = some (.xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0)) := by rw [progA_eq]; rfl
@[simp] theorem at_82 : progA[82]? = some (.jmp 83) := by rw [progA_eq]; rfl
@[simp] theorem at_83 : progA[83]? = some (.jmp 90) := by rw [progA_eq]; rfl
@[simp] theorem at_84 : progA[84]? = some (.choose "ef" (.lit 1024)) := by rw [progA_eq]; rfl
@[simp] theorem at_85 : progA[85]? = some (.assign "ef" (.mul (.add (.var "ef") (.lit 1)) (.sym "FRAME_SIZE" 4096))) := by rw [progA_eq]; rfl
@[simp] theorem at_86 : progA[86]? = some (.br (.eq (.var "op") (.lit 1)) 89) := by rw [progA_eq]; rfl
@[simp] theorem at_87 : progA[87]? = some (.cas "eo" (Ref.at "fown" (.var "ef")) (.lit 0) (.sym "FRAME_OWNER_TEST" 3)) := by rw [progA_eq]; rfl
@[simp] theorem at_88 : progA[88]? = some (.jmp 90) := by rw [progA_eq]; rfl
@[simp] theorem at_89 : progA[89]? = some (.cas "eo" (Ref.at "fown" (.var "ef")) (.sym "FRAME_OWNER_TEST" 3) (.lit 0)) := by rw [progA_eq]; rfl
@[simp] theorem at_90 : progA[90]? = some (.jmp 2) := by rw [progA_eq]; rfl

/-! ## A section's body as a sequential program -/

/-- The words the bodies read and write. -/
def regName (x : String) : Bool := x == "fl" || x == "taken" || x == "onext" || x == "faux"

/-- An instruction a body may hold: no choice, no switch, no
read-modify-write, memory only at the slab's words, and the lock's
locals left alone. -/
def seqOK : Instr → Bool
  | .assign x _ => x != "l" && x != "me" && x != "self" && x != "old"
  | .load x r => x != "l" && x != "me" && x != "self" && x != "old" && regName r.name
  | .store r _ => regName r.name
  | .br _ _ | .jmp _ => true
  | _ => false

/-- One step of a CPU inside a body, on memory and the CPU alone. -/
def exec1 (g : Store) (c : Cpu) : Option (Store × Cpu) :=
  if critBody c.pc then
    match progA[c.pc]? with
    | some ins => if seqOK ins then some (execInstr g c 0 ins) else none
    | none => none
  else none

/-- The object whose first word an instruction reads or writes. -/
def touch (c : Cpu) : Instr → Option Nat
  | .load _ r => if r.name = "onext" then some (r.eval c) else none
  | .store r _ => if r.name = "onext" then some (r.eval c) else none
  | _ => none

def touched (c : Cpu) : Option Nat := (progA[c.pc]?).bind (touch c)

/-- After exactly `m` steps of the body, none of which touches an
object of `F`, `post`. -/
def Wp (F : Nat → Prop) : Nat → Store → Cpu → (Store → Cpu → Prop) → Prop
  | 0, g, c, post => post g c
  | m + 1, g, c, post =>
    match exec1 g c with
    | some r => (∀ i, touched c = some i → ¬ F i) ∧ Wp F m r.1 r.2 post
    | none => False

variable {F : Nat → Prop}

theorem Wp.succ {m : Nat} {g : Store} {c : Cpu} {post : Store → Cpu → Prop}
    (h : Wp F (m + 1) g c post) :
    ∃ r, exec1 g c = some r ∧ (∀ i, touched c = some i → ¬ F i) ∧ Wp F m r.1 r.2 post := by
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
    step progA s k v = { s with g := r.1, cpu := upd s.cpu k r.2 } := by
  unfold exec1 at h
  split at h
  · cases hi : progA[(s.cpu k).pc]? with
    | none => simp [hi] at h
    | some ins =>
      simp only [hi] at h
      by_cases hs : seqOK ins = true
      · simp only [hs, ite_true, Option.some.injEq] at h
        subst h
        cases ins <;> simp [seqOK] at hs <;> simp [step, hi, execInstr]
      · simp [hs] at h
  · cases h

/-- A step of the body leaves every word that is not the slab's, the
lock's locals and the CPU's index alone. -/
theorem exec1_frame {g : Store} {c : Cpu} {r : Store × Cpu} (h : exec1 g c = some r) :
    (∀ x i, regName x = false → r.1 x i = g x i) ∧ r.2.l "l" = c.l "l" ∧
    r.2.l "old" = c.l "old" ∧ r.2.id = c.id := by
  unfold exec1 at h
  split at h
  · cases hi : progA[c.pc]? with
    | none => simp [hi] at h
    | some ins =>
      simp only [hi] at h
      by_cases hs : seqOK ins = true
      · simp only [hs, ite_true, Option.some.injEq] at h
        subst h
        cases ins <;> simp [seqOK] at hs <;> simp [execInstr, upd_apply, hs]
        case assign x e => exact ⟨fun h => absurd h.symm hs.1.1.1, fun h => absurd h.symm hs.2⟩
        case load x r =>
          exact ⟨fun h => absurd h.symm hs.1.1.1.1, fun h => absurd h.symm hs.1.2⟩
        case store r e =>
          intro x i hx
          have : x ≠ r.name := fun e => by rw [e, hs] at hx; cases hx
          simp [Store.set_def, this]
      · simp [hs] at h
  · cases h

/-- Two memories that agree on the slab's words, but for the first
words of the objects of `F`, the second with every frame the slab
owns in the first still the slab's. -/
def Agree (F : Nat → Prop) (g g2 : Store) : Prop :=
  (∀ i, g2 "fl" i = g "fl" i) ∧ (∀ i, g2 "taken" i = g "taken" i) ∧
  (∀ i, g2 "faux" i = g "faux" i) ∧ (∀ i, ¬ F i → g2 "onext" i = g "onext" i) ∧
  (∀ f, g "fown" f = 2 → g2 "fown" f = 2)

theorem regName_cases {x : String} (h : regName x = true) :
    x = "fl" ∨ x = "taken" ∨ x = "onext" ∨ x = "faux" := by
  have h' : ((x = "fl" ∨ x = "taken") ∨ x = "onext") ∨ x = "faux" := by simpa [regName] using h
  rcases h' with ((e | e) | e) | e <;> simp [e]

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
      · simp only [hs, ite_true, Option.some.injEq] at h ⊢
        subst h
        refine ⟨_, rfl, ?_, ?_⟩
        · cases ins <;> simp [seqOK] at hs <;> simp [execInstr]
          case load x r =>
            rcases regName_cases hs.2 with e | e | e | e
            · rw [e, ha.1]
            · rw [e, ha.2.1]
            · have hf := hsafe (r.eval c) (by simp [touched, hi, touch, e])
              rw [e, ha.2.2.2.1 _ hf]
            · rw [e, ha.2.2.1]
        · cases ins <;> simp [seqOK] at hs <;> simp only [execInstr] <;> try exact ha
          case store r e =>
            obtain ⟨h1, h2, h3, h4, h5⟩ := ha
            have hne : ¬ ("fown" = r.name) := fun e => by
              rcases regName_cases hs with e' | e' | e' | e' <;> rw [e'] at e <;> simp at e
            refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i hi' => ?_, fun f hf => ?_⟩
            · simp only [Store.set_def]; rw [h1]
            · simp only [Store.set_def]; rw [h2]
            · simp only [Store.set_def]; rw [h3]
            · simp only [Store.set_def]; rw [h4 i hi']
            · simp only [Store.set_def, hne, false_and, ite_false] at hf ⊢; exact h5 f hf
      · simp [hs] at h
  · cases h

theorem Wp.congr {post : Store → Cpu → Prop}
    (hpost : ∀ g g2 c, Agree F g g2 → post g c → post g2 c) :
    ∀ {m : Nat} {g g2 : Store} {c : Cpu}, Agree F g g2 → Wp F m g c post → Wp F m g2 c post
  | 0, _, _, _, ha, h => hpost _ _ _ ha h
  | m + 1, g, g2, c, ha, h => by
    obtain ⟨r, he, hs, hw⟩ := h.succ
    obtain ⟨r2, he2, hc, ha2⟩ := exec1_congr ha he hs
    unfold Wp; simp only [he2]; rw [hc]; exact ⟨hs, Wp.congr hpost ha2 hw⟩

/-! ## The invariant's clause for a CPU in a body -/

/-- The bound on a body, in model steps: seven for each object carved
from a frame, at most 256 of them, and ten around the carve. -/
def BODY_MAX : Nat := 10 + 7 * 256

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

/-- The pop: two steps. -/
theorem pop_run {n : Nat} {g : Store} {c : Cpu} {V : Fin n → View} (k : Fin n)
    (hp : c.pc = 51) (hS : Stable g (upd V k View.idle))
    (hT : ∀ j, j ≠ k → (V j).top = none)
    (hc : c.l "c" < 8) (hfl : g "fl" (c.l "c") = c.l "o") (ho : c.l "o" ≠ 0)
    (hl : c.l "l" = 1) (hfit : c.l "size" ≤ SZ (c.l "c")) :
    Wp (Others V k) 2 g c (Post V k) := by
  have hnF : ¬ Others V k (c.l "o") := by
    intro hF
    obtain ⟨j, -, hj, -⟩ := others_upd (v := View.idle) hF
    exact hS.head_free hc (by rw [hfl]; exact ho) j (by rw [hfl]; exact hj)
  run_simp [hp, hnF]
  have hv : ∀ l1, l1 "o" = c.l "o" → l1 "c" = c.l "c" →
      view { pc := 53, id := c.id, l := l1 } = ⟨c.l "o", c.l "c", 0, 0, none⟩ := by
    intro l1 h1 h2; simp [view, h1, h2, ho]
  refine ⟨by simp [relPc], by simp [CpuOK, upd_apply, hl, ho, hfit], ?_⟩
  rw [hv _ (by simp [upd_apply]) (by simp [upd_apply])]
  have := hS.pop k (by simp [View.idle]) (by simp [View.idle])
    (fun j hjk => by simpa [upd_apply, hjk] using hT j hjk) hc hfl ho
  rwa [upd_upd] at this

/-- Where free's body ends: `Post`, and the object is its class's head. -/
def FPost {n : Nat} (V : Fin n → View) (k : Fin n) (cl p : Nat) (g' : Store) (c' : Cpu) : Prop :=
  Post V k g' c' ∧ g' "fl" cl = p

/-- The push of a freed object: four steps. -/
theorem free_run {n : Nat} {g : Store} {c : Cpu} {V : Fin n → View} (k : Fin n) {cl : Nat}
    (hp : c.pc = 77) (hS : Stable g (upd V k ⟨c.l "p", cl, 0, 0, none⟩))
    (hp0 : c.l "p" ≠ 0) (hf : c.l "f" = frameOf (c.l "p"))
    (hT : ∀ j, j ≠ k → (V j).top = none) (hl : c.l "l" = 1) :
    Wp (Others V k) 4 g c (FPost V k cl (c.l "p")) := by
  have hobj := hS.held_obj k (by simpa using hp0)
  simp only [upd_same] at hobj
  have haux : g "faux" (frameOf (c.l "p")) = cl := hobj.2.2.2.1
  have hnF : ¬ Others V k (c.l "p") := by
    intro hF
    obtain ⟨j, hjk, hj, -⟩ := others_upd (v := ⟨c.l "p", cl, 0, 0, none⟩) hF
    have := hS.held_apart (i := k) (j := j) (fun e => hjk e.symm) (by simpa using hp0)
    simp only [upd_same] at this
    exact this hj.symm
  run_simp [hp, hf, haux, hnF]
  have hv : ∀ l1, view { pc := 81, id := c.id, l := l1 } = View.idle := by
    intro l1; simp [view, View.idle]
  refine ⟨⟨by simp [relPc], by simp [CpuOK, upd_apply, hl], ?_⟩, ?_⟩
  · rw [hv]
    have := hS.free (p := c.l "p") (c := cl) k (by simp) hp0 (fun j hjk => by simpa [upd_apply, hjk] using hT j hjk)
    rwa [upd_upd] at this
  · simp [Store.set_def]

/-- Where the carve ends: at pc 47 with every object of the frame on
its class's list, which is therefore not empty, the carve mark at the
frame's end and the frame not yet counted. `l0` is the locals the
carve does not write. -/
def Carved {n : Nat} (V : Fin n → View) (k : Fin n) (f cl : Nat) (l0 : String → Nat) (i0 : Nat)
    (g' : Store) (c' : Cpu) : Prop :=
  c'.pc = 47 ∧ c'.id = i0 ∧ (∀ x, x ≠ "o" → x ≠ "h" → x ≠ "off" → c'.l x = l0 x) ∧
  g' "fl" cl ≠ 0 ∧ g' "faux" f = cl ∧ Stable g' (upd V k ⟨0, 0, f, 4096, none⟩)

/-- The carve from the mark `off` with `r` objects to go: seven steps
an object. -/
theorem carve_walk {n : Nat} {V : Fin n → View} (k : Fin n) {f cl : Nat} {l0 : String → Nat}
    {i0 : Nat} (hf0 : f ≠ 0) (hcl : cl < 8)
    (hT : ∀ j, j ≠ k → (V j).top = none ∧ (V j).grow = 0)
    (h0c : l0 "c" = cl) (h0s : l0 "sz" = SZ cl) (h0b : l0 "base" = f) :
    ∀ (r : Nat) (g : Store) (c : Cpu), c.pc = 40 → c.id = i0 →
      (∀ x, x ≠ "o" → x ≠ "h" → x ≠ "off" → c.l x = l0 x) →
      c.l "off" + r * SZ cl = 4096 → c.l "off" % SZ cl = 0 → g "faux" f = cl →
      Stable g (upd V k ⟨0, 0, f, c.l "off", none⟩) → (r = 0 → g "fl" cl ≠ 0) →
      ∃ m, m ≤ 7 * r + 1 ∧ Wp (Others V k) m g c (Carved V k f cl l0 i0)
  | 0, g, c, hp, hid, hfr, hoff, _, haux, hS, hne => by
    have hc : c.l "c" = cl := by rw [hfr "c" (by decide) (by decide) (by decide), h0c]
    have hs : c.l "sz" = SZ cl := by rw [hfr "sz" (by decide) (by decide) (by decide), h0s]
    have hsz := SZ_le hcl
    have hlt : ¬ c.l "off" + SZ cl < 4097 := by omega
    refine ⟨1, by omega, ?_⟩
    run_simp [hp, hc, hs, hlt]
    refine ⟨rfl, hid, hfr, hne rfl, haux, ?_⟩
    have e : c.l "off" = 4096 := by omega
    rwa [e] at hS
  | r + 1, g, c, hp, hid, hfr, hoff, hal, haux, hS, _ => by
    have hc : c.l "c" = cl := by rw [hfr "c" (by decide) (by decide) (by decide), h0c]
    have hs : c.l "sz" = SZ cl := by rw [hfr "sz" (by decide) (by decide) (by decide), h0s]
    have hb : c.l "base" = f := by rw [hfr "base" (by decide) (by decide) (by decide), h0b]
    have hsz := SZ_le hcl
    rw [Nat.succ_mul] at hoff
    have hlt : c.l "off" + SZ cl < 4097 := by omega
    have hnF : ¬ Others V k (f + c.l "off") := by
      intro hF
      obtain ⟨j, -, hj, -⟩ := others_upd (v := ⟨0, 0, f, c.l "off", none⟩) hF
      exact hS.fresh (k := k) (by simp) hf0 (by omega) j hj
    have hS' := hS.carve k (by simp) hf0
      (fun j hjk => by simpa [upd_apply, hjk] using hT j hjk) hcl haux hal (by omega)
    rw [upd_upd] at hS'
    refine Wp.bind (j := 7) (B := 7 * r + 1) (by omega) ?_
    run_simp [hp, hc, hs, hb, hlt, hnF]
    refine carve_walk k hf0 hcl hT h0c h0s h0b r _ _ rfl hid (fun x h1 h2 h3 => ?_) ?_ ?_ ?_ ?_ ?_
    · simp [upd_apply, h1, h2, h3, hfr x h1 h2 h3]
    · simp [upd_apply]; omega
    · simpa [upd_apply] using hal
    · simpa [Store.set_def] using haux
    · simpa [upd_apply] using hS'
    · intro _
      simp [Store.set_def]; omega

/-- The grow's body and the pop after it, from the store of the
frame's class to the release. -/
theorem grow_run {n : Nat} {g : Store} {c : Cpu} {V : Fin n → View} (k : Fin n)
    (hp : c.pc = 37) (hS : Stable g (upd V k ⟨0, 0, c.l "f", 0, none⟩)) (hf0 : c.l "f" ≠ 0)
    (hT : ∀ j, j ≠ k → (V j).top = none ∧ (V j).grow = 0)
    (hc : c.l "c" < 8) (hsz : c.l "sz" = SZ (c.l "c")) (hl : c.l "l" = 1)
    (hfit : c.l "size" ≤ SZ (c.l "c")) :
    ∃ m, m ≤ BODY_MAX ∧ Wp (Others V k) m g c (Post V k) := by
  obtain ⟨r, hr, -, hr2⟩ := SZ_per hc
  have hS1 := hS.setAux k (f := c.l "f") (c := c.l "c") (by simp) (by simp)
    (fun j hjk => by simpa [upd_apply, hjk] using (hT j hjk).2)
  refine Wp.bind (j := 3) (B := (7 * r + 1) + 6) (by unfold BODY_MAX; omega) ?_
  run_simp [hp]
  refine Wp.seq (Q := Carved V k (c.l "f") (c.l "c") (upd c.l "base" (c.l "f")) c.id)
    (Nat.le_refl _)
    (carve_walk k hf0 hc hT (by simp [upd_apply]) (by simp [upd_apply, hsz]) (by simp [upd_apply])
      r _ _ rfl rfl (fun x h1 h2 h3 => by simp [upd_apply, h3]) (by simpa [upd_apply] using hr)
      (by simp [upd_apply]) (by simp [Store.set_def]) (by simpa [upd_apply] using hS1)
      (fun h => by rw [h] at hr; simp at hr)) ?_
  rintro g' c' ⟨hp', hid', hfr', hne, haux', hS'⟩
  have hc' : c'.l "c" = c.l "c" := by
    rw [hfr' "c" (by decide) (by decide) (by decide)]; simp [upd_apply]
  have hl' : c'.l "l" = 1 := by
    rw [hfr' "l" (by decide) (by decide) (by decide)]; simp [upd_apply, hl]
  have hsize' : c'.l "size" = c.l "size" := by
    rw [hfr' "size" (by decide) (by decide) (by decide)]; simp [upd_apply]
  refine Wp.bind (j := 4) (B := 2) (Nat.le_refl _) ?_
  run_simp [hp', hc']
  refine ⟨2, Nat.le_refl _, ?_⟩
  have hS2 : Stable (g'.set "taken" (c.l "c") (g' "taken" (c.l "c") + 1)) (upd V k View.idle) := by
    have := hS'.carved k (by simp) hf0 haux'
    rwa [upd_upd] at this
  refine Wp.mono (fun _ _ h => h) (pop_run k rfl hS2 (fun j hjk => (hT j hjk).1) ?_ ?_ ?_ ?_ ?_)
  · simpa [upd_apply, hc'] using hc
  · simp [upd_apply, Store.set_def, hc']
  · simpa [upd_apply, Store.set_def, hc'] using hne
  · simpa [upd_apply] using hl'
  · simp [upd_apply, hc', hsize', hfit]

end MemoryManagement.Slab
