-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Tactics
import vm.kva_region_list
import proc.proc_table

/-!
# proc/proc_table_inv.lean

The group table's invariant, and its four sections as sequential
runs (HACKING.md, recipe 13; vm/kva_region_inv.lean is the pattern,
and its segment lemmas are used here as they stand).

Everything the table is made of is written inside proc_lock's
sections, by code with no choice in it. So the invariant does not
describe the list at each pc of a section. It says:

* outside every section's body, `Stable`: the table is a chain with
  no record twice, each pid of it between 1 and the counter and no
  other's, its records exactly the ones the CPUs have entered and not
  removed, and no CPU's thread id above the counter, a pid of the
  table, or another CPU's; and
* of a CPU `k` inside a section's body: run alone from here it
  reaches its release within `m` steps, `m` at most `BODY_MAX`, and
  `Stable` holds there with `k`'s view the one it has at the release
  (`Wp`, `Post`); after a lookup, the result is right as well
  (`FindOK`).

What is left to prove of the sections is four sequential theorems
(`nextid_run`, `enter_run`, `remove_run`, `find_run`). The bound on
`m` is the section bound: at most five steps for each record a walk
passes and nine around them.

A CPU's view (`view`): the record it has entered and not removed, and
the thread id it holds. No step outside a section's body changes a
view.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Proc.Table
open Model
open VM.KvaRegion (Seg)

/-! ## Roles by pc -/

/-- Inside a section, its release included: enter's, remove's,
find's, next_id's. -/
def inCrit (pc : Nat) : Prop :=
  (19 ≤ pc ∧ pc ≤ 26) ∨ (40 ≤ pc ∧ pc ≤ 54) ∨ (69 ≤ pc ∧ pc ≤ 79) ∨ (90 ≤ pc ∧ pc ≤ 93)
/-- Inside a section's body: before its release. -/
def critBody (pc : Nat) : Prop :=
  (19 ≤ pc ∧ pc ≤ 25) ∨ (40 ≤ pc ∧ pc ≤ 53) ∨ (69 ≤ pc ∧ pc ≤ 78) ∨ (90 ≤ pc ∧ pc ≤ 92)
/-- At a release. -/
def relPc (pc : Nat) : Prop := pc = 26 ∨ pc = 54 ∨ pc = 79 ∨ pc = 93
/-- The bad path: a removal of a record that is not on the table. -/
def deadPc (pc : Nat) : Prop := pc = 48 ∨ pc = 49

instance : DecidablePred critBody := fun pc => by unfold critBody; infer_instance
instance : DecidablePred deadPc := fun pc => by unfold deadPc; infer_instance

/-- What the table's invariant reads of a CPU: the record it has
entered and not removed (0: none), and the thread id it holds. -/
structure View where
  inn : Nat
  tid : Nat

def view (c : Cpu) : View :=
  { inn := if c.pc = 26 ∨ c.pc = 27 then c.l "p"
           else if (6 ≤ c.pc ∧ c.pc ≤ 25) ∨ (54 ≤ c.pc ∧ c.pc ≤ 56) then 0 else c.l "mine",
    tid := if c.pc = 93 ∨ c.pc = 94 then c.l "id" else c.l "tid" }

/-- What one CPU's locals satisfy outside the sections' bodies. -/
def CpuOK (c : Cpu) : Prop :=
  ((6 ≤ c.pc ∧ c.pc ≤ 18) → c.l "mine" = 0) ∧
  (c.pc = 7 → c.l "p" < NPROC) ∧
  ((8 ≤ c.pc ∧ c.pc ≤ 18 ∨ 26 ≤ c.pc ∧ c.pc ≤ 27) → c.l "p" ≠ 0 ∧ c.l "p" ≤ NPROC) ∧
  (c.pc = 30 → c.l "mine" ≠ 0) ∧
  ((31 ≤ c.pc ∧ c.pc ≤ 39 ∨ 54 ≤ c.pc ∧ c.pc ≤ 55) → c.l "z" = c.l "mine" ∧ c.l "mine" ≠ 0)

/-! ## The program by pc

One lemma per instruction, so a run or a step looks its instruction up
without walking `prog_eq` (generated from it). -/

@[simp] theorem at_0 : prog[0]? = some (.xchg "_" (Ref.at "current" .cpu) (.add .cpu (.lit 1))) := by rw [prog_eq]; rfl
@[simp] theorem at_1 : prog[1]? = some (.xchg "_" (Ref.at "state" (.add .cpu (.lit 1))) (.lit 1)) := by rw [prog_eq]; rfl
@[simp] theorem at_2 : prog[2]? = some (.br .tt 96) := by rw [prog_eq]; rfl
@[simp] theorem at_3 : prog[3]? = some (.choose "op" (.lit 3)) := by rw [prog_eq]; rfl
@[simp] theorem at_4 : prog[4]? = some (.br (.eq (.var "op") (.lit 0)) 58) := by rw [prog_eq]; rfl
@[simp] theorem at_5 : prog[5]? = some (.br (.eq (.var "mine") (.sym "NULL" 0)) 30) := by rw [prog_eq]; rfl
@[simp] theorem at_6 : prog[6]? = some (.choose "p" (.lit 4)) := by rw [prog_eq]; rfl
@[simp] theorem at_7 : prog[7]? = some (.assign "p" (.add (.var "p") (.lit 1))) := by rw [prog_eq]; rfl
@[simp] theorem at_8 : prog[8]? = some (.cas "old" (Ref.at "used" (.var "p")) (.lit 0) (.lit 1)) := by rw [prog_eq]; rfl
@[simp] theorem at_9 : prog[9]? = some (.br (.eq (.var "old") (.lit 0)) 29) := by rw [prog_eq]; rfl
@[simp] theorem at_10 : prog[10]? = some (.assign "l" (.sym "&proc_lock" 1)) := by rw [prog_eq]; rfl
@[simp] theorem at_11 : prog[11]? = some (.assign "me" .cpu) := by rw [prog_eq]; rfl
@[simp] theorem at_12 : prog[12]? = some (.load "self" (Ref.at "current" (.var "me"))) := by rw [prog_eq]; rfl
@[simp] theorem at_13 : prog[13]? = some (.br .tt 19) := by rw [prog_eq]; rfl
@[simp] theorem at_14 : prog[14]? = some (.cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self")) := by rw [prog_eq]; rfl
@[simp] theorem at_15 : prog[15]? = some (.br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 18) := by rw [prog_eq]; rfl
@[simp] theorem at_16 : prog[16]? = some (.jmp 19) := by rw [prog_eq]; rfl
@[simp] theorem at_17 : prog[17]? = some (.jmp 18) := by rw [prog_eq]; rfl
@[simp] theorem at_18 : prog[18]? = some (.jmp 13) := by rw [prog_eq]; rfl
@[simp] theorem at_19 : prog[19]? = some (.load "id" (Ref.scalar "npid")) := by rw [prog_eq]; rfl
@[simp] theorem at_20 : prog[20]? = some (.assign "id" (.add (.var "id") (.lit 1))) := by rw [prog_eq]; rfl
@[simp] theorem at_21 : prog[21]? = some (.store (Ref.scalar "npid") (.var "id")) := by rw [prog_eq]; rfl
@[simp] theorem at_22 : prog[22]? = some (.store (Ref.at "pid" (.var "p")) (.var "id")) := by rw [prog_eq]; rfl
@[simp] theorem at_23 : prog[23]? = some (.load "h" (Ref.scalar "all")) := by rw [prog_eq]; rfl
@[simp] theorem at_24 : prog[24]? = some (.store (Ref.at "nall" (.var "p")) (.var "h")) := by rw [prog_eq]; rfl
@[simp] theorem at_25 : prog[25]? = some (.store (Ref.scalar "all") (.var "p")) := by rw [prog_eq]; rfl
@[simp] theorem at_26 : prog[26]? = some (.xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0)) := by rw [prog_eq]; rfl
@[simp] theorem at_27 : prog[27]? = some (.assign "mine" (.var "p")) := by rw [prog_eq]; rfl
@[simp] theorem at_28 : prog[28]? = some (.jmp 29) := by rw [prog_eq]; rfl
@[simp] theorem at_29 : prog[29]? = some (.jmp 57) := by rw [prog_eq]; rfl
@[simp] theorem at_30 : prog[30]? = some (.assign "z" (.var "mine")) := by rw [prog_eq]; rfl
@[simp] theorem at_31 : prog[31]? = some (.assign "l" (.sym "&proc_lock" 1)) := by rw [prog_eq]; rfl
@[simp] theorem at_32 : prog[32]? = some (.assign "me" .cpu) := by rw [prog_eq]; rfl
@[simp] theorem at_33 : prog[33]? = some (.load "self" (Ref.at "current" (.var "me"))) := by rw [prog_eq]; rfl
@[simp] theorem at_34 : prog[34]? = some (.br .tt 40) := by rw [prog_eq]; rfl
@[simp] theorem at_35 : prog[35]? = some (.cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self")) := by rw [prog_eq]; rfl
@[simp] theorem at_36 : prog[36]? = some (.br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 39) := by rw [prog_eq]; rfl
@[simp] theorem at_37 : prog[37]? = some (.jmp 40) := by rw [prog_eq]; rfl
@[simp] theorem at_38 : prog[38]? = some (.jmp 39) := by rw [prog_eq]; rfl
@[simp] theorem at_39 : prog[39]? = some (.jmp 34) := by rw [prog_eq]; rfl
@[simp] theorem at_40 : prog[40]? = some (.load "zn" (Ref.at "nall" (.var "z"))) := by rw [prog_eq]; rfl
@[simp] theorem at_41 : prog[41]? = some (.assign "prev" (.sym "NULL" 0)) := by rw [prog_eq]; rfl
@[simp] theorem at_42 : prog[42]? = some (.load "q" (Ref.scalar "all")) := by rw [prog_eq]; rfl
@[simp] theorem at_43 : prog[43]? = some (.br (.and (.ne (.var "q") (.sym "NULL" 0)) (.ne (.var "q") (.var "z"))) 47) := by rw [prog_eq]; rfl
@[simp] theorem at_44 : prog[44]? = some (.assign "prev" (.var "q")) := by rw [prog_eq]; rfl
@[simp] theorem at_45 : prog[45]? = some (.load "q" (Ref.at "nall" (.var "q"))) := by rw [prog_eq]; rfl
@[simp] theorem at_46 : prog[46]? = some (.jmp 43) := by rw [prog_eq]; rfl
@[simp] theorem at_47 : prog[47]? = some (.br (.eq (.var "q") (.sym "NULL" 0)) 50) := by rw [prog_eq]; rfl
@[simp] theorem at_48 : prog[48]? = some (.prim "proc_table_bad_remove") := by rw [prog_eq]; rfl
@[simp] theorem at_49 : prog[49]? = some (.jmp 54) := by rw [prog_eq]; rfl
@[simp] theorem at_50 : prog[50]? = some (.br (.eq (.var "prev") (.sym "NULL" 0)) 53) := by rw [prog_eq]; rfl
@[simp] theorem at_51 : prog[51]? = some (.store (Ref.scalar "all") (.var "zn")) := by rw [prog_eq]; rfl
@[simp] theorem at_52 : prog[52]? = some (.jmp 54) := by rw [prog_eq]; rfl
@[simp] theorem at_53 : prog[53]? = some (.store (Ref.at "nall" (.var "prev")) (.var "zn")) := by rw [prog_eq]; rfl
@[simp] theorem at_54 : prog[54]? = some (.xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0)) := by rw [prog_eq]; rfl
@[simp] theorem at_55 : prog[55]? = some (.xchg "_" (Ref.at "used" (.var "z")) (.lit 0)) := by rw [prog_eq]; rfl
@[simp] theorem at_56 : prog[56]? = some (.assign "mine" (.sym "NULL" 0)) := by rw [prog_eq]; rfl
@[simp] theorem at_57 : prog[57]? = some (.jmp 95) := by rw [prog_eq]; rfl
@[simp] theorem at_58 : prog[58]? = some (.br (.eq (.var "op") (.lit 1)) 81) := by rw [prog_eq]; rfl
@[simp] theorem at_59 : prog[59]? = some (.choose "want" (.add (.var "wb") (.lit 2))) := by rw [prog_eq]; rfl
@[simp] theorem at_60 : prog[60]? = some (.assign "l" (.sym "&proc_lock" 1)) := by rw [prog_eq]; rfl
@[simp] theorem at_61 : prog[61]? = some (.assign "me" .cpu) := by rw [prog_eq]; rfl
@[simp] theorem at_62 : prog[62]? = some (.load "self" (Ref.at "current" (.var "me"))) := by rw [prog_eq]; rfl
@[simp] theorem at_63 : prog[63]? = some (.br .tt 69) := by rw [prog_eq]; rfl
@[simp] theorem at_64 : prog[64]? = some (.cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self")) := by rw [prog_eq]; rfl
@[simp] theorem at_65 : prog[65]? = some (.br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 68) := by rw [prog_eq]; rfl
@[simp] theorem at_66 : prog[66]? = some (.jmp 69) := by rw [prog_eq]; rfl
@[simp] theorem at_67 : prog[67]? = some (.jmp 68) := by rw [prog_eq]; rfl
@[simp] theorem at_68 : prog[68]? = some (.jmp 63) := by rw [prog_eq]; rfl
@[simp] theorem at_69 : prog[69]? = some (.load "wb" (Ref.scalar "npid")) := by rw [prog_eq]; rfl
@[simp] theorem at_70 : prog[70]? = some (.load "q" (Ref.scalar "all")) := by rw [prog_eq]; rfl
@[simp] theorem at_71 : prog[71]? = some (.br (.ne (.var "q") (.sym "NULL" 0)) 78) := by rw [prog_eq]; rfl
@[simp] theorem at_72 : prog[72]? = some (.load "qp" (Ref.at "pid" (.var "q"))) := by rw [prog_eq]; rfl
@[simp] theorem at_73 : prog[73]? = some (.br (.eq (.var "qp") (.var "want")) 76) := by rw [prog_eq]; rfl
@[simp] theorem at_74 : prog[74]? = some (.jmp 78) := by rw [prog_eq]; rfl
@[simp] theorem at_75 : prog[75]? = some (.jmp 76) := by rw [prog_eq]; rfl
@[simp] theorem at_76 : prog[76]? = some (.load "q" (Ref.at "nall" (.var "q"))) := by rw [prog_eq]; rfl
@[simp] theorem at_77 : prog[77]? = some (.jmp 71) := by rw [prog_eq]; rfl
@[simp] theorem at_78 : prog[78]? = some (.label "found") := by rw [prog_eq]; rfl
@[simp] theorem at_79 : prog[79]? = some (.xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0)) := by rw [prog_eq]; rfl
@[simp] theorem at_80 : prog[80]? = some (.jmp 95) := by rw [prog_eq]; rfl
@[simp] theorem at_81 : prog[81]? = some (.assign "l" (.sym "&proc_lock" 1)) := by rw [prog_eq]; rfl
@[simp] theorem at_82 : prog[82]? = some (.assign "me" .cpu) := by rw [prog_eq]; rfl
@[simp] theorem at_83 : prog[83]? = some (.load "self" (Ref.at "current" (.var "me"))) := by rw [prog_eq]; rfl
@[simp] theorem at_84 : prog[84]? = some (.br .tt 90) := by rw [prog_eq]; rfl
@[simp] theorem at_85 : prog[85]? = some (.cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self")) := by rw [prog_eq]; rfl
@[simp] theorem at_86 : prog[86]? = some (.br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 89) := by rw [prog_eq]; rfl
@[simp] theorem at_87 : prog[87]? = some (.jmp 90) := by rw [prog_eq]; rfl
@[simp] theorem at_88 : prog[88]? = some (.jmp 89) := by rw [prog_eq]; rfl
@[simp] theorem at_89 : prog[89]? = some (.jmp 84) := by rw [prog_eq]; rfl
@[simp] theorem at_90 : prog[90]? = some (.load "id" (Ref.scalar "npid")) := by rw [prog_eq]; rfl
@[simp] theorem at_91 : prog[91]? = some (.assign "id" (.add (.var "id") (.lit 1))) := by rw [prog_eq]; rfl
@[simp] theorem at_92 : prog[92]? = some (.store (Ref.scalar "npid") (.var "id")) := by rw [prog_eq]; rfl
@[simp] theorem at_93 : prog[93]? = some (.xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0)) := by rw [prog_eq]; rfl
@[simp] theorem at_94 : prog[94]? = some (.assign "tid" (.var "id")) := by rw [prog_eq]; rfl
@[simp] theorem at_95 : prog[95]? = some (.jmp 2) := by rw [prog_eq]; rfl

/-! ## A section's body as a sequential program -/

/-- The words the sections read and write. -/
def regName (x : String) : Bool :=
  x == "all" || x == "npid" || x == "pid" || x == "nall"

/-- The locals a section's body leaves alone: the lock's, and the
ones the test's facts outside the sections are about. -/
def keepLocal (x : String) : Bool :=
  x == "old" || x == "self" || x == "l" || x == "me" || x == "p" || x == "z" || x == "mine" || x == "tid"

/-- An instruction a section's body may hold: no choice, no switch,
no read-modify-write, memory only at the table's words, and the kept
locals left alone. -/
def seqOK : Instr → Bool
  | .assign x _ => !keepLocal x
  | .load x r => !keepLocal x && regName r.name
  | .store r _ => regName r.name
  | .br _ _ | .jmp _ | .label _ | .prim _ => true
  | _ => false

/-- One step of a CPU inside a section's body, on memory and the CPU
alone; none at the bad path. -/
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

theorem Wp.exists {post : Store → Cpu → Prop} :
    ∀ {m : Nat} {g : Store} {c : Cpu}, Wp m g c post → ∃ g' c', post g' c'
  | 0, g, c, h => ⟨g, c, h⟩
  | m + 1, _, _, h => by
    obtain ⟨r, -, hw⟩ := h.succ
    exact Wp.exists hw

/-- Run the next steps of a section's body by computation. -/
macro "run_simp" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [Wp, exec1, critBody, deadPc, seqOK, regName, keepLocal, execInstr, Expr.eval, Cond.eval,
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

/-- A step of the body leaves the other words and the kept locals
alone. -/
theorem exec1_frame {g : Store} {c : Cpu} {r : Store × Cpu} (h : exec1 g c = some r) :
    (∀ x i, regName x = false → r.1 x i = g x i) ∧
    (∀ x, keepLocal x = true → r.2.l x = c.l x) ∧ r.2.id = c.id := by
  unfold exec1 at h
  split at h
  · cases hi : prog[c.pc]? with
    | none => simp [hi] at h
    | some ins =>
      simp only [hi] at h
      by_cases hs : seqOK ins = true
      · simp only [hs, ite_true, Option.some.injEq] at h
        subst h
        cases ins <;> simp [seqOK] at hs <;> simp [execInstr, upd_apply]
        case assign x e =>
          intro y hy; have : y ≠ x := fun e => by rw [e, hs] at hy; cases hy
          simp [this]
        case load x r =>
          intro y hy; have : y ≠ x := fun e => by rw [e, hs.1] at hy; cases hy
          simp [this]
        case store r e =>
          intro x i hx
          have : x ≠ r.name := fun e => by rw [e, hs] at hx; cases hx
          simp [Store.set_def, this]
      · simp [hs] at h
  · cases h

/-- Two memories that agree on the table's words. -/
def Agree (g g2 : Store) : Prop := ∀ x i, regName x = true → g2 x i = g x i

/-- The body reads only the table's words. -/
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

/-! ## The table -/

/-- The successor of a record on the table: its link word. -/
def Nal (g : Store) (a b : Nat) : Prop := g "nall" a = b

theorem chain_frame {g g' : Store} {h : Nat} {L : List Nat} (hc : Chain (Nal g) h L)
    (he : ∀ a, a ∈ L → g' "nall" a = g "nall" a) : Chain (Nal g') h L :=
  hc.congr_on fun a ha b => by simp [Nal, he a ha]

theorem seg_frame {g g' : Store} {h m : Nat} {A : List Nat} (hs : Seg (Nal g) h A m)
    (he : ∀ a, a ∈ A → g' "nall" a = g "nall" a) : Seg (Nal g') h A m :=
  hs.congr_on fun a ha b => by simp [Nal, he a ha]

theorem seg_nil_inv {R : Nat → Nat → Prop} {h m : Nat} (hs : Seg R h [] m) : h = m := by
  generalize hl : ([] : List Nat) = M at hs
  cases hs with
  | nil => rfl
  | cons _ _ _ => cases hl

theorem seg_cons_inv {R : Nat → Nat → Prop} {h a m : Nat} {L : List Nat}
    (hs : Seg R h (a :: L) m) : h = a ∧ a ≠ 0 ∧ ∃ h', R a h' ∧ Seg R h' L m := by
  generalize hl : a :: L = M at hs
  cases hs with
  | nil => cases hl
  | cons h0 hr hs' =>
    cases hl
    exact ⟨rfl, h0, _, hr, hs'⟩

/-- The table `T` under the views `V`. -/
structure TableOK {n : Nat} (g : Store) (V : Fin n → View) (T : List Nat) : Prop where
  ch     : Chain (Nal g) (g "all" 0) T
  nd     : T.Nodup
  rng    : ∀ p, p ∈ T → p ≤ NPROC
  pidle  : ∀ p, p ∈ T → 1 ≤ g "pid" p ∧ g "pid" p ≤ g "npid" 0
  pidinj : ∀ p q, p ∈ T → q ∈ T → g "pid" p = g "pid" q → p = q
  mem    : ∀ p, p ∈ T ↔ p ≠ 0 ∧ ∃ c, (V c).inn = p
  tidle  : ∀ c, (V c).tid ≤ g "npid" 0
  tidp   : ∀ c p, p ∈ T → g "pid" p ≠ (V c).tid
  tidinj : ∀ c c', c ≠ c' → (V c).tid ≠ 0 → (V c).tid ≠ (V c').tid

/-- Everything in order outside the sections. -/
def Stable {n : Nat} (g : Store) (V : Fin n → View) : Prop := ∃ T, TableOK g V T

theorem TableOK.agree {n : Nat} {g g2 : Store} {V : Fin n → View} {T : List Nat}
    (h : TableOK g V T) (ha : Agree g g2) : TableOK g2 V T := by
  have e1 : ∀ a, g2 "nall" a = g "nall" a := fun a => ha "nall" a rfl
  have e2 : g2 "all" 0 = g "all" 0 := ha "all" 0 rfl
  have e3 : ∀ a, g2 "pid" a = g "pid" a := fun a => ha "pid" a rfl
  have e4 : g2 "npid" 0 = g "npid" 0 := ha "npid" 0 rfl
  refine ⟨?_, h.nd, h.rng, ?_, ?_, h.mem, ?_, ?_, h.tidinj⟩
  · rw [e2]; exact chain_frame h.ch fun a _ => e1 a
  · intro p hp; rw [e3, e4]; exact h.pidle p hp
  · intro p q hp hq; rw [e3, e3]; exact h.pidinj p q hp hq
  · intro c; rw [e4]; exact h.tidle c
  · intro c p hp; rw [e3]; exact h.tidp c p hp

theorem Stable.agree {n : Nat} {g g2 : Store} {V : Fin n → View} (h : Stable g V)
    (ha : Agree g g2) : Stable g2 V := by
  obtain ⟨T, hT⟩ := h
  exact ⟨T, hT.agree ha⟩

/-- A table of the test's records is no longer than their number. -/
theorem TableOK.length_le {n : Nat} {g : Store} {V : Fin n → View} {T : List Nat}
    (h : TableOK g V T) : T.length ≤ NPROC :=
  VM.KvaRegion.nodup_length_le NPROC T h.nd fun e he =>
    ⟨Nat.pos_of_ne_zero (h.ch.mem_ne_zero he), h.rng e he⟩

/-- An id taken: the counter counts up and `k` holds its new value. -/
theorem TableOK.nextid {n : Nat} {g : Store} {V : Fin n → View} {T : List Nat}
    (h : TableOK g V T) (k : Fin n) :
    TableOK (g.set "npid" 0 (g "npid" 0 + 1)) (upd V k ⟨(V k).inn, g "npid" 0 + 1⟩) T := by
  have hinn : ∀ c, (upd V k ⟨(V k).inn, g "npid" 0 + 1⟩ c).inn = (V c).inn := by
    intro c; by_cases hc : c = k
    · subst hc; simp
    · simp [upd_apply, hc]
  refine ⟨?_, h.nd, h.rng, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Store.set_def] using chain_frame h.ch (g' := g.set "npid" 0 (g "npid" 0 + 1))
      (fun a _ => by simp [Store.set_def])
  · intro p hp; have := h.pidle p hp; simp [Store.set_def]; omega
  · intro p q hp hq; simpa [Store.set_def] using h.pidinj p q hp hq
  · intro p; rw [h.mem p]; simp only [hinn]
  · intro c; by_cases hc : c = k
    · subst hc; simp [Store.set_def]
    · have := h.tidle c; simp [upd_apply, hc, Store.set_def]; omega
  · intro c p hp; by_cases hc : c = k
    · subst hc; have := h.pidle p hp; simp [Store.set_def]; omega
    · simpa [upd_apply, hc, Store.set_def] using h.tidp c p hp
  · intro c c' hcc; by_cases hc : c = k <;> by_cases hc' : c' = k
    · exact absurd (hc.trans hc'.symm) hcc
    · subst hc; have := h.tidle c'; simp [upd_apply, hc']; omega
    · subst hc'; have := h.tidle c; simp [upd_apply, hc]; omega
    · simpa [upd_apply, hc, hc'] using h.tidinj c c' hcc

/-- A record entered: it is the table's new head, with the counter's
new value as its pid. -/
theorem TableOK.enter {n : Nat} {g : Store} {V : Fin n → View} {T : List Nat}
    (h : TableOK g V T) (k : Fin n) {P : Nat} (hP : P ≠ 0) (hPn : P ≤ NPROC)
    (hk0 : (V k).inn = 0) (hfresh : ∀ c, (V c).inn ≠ P) :
    TableOK ((((g.set "npid" 0 (g "npid" 0 + 1)).set "pid" P (g "npid" 0 + 1)).set "nall" P
        (g "all" 0)).set "all" 0 P) (upd V k ⟨P, (V k).tid⟩) (P :: T) := by
  have hPT : P ∉ T := fun hm => by
    obtain ⟨-, c, hc⟩ := (h.mem P).1 hm
    exact hfresh c hc
  have htid : ∀ c, (upd V k ⟨P, (V k).tid⟩ c).tid = (V c).tid := by
    intro c; by_cases hc : c = k
    · subst hc; simp
    · simp [upd_apply, hc]
  have hne : ∀ p, p ∈ T → p ≠ P := fun p hp e => hPT (e ▸ hp)
  refine ⟨?_, List.nodup_cons.2 ⟨hPT, h.nd⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Store.set_def, String.reduceEq, and_false, false_and, ite_false, and_self, ite_true]
    refine .cons (h' := g "all" 0) hP (by simp [Nal, Store.set_def]) ?_
    exact chain_frame h.ch fun a ha => by simp [Store.set_def, hne a ha]
  · intro p hp; rcases List.mem_cons.1 hp with e | hp
    · rw [e]; exact hPn
    · exact h.rng p hp
  · intro p hp; rcases List.mem_cons.1 hp with e | hp
    · rw [e]; simp [Store.set_def]
    · have := h.pidle p hp; simp [Store.set_def, hne p hp]; omega
  · intro p q hp hq
    rcases List.mem_cons.1 hp with e | hp
    · rcases List.mem_cons.1 hq with e' | hq
      · intro _; rw [e, e']
      · have := h.pidle q hq; rw [e]; simp [Store.set_def, hne q hq]; omega
    · rcases List.mem_cons.1 hq with e' | hq
      · have := h.pidle p hp; rw [e']; simp [Store.set_def, hne p hp]; omega
      · simpa [Store.set_def, hne p hp, hne q hq] using h.pidinj p q hp hq
  · intro p
    constructor
    · intro hp; rcases List.mem_cons.1 hp with e | hp
      · rw [e]; exact ⟨hP, k, by simp⟩
      · obtain ⟨hp0, c, hc⟩ := (h.mem p).1 hp
        refine ⟨hp0, c, ?_⟩
        have hck : c ≠ k := fun e => hp0 (by rw [← hc, e, hk0])
        simpa [upd_apply, hck] using hc
    · rintro ⟨hp0, c, hc⟩
      by_cases hck : c = k
      · subst hck; simp at hc; exact List.mem_cons.2 (Or.inl hc.symm)
      · exact List.mem_cons.2 (Or.inr ((h.mem p).2 ⟨hp0, c, by simpa [upd_apply, hck] using hc⟩))
  · intro c; rw [htid]; have := h.tidle c; simp [Store.set_def]; omega
  · intro c p hp; rw [htid]; rcases List.mem_cons.1 hp with e | hp
    · have := h.tidle c; rw [e]; simp [Store.set_def]; omega
    · simpa [Store.set_def, hne p hp] using h.tidp c p hp
  · intro c c' hcc; rw [htid, htid]; exact h.tidinj c c' hcc

/-- The table without one of its records, the views' side. -/
theorem TableOK.drop_views {n : Nat} {g : Store} {V : Fin n → View} {A B : List Nat} {Z : Nat}
    (h : TableOK g V (A ++ Z :: B)) (k : Fin n) (hk : (V k).inn = Z)
    (hap : ∀ c, c ≠ k → (V c).inn ≠ Z) (p : Nat) :
    p ∈ A ++ B ↔ p ≠ 0 ∧ ∃ c, (upd V k ⟨0, (V k).tid⟩ c).inn = p := by
  have hnd := h.nd
  have hZ : Z ∉ A ++ B := by
    intro hm
    have := List.nodup_append.1 hnd
    rcases List.mem_append.1 hm with ha | hb
    · exact this.2.2 Z ha Z (List.mem_cons.2 (Or.inl rfl)) rfl
    · exact (List.nodup_cons.1 this.2.1).1 hb
  constructor
  · intro hp
    have hpT : p ∈ A ++ Z :: B := by
      rcases List.mem_append.1 hp with ha | hb
      · exact List.mem_append.2 (Or.inl ha)
      · exact List.mem_append.2 (Or.inr (List.mem_cons.2 (Or.inr hb)))
    obtain ⟨hp0, c, hc⟩ := (h.mem p).1 hpT
    have hck : c ≠ k := fun e => hZ (by rw [← hk, ← e, hc]; exact hp)
    exact ⟨hp0, c, by simpa [upd_apply, hck] using hc⟩
  · rintro ⟨hp0, c, hc⟩
    by_cases hck : c = k
    · subst hck; simp at hc; exact absurd hc.symm hp0
    · have hc' : (V c).inn = p := by simpa [upd_apply, hck] using hc
      have hpT := (h.mem p).2 ⟨hp0, c, hc'⟩
      have hpZ : p ≠ Z := fun e => hap c hck (hc'.trans e)
      rcases List.mem_append.1 hpT with ha | hb
      · exact List.mem_append.2 (Or.inl ha)
      · rcases List.mem_cons.1 hb with e | hb
        · exact absurd e hpZ
        · exact List.mem_append.2 (Or.inr hb)

/-- The rest of `TableOK` for the table without `Z`, given its chain
in a memory that differs from `g` in one word of `all` or `nall`. -/
theorem TableOK.drop {n : Nat} {g g' : Store} {V : Fin n → View} {A B : List Nat} {Z : Nat}
    (h : TableOK g V (A ++ Z :: B)) (k : Fin n) (hk : (V k).inn = Z)
    (hap : ∀ c, c ≠ k → (V c).inn ≠ Z)
    (hch : Chain (Nal g') (g' "all" 0) (A ++ B))
    (hpid : ∀ a, g' "pid" a = g "pid" a) (hnp : g' "npid" 0 = g "npid" 0) :
    TableOK g' (upd V k ⟨0, (V k).tid⟩) (A ++ B) := by
  have hsub : ∀ p, p ∈ A ++ B → p ∈ A ++ Z :: B := by
    intro p hp
    rcases List.mem_append.1 hp with ha | hb
    · exact List.mem_append.2 (Or.inl ha)
    · exact List.mem_append.2 (Or.inr (List.mem_cons.2 (Or.inr hb)))
  have htid : ∀ c, (upd V k ⟨0, (V k).tid⟩ c).tid = (V c).tid := by
    intro c; by_cases hc : c = k
    · subst hc; simp
    · simp [upd_apply, hc]
  have hnd : (A ++ B).Nodup := by
    have := List.nodup_append.1 h.nd
    exact List.nodup_append.2 ⟨this.1, (List.nodup_cons.1 this.2.1).2,
      fun a ha b hb => this.2.2 a ha b (List.mem_cons.2 (Or.inr hb))⟩
  refine ⟨hch, hnd, fun p hp => h.rng p (hsub p hp), ?_, ?_, h.drop_views k hk hap, ?_, ?_, ?_⟩
  · intro p hp; rw [hpid, hnp]; exact h.pidle p (hsub p hp)
  · intro p q hp hq; rw [hpid, hpid]; exact h.pidinj p q (hsub p hp) (hsub q hq)
  · intro c; rw [htid, hnp]; exact h.tidle c
  · intro c p hp; rw [htid, hpid]; exact h.tidp c p (hsub p hp)
  · intro c c' hcc; rw [htid, htid]; exact h.tidinj c c' hcc

/-- The head removed. -/
theorem TableOK.remove_head {n : Nat} {g : Store} {V : Fin n → View} {B : List Nat} {Z : Nat}
    (h : TableOK g V (Z :: B)) (k : Fin n) (hk : (V k).inn = Z)
    (hap : ∀ c, c ≠ k → (V c).inn ≠ Z) :
    TableOK (g.set "all" 0 (g "nall" Z)) (upd V k ⟨0, (V k).tid⟩) B := by
  obtain ⟨-, -, h', hr, hc⟩ := h.ch.cons_inv
  have hr' : g "nall" Z = h' := hr
  have := TableOK.drop (A := []) (g' := g.set "all" 0 (g "nall" Z)) h k hk hap
    (by simpa [Store.set_def, hr'] using chain_frame hc (g' := g.set "all" 0 (g "nall" Z))
          (fun a _ => by simp [Store.set_def]))
    (fun a => by simp [Store.set_def]) (by simp [Store.set_def])
  simpa using this

/-- A record after another removed. -/
theorem TableOK.remove_mid {n : Nat} {g : Store} {V : Fin n → View} {A B : List Nat} {prev Z : Nat}
    (h : TableOK g V ((A ++ [prev]) ++ Z :: B)) (k : Fin n) (hk : (V k).inn = Z)
    (hap : ∀ c, c ≠ k → (V c).inn ≠ Z) :
    TableOK (g.set "nall" prev (g "nall" Z)) (upd V k ⟨0, (V k).tid⟩) ((A ++ [prev]) ++ B) := by
  refine TableOK.drop h k hk hap ?_ (fun a => by simp [Store.set_def]) (by simp [Store.set_def])
  have hnd := h.nd
  obtain ⟨mid, hseg, hcz⟩ := h.ch.split
  obtain ⟨hsA, hp0, hpr⟩ := hseg.unsnoc
  obtain ⟨-, -, h', hr, hcB⟩ := hcz.cons_inv
  have hr' : g "nall" Z = h' := hr
  have hnd' := List.nodup_append.1 hnd
  have hndA := List.nodup_append.1 hnd'.1
  have hpA : ∀ a, a ∈ A → a ≠ prev := fun a ha e => hndA.2.2 a ha prev (by simp) e
  have hpB : ∀ b, b ∈ B → b ≠ prev := fun b hb e =>
    hnd'.2.2 prev (by simp) b (List.mem_cons.2 (Or.inr hb)) e.symm
  have hall : (g.set "nall" prev (g "nall" Z)) "all" 0 = g "all" 0 := by simp [Store.set_def]
  rw [hall]
  refine Seg.chain (m := h') ?_ ?_
  · refine (seg_frame hsA (g' := g.set "nall" prev (g "nall" Z))
      (fun a ha => by simp [Store.set_def, hpA a ha])).snoc hp0 ?_
    simp [Nal, Store.set_def, hr']
  · exact chain_frame hcB fun b hb => by simp [Store.set_def, hpB b hb]

/-! ## The invariant's clause for a CPU in a section -/

/-- The bound on a section's body, in model steps: five for each
record a walk passes, and at most nine around the walk. -/
def BODY_MAX : Nat := 9 + 5 * NPROC

theorem upd_self' {α β : Type} [DecidableEq α] (f : α → β) (a : α) : upd f a (f a) = f := by
  funext x; by_cases h : x = a <;> simp [upd_apply, h]

/-- What a lookup's result is, against the table. -/
def FindOK (g : Store) (c : Cpu) : Prop :=
  ∃ T, Chain (Nal g) (g "all" 0) T ∧
    (c.l "q" ≠ 0 → c.l "q" ∈ T ∧ g "pid" (c.l "q") = c.l "want") ∧
    (c.l "q" = 0 → ∀ p, p ∈ T → g "pid" p ≠ c.l "want")

/-- Where a run from inside a section ends: at a release, with the
CPU's facts for that pc, `Stable` under its view there and, after a
lookup, its result right. -/
def Post {n : Nat} (V : Fin n → View) (k : Fin n) (g' : Store) (c' : Cpu) : Prop :=
  relPc c'.pc ∧ CpuOK c' ∧ Stable g' (upd V k (view c')) ∧ (c'.pc = 79 → FindOK g' c')

/-- next_id's section: three steps. -/
theorem nextid_run {n : Nat} {g : Store} {c : Cpu} {V : Fin n → View} (k : Fin n)
    (hp : c.pc = 90) (hS : Stable g V) (hV : V k = view c) : Wp 3 g c (Post V k) := by
  obtain ⟨T, hT⟩ := hS
  have hi : (V k).inn = c.l "mine" := by rw [hV]; simp [view, hp]
  run_simp [hp]
  refine ⟨by simp [relPc], by simp [CpuOK], ?_, by simp⟩
  have hv : ∀ l1, l1 "mine" = c.l "mine" → l1 "id" = g "npid" 0 + 1 →
      view { pc := 93, id := c.id, l := l1 } = ⟨(V k).inn, g "npid" 0 + 1⟩ := by
    intro l1 h1 h2; simp [view, h1, h2, hi]
  rw [hv _ (by simp [upd_apply]) (by simp [upd_apply])]
  exact ⟨T, hT.nextid k⟩

/-- enter's section: seven steps. -/
theorem enter_run {n : Nat} {g : Store} {c : Cpu} {V : Fin n → View} (k : Fin n)
    (hp : c.pc = 19) (hS : Stable g V) (hV : V k = view c) (hP : c.l "p" ≠ 0)
    (hPn : c.l "p" ≤ NPROC) (hfresh : ∀ j, (V j).inn ≠ c.l "p") : Wp 7 g c (Post V k) := by
  obtain ⟨T, hT⟩ := hS
  have hk0 : (V k).inn = 0 := by rw [hV]; simp [view, hp]
  have ht : (V k).tid = c.l "tid" := by rw [hV]; simp [view, hp]
  run_simp [hp]
  refine ⟨by simp [relPc], by simp [CpuOK, upd_apply, hP, hPn], ?_, by simp⟩
  have hv : ∀ l1, l1 "p" = c.l "p" → l1 "tid" = c.l "tid" →
      view { pc := 26, id := c.id, l := l1 } = ⟨c.l "p", (V k).tid⟩ := by
    intro l1 h1 h2; simp [view, h1, h2, ht]
  rw [hv _ (by simp [upd_apply]) (by simp [upd_apply])]
  exact ⟨_, hT.enter k hP hPn hk0 hfresh⟩

/-! ### remove's section -/

/-- Where remove's walk ends: at pc 43 with memory as it was and the
cursor on `Z`, `prev` the record before it. `l0` is the locals the
walk does not write. -/
def RWalk (g : Store) (A : List Nat) (Z : Nat) (l0 : String → Nat) (i0 : Nat)
    (g' : Store) (c' : Cpu) : Prop :=
  g' = g ∧ c'.pc = 43 ∧ c'.id = i0 ∧ c'.l "q" = Z ∧
  (∀ x, x ≠ "prev" → x ≠ "q" → c'.l x = l0 x) ∧
  ((A = [] ∧ c'.l "prev" = 0) ∧ True ∨ ∃ A', A = A' ++ [c'.l "prev"])

/-- remove's walk from the cursor `q` over the records before `Z`:
four steps a record. -/
theorem remove_walk {g : Store} {A : List Nat} {Z : Nat} {l0 : String → Nat} {i0 : Nat}
    (hz : l0 "z" = Z) :
    ∀ (rest pre : List Nat) (c : Cpu), c.pc = 43 → c.id = i0 →
      (∀ x, x ≠ "prev" → x ≠ "q" → c.l x = l0 x) → pre ++ rest = A →
      Seg (Nal g) (c.l "q") rest Z → (∀ a, a ∈ rest → a ≠ Z) →
      ((pre = [] ∧ c.l "prev" = 0) ∧ True ∨ ∃ A', pre = A' ++ [c.l "prev"]) →
      ∃ m, m ≤ 4 * rest.length ∧ Wp m g c (RWalk g A Z l0 i0)
  | [], pre, c, hp, hid, hfr, hA, hs, _, hprev => by
    have hq : c.l "q" = Z := seg_nil_inv hs
    simp only [List.append_nil] at hA
    subst hA
    exact ⟨0, by simp, rfl, hp, hid, hq, hfr, hprev⟩
  | a :: rest, pre, c, hp, hid, hfr, hA, hs, hne, hprev => by
    obtain ⟨hq, ha0, h', hr, hs'⟩ := seg_cons_inv hs
    have hr' : g "nall" a = h' := hr
    have hzv : c.l "z" = Z := by rw [hfr "z" (by decide) (by decide), hz]
    have haZ : a ≠ Z := hne a (List.mem_cons.2 (Or.inl rfl))
    refine Wp.bind (j := 4) (B := 4 * rest.length) (by simp only [List.length_cons]; omega) ?_
    run_simp [hp, hq, ha0, hzv, haZ, hr']
    refine remove_walk hz rest (pre ++ [a]) _ rfl hid (fun x h1 h2 => ?_) (by simpa using hA)
      (by simpa [upd_apply] using hs') (fun b hb => hne b (List.mem_cons.2 (Or.inr hb)))
      (Or.inr ⟨pre, by simp [upd_apply]⟩)
    simp [upd_apply, h1, h2, hfr x h1 h2]

/-- remove's section, from its first instruction to its release. -/
theorem remove_run {n : Nat} {g : Store} {c : Cpu} {V : Fin n → View} (k : Fin n)
    (hp : c.pc = 40) (hS : Stable g V) (hV : V k = view c)
    (hz : c.l "z" = c.l "mine") (hm : c.l "mine" ≠ 0)
    (hap : ∀ j, j ≠ k → (V j).inn ≠ c.l "mine") : ∃ m, m ≤ BODY_MAX ∧ Wp m g c (Post V k) := by
  obtain ⟨T, hT⟩ := hS
  have hlen := hT.length_le
  have hk : (V k).inn = c.l "mine" := by rw [hV]; simp [view, hp]
  have ht : (V k).tid = c.l "tid" := by rw [hV]; simp [view, hp]
  have hmem : c.l "mine" ∈ T := (hT.mem _).2 ⟨hm, k, hk⟩
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hmem
  obtain ⟨mid, hseg, hcz⟩ := hT.ch.split
  obtain ⟨hmid, -, -⟩ := hcz.cons_inv
  rw [hmid] at hseg
  have hneA : ∀ a, a ∈ A → a ≠ c.l "mine" := fun a ha e =>
    (List.nodup_append.1 hT.nd).2.2 a ha _ (List.mem_cons.2 (Or.inl rfl)) e
  have hlA : A.length + 1 ≤ NPROC := by simp at hlen; omega
  refine Wp.bind (j := 3) (B := 4 * A.length + 5) (by unfold BODY_MAX; omega) ?_
  run_simp [hp]
  refine Wp.seq (Q := RWalk g A (c.l "mine") (upd c.l "zn" (g "nall" (c.l "z"))) c.id) (Nat.le_refl _)
    (remove_walk (by simp [upd_apply, hz]) A [] _ rfl rfl (fun x h1 h2 => by simp [upd_apply, h1, h2])
      rfl (by simpa [upd_apply] using hseg) hneA (Or.inl ⟨⟨rfl, by simp [upd_apply]⟩, trivial⟩)) ?_
  rintro g' c' ⟨rfl, hp', hid', hq', hfr', hprev⟩
  have hz' : c'.l "z" = c.l "mine" := by
    rw [hfr' "z" (by decide) (by decide)]; simp [upd_apply, hz]
  have hm' : c'.l "mine" = c.l "mine" := by
    rw [hfr' "mine" (by decide) (by decide)]; simp [upd_apply]
  have ht' : c'.l "tid" = c.l "tid" := by
    rw [hfr' "tid" (by decide) (by decide)]; simp [upd_apply]
  have hzn' : c'.l "zn" = g' "nall" (c.l "mine") := by
    rw [hfr' "zn" (by decide) (by decide)]; simp [upd_apply, hz]
  have hv : view { pc := 54, id := c'.id, l := c'.l } = ⟨0, (V k).tid⟩ := by
    simp [view, ht, ht']
  rcases hprev with ⟨⟨rfl, hpv⟩, -⟩ | ⟨A', rfl⟩
  · simp only [List.nil_append] at hT
    refine ⟨5, by omega, ?_⟩
    run_simp [hp', hq', hm, hz', hpv, hzn']
    refine ⟨by simp [relPc], by simp [CpuOK, hz', hm', hm], ?_, by simp⟩
    rw [hv]
    exact ⟨_, hT.remove_head k hk hap⟩
  · have hpv0 : c'.l "prev" ≠ 0 := hT.ch.mem_ne_zero (by simp)
    refine ⟨4, by omega, ?_⟩
    run_simp [hp', hq', hm, hz', hpv0, hzn']
    refine ⟨by simp [relPc], by simp [CpuOK, hz', hm', hm], ?_, by simp⟩
    rw [hv]
    exact ⟨_, hT.remove_mid k hk hap⟩

/-! ### find's section -/

/-- Where find's walk ends: at pc 78 with memory as it was, and the
cursor on the record with the pid, or 0 and no record has it. -/
def FWalk (g : Store) (T : List Nat) (W : Nat) (l0 : String → Nat) (i0 : Nat)
    (g' : Store) (c' : Cpu) : Prop :=
  g' = g ∧ c'.pc = 78 ∧ c'.id = i0 ∧
  (∀ x, x ≠ "q" → x ≠ "qp" → c'.l x = l0 x) ∧
  (c'.l "q" ≠ 0 → c'.l "q" ∈ T ∧ g "pid" (c'.l "q") = W) ∧
  (c'.l "q" = 0 → ∀ p, p ∈ T → g "pid" p ≠ W)

/-- find's walk from the cursor `q` over the rest of the table: five
steps a record. -/
theorem find_walk {g : Store} {T : List Nat} {W : Nat} {l0 : String → Nat} {i0 : Nat}
    (hW : l0 "want" = W) :
    ∀ (rest pre : List Nat) (c : Cpu), c.pc = 71 → c.id = i0 →
      (∀ x, x ≠ "q" → x ≠ "qp" → c.l x = l0 x) → pre ++ rest = T →
      Chain (Nal g) (c.l "q") rest → (∀ p, p ∈ pre → g "pid" p ≠ W) →
      ∃ m, m ≤ 5 * rest.length + 1 ∧ Wp m g c (FWalk g T W l0 i0)
  | [], pre, c, hp, hid, hfr, hT, hch, hpre => by
    have hq : c.l "q" = 0 := hch.nil_inv
    simp only [List.append_nil] at hT
    subst hT
    refine ⟨1, by simp, ?_⟩
    run_simp [hp, hq]
    exact ⟨rfl, rfl, hid, hfr, fun h => absurd hq h, fun _ => hpre⟩
  | a :: rest, pre, c, hp, hid, hfr, hT, hch, hpre => by
    obtain ⟨hq, ha0, h', hr, hch'⟩ := hch.cons_inv
    have hr' : g "nall" a = h' := hr
    have hw : c.l "want" = W := by rw [hfr "want" (by decide) (by decide), hW]
    have haT : a ∈ T := by rw [← hT]; simp
    by_cases hpid : g "pid" a = W
    · refine ⟨4, by simp only [List.length_cons]; omega, ?_⟩
      run_simp [hp, hq, ha0, hw, hpid]
      refine ⟨rfl, rfl, hid, fun x h1 h2 => ?_, fun _ => ⟨?_, ?_⟩, fun h => ?_⟩
      · simp [upd_apply, h2, hfr x h1 h2]
      · simpa [upd_apply, hq] using haT
      · simpa [upd_apply, hq] using hpid
      · simp [upd_apply, hq] at h; exact absurd h ha0
    · refine Wp.bind (j := 5) (B := 5 * rest.length + 1) (by simp only [List.length_cons]; omega) ?_
      run_simp [hp, hq, ha0, hw, hpid, hr']
      refine find_walk hW rest (pre ++ [a]) _ rfl hid (fun x h1 h2 => ?_) (by simpa using hT)
        (by simpa [upd_apply] using hch') ?_
      · simp [upd_apply, h1, h2, hfr x h1 h2]
      · intro p hp'; rcases List.mem_append.1 hp' with h | h
        · exact hpre p h
        · simp at h; rw [h]; exact hpid

/-- find's section, from its first instruction to its release. -/
theorem find_run {n : Nat} {g : Store} {c : Cpu} {V : Fin n → View} (k : Fin n)
    (hp : c.pc = 69) (hS : Stable g V) (hV : V k = view c) :
    ∃ m, m ≤ BODY_MAX ∧ Wp m g c (Post V k) := by
  obtain ⟨T, hT⟩ := hS
  have hlen := hT.length_le
  refine Wp.bind (j := 2) (B := 5 * T.length + 1 + 1) (by unfold BODY_MAX; omega) ?_
  run_simp [hp]
  refine Wp.seq (Q := FWalk g T (c.l "want") (upd c.l "wb" (g "npid" 0)) c.id) (Nat.le_refl _)
    (find_walk (by simp [upd_apply]) T [] _ rfl rfl (fun x h1 h2 => by simp [upd_apply, h1, h2]) rfl
      (by simpa [upd_apply] using hT.ch) (by simp)) ?_
  rintro g' c' ⟨rfl, hp', hid', hfr', hhit, hmiss⟩
  have hm' : c'.l "mine" = c.l "mine" := by
    rw [hfr' "mine" (by decide) (by decide)]; simp [upd_apply]
  have ht' : c'.l "tid" = c.l "tid" := by
    rw [hfr' "tid" (by decide) (by decide)]; simp [upd_apply]
  have hw' : c'.l "want" = c.l "want" := by
    rw [hfr' "want" (by decide) (by decide)]; simp [upd_apply]
  refine ⟨1, by omega, ?_⟩
  run_simp [hp']
  refine ⟨by simp [relPc], by simp [CpuOK], ?_, fun _ => ⟨T, hT.ch, ?_, ?_⟩⟩
  · have hv : view { pc := 79, id := c'.id, l := c'.l } = V k := by
      rw [hV]; simp [view, hp, hm', ht']
    rw [hv, upd_self']
    exact ⟨T, hT⟩
  · rw [hw']; exact hhit
  · rw [hw']; exact hmiss

end Proc.Table
