-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole2
import model.Switch

/-!
# scheduler/loop_tso2.lean

scheduler/loop_tso.lean's port to the second family
(scheduler/whole2.lean: the loop with the doubly linked level lists of
scheduler/runqueue2.lean in its calls), begun. This file is the half
that is of the program's text alone: the windows `Wb`, the insert's
and the pre-switch ranges, where `me` is the CPU's index, and the
per-instruction facts, all at whole2.lean's pcs (its header has the
table; `old2new`), checked by `decide +kernel`, and `windows`.

What the doubly linked lists change for x86-TSO: nothing in kind. The
new stores (`qprev` beside each link, `qlv` and `qof` after the tail,
the pop's `qprev` of the new head and `qof` of the taken thread) are
inside the queue's lock section, before its release, so the windows
only lengthen; and no plain load inside a window is of a new word
(`chkLoad` is loop_tso.lean's, unchanged: the CPU's own control block,
or the insert's head and tail). scheduler/loop_tso_sim.py with `2` as
its first argument runs model/Switch.lean's machine on this program
and checks every hypothesis of the theorem on executions.

Owed, and waiting on scheduler/whole2_thm.lean and the second family's
invariants (whole2_j, whole2_r): the facts read from the SC invariant
(`me_id`, `resume_pc`, `save_apart`, the queue words' writers inside
their section), `stable`, and the theorems. Until then
scheduler/loop_tso.lean, of the first family, is the loop's x86-TSO
theorem.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Scheduler.Whole2
open Model Model.Switch

/-! ## The windows and the per-instruction check -/

/-- The windows: from an entry to the next read-modify-write (and the
pc off the program's end, which the loop's test names). -/
def Wb (pc : Nat) : Bool :=
  decide ((3 ≤ pc ∧ pc ≤ 25) ∨ (28 ≤ pc ∧ pc ≤ 40) ∨ (47 ≤ pc ∧ pc ≤ 60) ∨ (63 ≤ pc ∧ pc ≤ 70) ∨
          (91 ≤ pc ∧ pc ≤ 104) ∨ (139 ≤ pc ∧ pc ≤ 146) ∨ pc = 148 ∨ (167 ≤ pc ∧ pc ≤ 171) ∨
          pc = 174 ∨ (176 ≤ pc ∧ pc ≤ 205) ∨ (212 ≤ pc ∧ pc ≤ 225) ∨ 228 ≤ pc)

/-- Inside an enqueue's stores: from its link store to its release. -/
def insB (pc : Nat) : Bool :=
  decide ((47 ≤ pc ∧ pc ≤ 60) ∨ (91 ≤ pc ∧ pc ≤ 104) ∨ (212 ≤ pc ∧ pc ≤ 225))

/-- In a window, with the switch ahead and nothing that drains before
it. -/
def csB (pc : Nat) : Bool :=
  decide ((167 ≤ pc ∧ pc ≤ 171) ∨ pc = 174 ∨ (176 ≤ pc ∧ pc ≤ 182))

/-- Where `me` is the CPU's index: everywhere but the five
instructions from the switch's resumption to its reload. -/
def meB (pc : Nat) : Bool := decide ((1 ≤ pc ∧ pc ≤ 182) ∨ 188 ≤ pc)

/-- The words of a CPU's control block. -/
def percpu (w : String) : Bool :=
  w == "current" || w == "pcount" || w == "prev" || w == "prevst" || w == "next" ||
  w == "idle" || w == "blk" || w == "need_resched" || w == "slice"

/-- A reference to this CPU's slot of a per-CPU word. -/
def ownRef (pc : Nat) (r : Ref) : Bool :=
  r.idx == some .cpu || (r.idx == some (.var "me") && meB pc)

/-- A switch. -/
def isSw : Instr → Bool
  | .switch .. => true
  | _ => false

/-- A plain load in a window is of the CPU's own control block, or an
insert's of its FIFO's head or tail. -/
def chkLoad (pc : Nat) : Instr → Bool
  | .load _ r => !Wb pc || (percpu r.name && ownRef pc r) ||
      (insB pc && (r == Ref.at "qhead" (.var "ei") || r == Ref.at "qtail" (.var "ei")))
  | _ => true

/-- A write to a per-CPU word is to the CPU's own slot. -/
def chkPercpu (pc : Nat) (ins : Instr) : Bool :=
  match ins.wref? with
  | some r => !percpu r.name || ownRef pc r
  | none => true

/-- A write to a head or a tail is an insert's at `ei` or the pop's at
`pi`. -/
def chkQueue (pc : Nat) (ins : Instr) : Bool :=
  match ins.wref? with
  | some r => !(r.name == "qhead" || r.name == "qtail") ||
      (insB pc && r.idx == some (.var "ei")) || (pc == 139 && r.idx == some (.var "pi"))
  | none => true

/-- A non-draining instruction of a window that can step into an
insert's stores is in them and keeps `ei`. -/
def chkIns (pc : Nat) (ins : Instr) : Bool :=
  !Wb pc || ins.drains || isSw ins || !((ins.nextPcs pc).any insB) ||
    (insB pc && ins.def? != some "ei")

/-- One that can step toward the switch is on the way and keeps `next`
and `cur`. -/
def chkCs (pc : Nat) (ins : Instr) : Bool :=
  !Wb pc || ins.drains || isSw ins || !((ins.nextPcs pc).any csB) ||
    (csB pc && ins.def? != some "next" && ins.def? != some "cur")

/-- None steps to the prepared context's instruction. -/
def chk28 (pc : Nat) (ins : Instr) : Bool :=
  !Wb pc || ins.drains || isSw ins || !((ins.nextPcs pc).any (· == 28))

/-- The one switch is at 182, from `cur` to `next`, and the one
prepared context at 28, of `t`. -/
def chkCtx (pc : Nat) : Instr → Bool
  | .switch a b => pc == 182 && a == .var "cur" && b == .var "next"
  | .ctxinit t _ => pc == 28 && t == .var "t"
  | _ => true

/-- The per-instruction facts. -/
def insCheck (pc : Nat) (ins : Instr) : Bool :=
  chkLoad pc ins && chkPercpu pc ins && chkQueue pc ins && chkIns pc ins && chkCs pc ins &&
  chk28 pc ins && chkCtx pc ins

def progCheck : Bool :=
  (List.range progL.length).all fun pc =>
    match progL[pc]? with
    | none => true
    | some ins => insCheck pc ins

set_option maxRecDepth 100000 in
theorem prog_check : progCheck = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem windows_check : Switch.windowsCheck progL Wb = true := by decide +kernel

theorem windows : Switch.Windows prog (fun pc => Wb pc = true) := by
  rw [prog_eq]; exact Switch.Windows.of_check windows_check

theorem key (pc : Nat) (ins : Instr) (hins : prog[pc]? = some ins) :
    ((((((chkLoad pc ins = true ∧ chkPercpu pc ins = true) ∧ chkQueue pc ins = true) ∧
      chkIns pc ins = true) ∧ chkCs pc ins = true) ∧ chk28 pc ins = true) ∧
      chkCtx pc ins = true) := by
  rw [prog_eq] at hins
  have hlt : pc < progL.length := (List.getElem?_eq_some_iff.1 hins).1
  have := List.all_eq_true.1 prog_check pc (List.mem_range.2 hlt)
  simpa [hins, insCheck] using this

theorem isSw_false {ins : Instr} (hns : ∀ a b, ins ≠ Instr.switch a b) : isSw ins = false := by
  cases ins <;> first | exact absurd rfl (hns _ _) | rfl

/-- The one switch: at 182, from `cur` to `next`. -/
theorem switch_where {pc : Nat} {a b : Expr} (hins : prog[pc]? = some (Instr.switch a b)) :
    pc = 182 ∧ a = .var "cur" ∧ b = .var "next" := by
  have h := (key pc _ hins).2
  simp only [chkCtx, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- The one prepared context: at 28, of `t`. -/
theorem ctxinit_where {pc : Nat} {t : Expr} {p : Nat} (hins : prog[pc]? = some (Instr.ctxinit t p)) :
    pc = 28 ∧ t = .var "t" := by
  have h := (key pc _ hins).2
  simp only [chkCtx, Bool.and_eq_true, beq_iff_eq] at h
  exact h

/-- A plain load in a window. -/
theorem load_where {pc : Nat} {x : String} {r : Ref} (hins : prog[pc]? = some (Instr.load x r))
    (hW : Wb pc = true) :
    (percpu r.name = true ∧ ownRef pc r = true) ∨
    (insB pc = true ∧ (r.name = "qhead" ∨ r.name = "qtail") ∧ r.idx = some (.var "ei")) := by
  have h := (key pc _ hins).1.1.1.1.1.1
  simp only [chkLoad, hW, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq] at h
  rcases h with h | ⟨hi, rfl | rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨hi, Or.inl rfl, rfl⟩
  · exact Or.inr ⟨hi, Or.inr rfl, rfl⟩

/-- A write to a per-CPU word is to the writer's own slot. -/
theorem write_percpu {pc : Nat} {ins : Instr} {r : Ref} (hins : prog[pc]? = some ins)
    (hrf : ins.wref? = some r) (hn : percpu r.name = true) : ownRef pc r = true := by
  have h := (key pc ins hins).1.1.1.1.1.2
  simp only [chkPercpu, hrf, hn, Bool.not_true, Bool.false_or] at h
  exact h

/-- A write to a head or a tail: an insert's at `ei`, or the pop's at
`pi`. -/
theorem write_queue {pc : Nat} {ins : Instr} {r : Ref} (hins : prog[pc]? = some ins)
    (hrf : ins.wref? = some r) (hn : r.name = "qhead" ∨ r.name = "qtail") :
    (insB pc = true ∧ r.idx = some (.var "ei")) ∨ (pc = 139 ∧ r.idx = some (.var "pi")) := by
  have h := (key pc ins hins).1.1.1.1.2
  have hq : (r.name == "qhead" || r.name == "qtail") = true := by
    rcases hn with hn | hn <;> simp [hn]
  simp only [chkQueue, hrf, hq, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq] at h
  exact h

/-- A non-draining instruction of a window whose step lands in an
insert's stores is in them, and keeps `ei`. -/
theorem into_ins {pc pc' : Nat} {ins : Instr} (hins : prog[pc]? = some ins) (hW : Wb pc = true)
    (hdr : ins.drains = false) (hns : ∀ a b, ins ≠ Instr.switch a b)
    (hmem : pc' ∈ ins.nextPcs pc) (hin : insB pc' = true) :
    insB pc = true ∧ ins.def? ≠ some "ei" := by
  have h := (key pc ins hins).1.1.1.2
  have hany : (ins.nextPcs pc).any insB = true := List.any_eq_true.2 ⟨pc', hmem, hin⟩
  simp only [chkIns, hW, hdr, isSw_false hns, hany, Bool.not_true, Bool.false_or,
    Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  exact h

/-- A non-draining instruction of a window whose step lands on the way
to the switch is on the way, and keeps `next` and `cur`. -/
theorem into_cs {pc pc' : Nat} {ins : Instr} (hins : prog[pc]? = some ins) (hW : Wb pc = true)
    (hdr : ins.drains = false) (hns : ∀ a b, ins ≠ Instr.switch a b)
    (hmem : pc' ∈ ins.nextPcs pc) (hin : csB pc' = true) :
    csB pc = true ∧ ins.def? ≠ some "next" ∧ ins.def? ≠ some "cur" := by
  have h := (key pc ins hins).1.1.2
  have hany : (ins.nextPcs pc).any csB = true := List.any_eq_true.2 ⟨pc', hmem, hin⟩
  simp only [chkCs, hW, hdr, isSw_false hns, hany, Bool.not_true, Bool.false_or,
    Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- No non-draining instruction of a window steps to the prepared
context's instruction: a save made there is the oldest entry. -/
theorem into_28 {pc : Nat} {ins : Instr} (hins : prog[pc]? = some ins) (hW : Wb pc = true)
    (hdr : ins.drains = false) (hns : ∀ a b, ins ≠ Instr.switch a b) : 28 ∉ ins.nextPcs pc := by
  have h := (key pc ins hins).1.2
  intro hm
  have hany : (ins.nextPcs pc).any (· == 28) = true := List.any_eq_true.2 ⟨28, hm, by simp⟩
  simp [chk28, hW, hdr, isSw_false hns, hany] at h

end Scheduler.Whole2
