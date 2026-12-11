-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.root_live4
import scheduler.loop_tso3
import model.Switch

/-!
# scheduler/loop_tso4.lean

The loop the kernel runs under x86-TSO with a switch's save in the
store buffer (model/Switch.lean; PLAN.md, G8p, Part 2, L3):
scheduler/loop_tso3.lean's statements over scheduler/whole4.lean's
program, the loop whose enqueue reads the thread's level under the
queue's lock, at that program's pcs (scheduler/whole4_renum.py is the
map). loop_tso.lean's header has the argument; it is the same here:
the switch is 231 and the loop's entry 217.

The first half is of the program's text alone: the windows `Wb`, the
insert's and the pre-switch ranges, where `me` is the CPU's index, and
the per-instruction facts, checked by `decide +kernel` on this
listing, and `windows`. What the enqueue's new instructions change:
nothing in kind. Its exchange of the thread's queue word (47, 107,
259) is a locked instruction and empties the buffer; the scan after it
(to 59, 119, 271) loads the thread's base and its lending counts and
stores nothing, so it is in no window, and the windows begin, as they
did, at the link's store. The base's store at 31 is inside the window
that the arrival's fetch-and-add ends.

The second half reads the SC invariant across scheduler/
whole4_r.lean's refinement from loop_tso3.lean's own lemmas of the
loop before (`me_id`, `resume_pc`, `save_apart`: facts of `me`, `cur`,
`next`, `t` and the context table, which the map keeps), and the
queue's facts from scheduler/root_live4.lean (`qfacts_reach`,
`cr_ne`); then `stable`, `excl`, and `loop_tso` (every state the
machine reaches has an SC-reachable drained view), `loop_buffers_tso`,
`loop_mem_tso`, `resume_saved`, `pending_running`, `blocked_saved`,
and whole4_thm.lean's twelve theorems of the drained view.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Scheduler.Whole4
open Model Model.Switch Scheduler.Fifo
open Threads (BLOCKED RUNNING RUNNABLE WAKING)

variable {n : Nat}

/-! ## The windows and the per-instruction check -/

/-- The windows: from an entry to the next read-modify-write (and the
pc off the program's end, which the loop's test names). -/
def Wb (pc : Nat) : Bool :=
  decide ((3 ≤ pc ∧ pc ≤ 25) ∨ (28 ≤ pc ∧ pc ≤ 41) ∨ (61 ≤ pc ∧ pc ≤ 73) ∨ (76 ≤ pc ∧ pc ≤ 83) ∨
          (121 ≤ pc ∧ pc ≤ 133) ∨ (188 ≤ pc ∧ pc ≤ 195) ∨ pc = 197 ∨ (216 ≤ pc ∧ pc ≤ 220) ∨
          pc = 223 ∨ (225 ≤ pc ∧ pc ≤ 253) ∨ (273 ≤ pc ∧ pc ≤ 285) ∨ 288 ≤ pc)

/-- Inside an enqueue's stores: from its link store to its release. -/
def insB (pc : Nat) : Bool :=
  decide ((61 ≤ pc ∧ pc ≤ 73) ∨ (121 ≤ pc ∧ pc ≤ 133) ∨ (273 ≤ pc ∧ pc ≤ 285))

/-- In a window, with the switch ahead and nothing that drains before
it. -/
def csB (pc : Nat) : Bool :=
  decide ((216 ≤ pc ∧ pc ≤ 220) ∨ pc = 223 ∨ (225 ≤ pc ∧ pc ≤ 231))

/-- Where `me` is the CPU's index: everywhere but the five
instructions from the switch's resumption to its reload. -/
def meB (pc : Nat) : Bool := decide ((1 ≤ pc ∧ pc ≤ 231) ∨ 237 ≤ pc)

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
      (insB pc && r.idx == some (.var "ei")) || (pc == 188 && r.idx == some (.var "pi"))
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

/-- The one switch is at 231, from `cur` to `next`, and the one
prepared context at 28, of `t`. -/
def chkCtx (pc : Nat) : Instr → Bool
  | .switch a b => pc == 231 && a == .var "cur" && b == .var "next"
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

/-- The one switch: at 231, from `cur` to `next`. -/
theorem switch_where {pc : Nat} {a b : Expr} (hins : prog[pc]? = some (Instr.switch a b)) :
    pc = 231 ∧ a = .var "cur" ∧ b = .var "next" := by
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
    (insB pc = true ∧ r.idx = some (.var "ei")) ∨ (pc = 188 ∧ r.idx = some (.var "pi")) := by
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

/-! ## What the SC invariants give

Whole3's facts (scheduler/loop_tso3.lean, of the loop before), read
across scheduler/whole4_r.lean's refinement: each is of `me`, `cur`,
`next`, `t`, the state word or the context table, which the map
keeps. -/

private def PhiT (p : Nat) : Prop :=
  (((1 ≤ p ∧ p ≤ 231) ∨ 237 ≤ p) → (1 ≤ phi p ∧ phi p ≤ 192) ∨ 198 ≤ phi p) ∧
  (((216 ≤ p ∧ p ≤ 220) ∨ p = 223 ∨ (225 ≤ p ∧ p ≤ 231)) →
    (177 ≤ phi p ∧ phi p ≤ 181) ∨ phi p = 184 ∨ (186 ≤ phi p ∧ phi p ≤ 192)) ∧
  (p = 28 → phi p = 28) ∧ (p = 231 → phi p = 192) ∧ (phi p = 193 → p = 232)

private instance (p : Nat) : Decidable (PhiT p) := by unfold PhiT; infer_instance

private theorem phi_t_tbl : ∀ p : Fin 299, PhiT p.val := by decide +kernel

/-- The map at the pcs this module names. -/
private theorem phi_t (p : Nat) : PhiT p := by
  by_cases h : p < 299
  · exact phi_t_tbl ⟨p, h⟩
  · have e : phi p = p - 50 := phi_big (by omega)
    unfold PhiT; rw [e]; omega

section sc
variable {c : Sys n}

/-- A CPU's index is its number. -/
theorem cpu_id (h : Reach prog (init n) c) (k : Fin n) : (c.cpu k).id = k.val := id_reach h k

/-- `me` is the CPU's index wherever the program uses it. -/
theorem me_id (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) c) (k : Fin n)
    (hp : meB (c.cpu k).pc = true) : (c.cpu k).l "me" = (c.cpu k).id := by
  obtain ⟨a, ha, he⟩ := refines h
  simp only [meB, decide_eq_true_eq] at hp
  have hpa : Whole3.meB (a.cpu k).pc = true := by
    simp only [Whole3.meB, decide_eq_true_eq]
    rw [pc_eq he k]; exact (phi_t _).1 hp
  have := Whole3.me_id hn ha k hpa
  rw [local_eq he k "me" (by decide), Whole3.cpu_id hn ha k] at this
  rw [this, cpu_id h k]

/-- A reference to the CPU's own slot evaluates to its number. -/
theorem ownRef_eval (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) c) (k : Fin n)
    {r : Ref} (hr : ownRef (c.cpu k).pc r = true) : r.eval (c.cpu k) = k.val := by
  simp only [ownRef, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hr
  unfold Ref.eval
  rcases hr with hr | ⟨hr, hm⟩
  · rw [hr]; exact cpu_id h k
  · rw [hr]
    show (c.cpu k).l "me" = k.val
    rw [me_id hn h k hm, cpu_id h k]

/-- Every context a switch resumes is at the loop's entry. -/
theorem resume_pc (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) c) (k : Fin n)
    (hp : (c.cpu k).pc = 231) : (c.ctx ((c.cpu k).l "next")).pc = 232 := by
  obtain ⟨a, ha, he⟩ := refines h
  have hpa : (a.cpu k).pc = 192 := by rw [pc_eq he k]; exact (phi_t _).2.2.2.1 hp
  have h3 := Whole3.resume_pc hn ha k hpa
  rw [local_eq he k "next" (by decide)] at h3
  have h1 : phi (c.ctx ((c.cpu k).l "next")).pc = (a.ctx ((c.cpu k).l "next")).pc :=
    congrArg Ctxt.pc (rel_ctx rm he ((c.cpu k).l "next"))
  exact (phi_t _).2.2.2.2 (h1.trans h3)

/-- Where a switch lands. -/
theorem switch_pc (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) c) (k : Fin n)
    (v : Nat) {sa ld : Expr} (hins : prog[(c.cpu k).pc]? = some (Instr.switch sa ld)) :
    ((step prog c k v).cpu k).pc = 232 := by
  obtain ⟨hp, rfl, rfl⟩ := switch_where hins
  rw [step_switch c k v hins]
  simp only [upd_same, swTo, upd_apply, Expr.eval]
  split
  · rw [hp]
  · exact resume_pc hn h k hp

/-- The thread a CPU saves or prepares is not the one another is on
its way to resume: a save is of the saver's running thread and a
prepared context is of a WAKING thread; `next` is the other's claim,
or its own idle thread, or none. -/
theorem save_apart (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) c) (i j : Fin n)
    (hij : i ≠ j) {ins : Instr} {e : Expr} (hins : prog[(c.cpu i).pc]? = some ins)
    (hsv : saves? ins = some e) (hj : csB (c.cpu j).pc = true) :
    e.eval (c.cpu i) ≠ (c.cpu j).l "next" := by
  obtain ⟨a, ha, he⟩ := refines h
  simp only [csB, decide_eq_true_eq] at hj
  have hja : Whole3.csB (a.cpu j).pc = true := by
    simp only [Whole3.csB, decide_eq_true_eq]
    rw [pc_eq he j]; exact (phi_t _).2.1 hj
  have hnx : (a.cpu j).l "next" = (c.cpu j).l "next" := local_eq he j "next" (by decide)
  cases ins with
  | switch sa ld =>
    obtain ⟨hp, rfl, -⟩ := switch_where hins
    cases hsv
    have hia : Whole3.prog[(a.cpu i).pc]? = some (Instr.switch (.var "cur") (.var "next")) := by
      rw [pc_eq he i, (phi_t _).2.2.2.1 hp]; exact Whole3.entry_is
    have h3 := Whole3.save_apart hn ha i j hij hia rfl hja
    rw [hnx] at h3
    intro heq
    apply h3
    show (a.cpu i).l "cur" = _
    rw [local_eq he i "cur" (by decide)]; exact heq
  | ctxinit t p =>
    obtain ⟨hp, rfl⟩ := ctxinit_where hins
    cases hsv
    have hia : Whole3.prog[(a.cpu i).pc]? =
        some (Instr.ctxinit (.var "t") Whole3.ENTRY) := by
      rw [pc_eq he i, (phi_t _).2.2.1 hp, Whole3.prog_eq]; rfl
    have h3 := Whole3.save_apart hn ha i j hij hia rfl hja
    rw [hnx] at h3
    intro heq
    apply h3
    show (a.cpu i).l "t" = _
    rw [local_eq he i "t" (by decide)]; exact heq
  | _ => simp [saves?] at hsv

end sc

/-! ## The stable sets -/

/-- What a CPU may plainly load before it drains: its own control
block, and inside an insert the head and the tail of its FIFO. -/
def Stab (s : Sys n) (j : Fin n) (w : String) (x : Nat) : Prop :=
  (percpu w = true ∧ x = j.val) ∨
  (insB (s.cpu j).pc = true ∧ (w = "qhead" ∨ w = "qtail") ∧ x = (s.cpu j).l "ei")

/-- The context a CPU may resume before it drains: `next`, on the way
to the switch. -/
def CStab (s : Sys n) (j : Fin n) (t : Nat) : Prop :=
  csB (s.cpu j).pc = true ∧ t = (s.cpu j).l "next"

theorem stable (hn : n ≤ Scheduler.Loop.NCPU) :
    Switch.Stable (n := n) prog (fun pc => Wb pc = true) Stab CStab where
  resume := by
    intro s hr k v sa ld hins
    rw [switch_pc hn hr k v hins]; decide
  load := by
    intro s hr k x r hins hW
    rcases load_where hins hW with ⟨hp, ho⟩ | ⟨hin, hw, hidx⟩
    · exact Or.inl ⟨hp, ownRef_eval hn hr k ho⟩
    · refine Or.inr ⟨hin, hw, ?_⟩
      unfold Ref.eval; rw [hidx]; rfl
  own := by
    intro s hr k v ins hins hW hdr w x hst
    rcases hst with hst | ⟨hin, hw, hx⟩
    · exact Or.inl hst
    · by_cases hsw : ∃ a b, ins = Instr.switch a b
      · obtain ⟨a, b, rfl⟩ := hsw
        rw [switch_pc hn hr k v hins] at hin
        exact absurd hin (by decide)
      · have hs : ∀ a b, ins ≠ Instr.switch a b := fun a b hh => hsw ⟨a, b, hh⟩
        obtain ⟨hpc, hdef⟩ := into_ins hins hW hdr hs (step_pc_mem s k v hins hs) hin
        refine Or.inr ⟨hpc, hw, ?_⟩
        rw [hx, step_keeps_local prog s k v hins hs hdef]
  other := by
    intro s _ k j v hjk w x hst
    unfold Stab at hst ⊢
    rw [step_cpu_ne (prog := prog) s k j v hjk]
    exact hst
  apart := by
    intro s hr i j hij ins r hins hrf hst
    rcases hst with ⟨hp, hx⟩ | ⟨hin, hw, hx⟩
    · -- a per-CPU word: the writer's own slot, and it is not CPU j
      have := ownRef_eval hn hr i (write_percpu hins hrf hp)
      rw [this] at hx
      exact hij (Fin.ext hx)
    · -- a head or a tail: two sections are of two queues
      have hQ := qfacts_reach hn hr
      simp only [insB, decide_eq_true_eq] at hin
      have hcj : crIdx (s.cpu j) ((s.cpu j).l "ei") := hQ.cr_ei j hin
      rcases write_queue hins hrf hw with ⟨hpi, hidx⟩ | ⟨hpi, hidx⟩
      · simp only [insB, decide_eq_true_eq] at hpi
        have hci : crIdx (s.cpu i) ((s.cpu i).l "ei") := hQ.cr_ei i hpi
        have hev : r.eval (s.cpu i) = (s.cpu i).l "ei" := by unfold Ref.eval; rw [hidx]; rfl
        rw [hev] at hx
        exact cr_ne hr hij hci hcj hx
      · have hci : crIdx (s.cpu i) ((s.cpu i).l "pi") :=
          (hQ.fnd i (Or.inr (Or.inr hpi))).cr (by omega)
        have hev : r.eval (s.cpu i) = (s.cpu i).l "pi" := by unfold Ref.eval; rw [hidx]; rfl
        rw [hev] at hx
        exact cr_ne hr hij hci hcj hx
  cload := by
    intro s _ k sa ld hins
    obtain ⟨hp, -, rfl⟩ := switch_where hins
    exact ⟨by rw [hp]; decide, rfl⟩
  cown := by
    intro s hr k v ins hins hW hdr t hst
    obtain ⟨hin, ht⟩ := hst
    by_cases hsw : ∃ a b, ins = Instr.switch a b
    · obtain ⟨a, b, rfl⟩ := hsw
      rw [switch_pc hn hr k v hins] at hin
      exact absurd hin (by decide)
    · have hs : ∀ a b, ins ≠ Instr.switch a b := fun a b hh => hsw ⟨a, b, hh⟩
      obtain ⟨hpc, hdef, -⟩ := into_cs hins hW hdr hs (step_pc_mem s k v hins hs) hin
      refine ⟨hpc, ?_⟩
      rw [ht, step_keeps_local prog s k v hins hs hdef]
  cother := by
    intro s _ k j v hjk t hst
    unfold CStab at hst ⊢
    rw [step_cpu_ne (prog := prog) s k j v hjk]
    exact hst
  capart := by
    intro s hr i j hij ins e hins hsv hst
    exact save_apart hn hr i j hij hins hsv hst.1 hst.2

/-- No CPU is about to resume a thread that another is about to save
or prepare. -/
theorem excl (hn : n ≤ Scheduler.Loop.NCPU) : Excl prog n := by
  intro s hr i j hij sa ld hinsj ins e hins hsv
  obtain ⟨hp, -, rfl⟩ := switch_where hinsj
  exact save_apart hn hr i j hij hins hsv (by rw [hp]; decide)

/-! ## The theorems under TSO -/

section tso
variable {F : SysF n}

/-- Every state the machine reaches has an SC-reachable drained view. -/
theorem loop_tso (hn : n ≤ Scheduler.Loop.NCPU) (h : ReachF prog (initF n) F) :
    Reach prog (init n) F.view :=
  switch_view windows (stable hn) h

/-- A CPU outside the windows has nothing pending. -/
theorem loop_buffers_tso (hn : n ≤ Scheduler.Loop.NCPU) (h : ReachF prog (initF n) F) (j : Fin n)
    (hj : Wb (F.cpu j).pc = false) : F.buf j = [] :=
  switch_tso_empty windows (stable hn) h j (by simp [hj])

/-- Memory and the context table, with the buffers as they are, are
those of an SC-reachable state in which every CPU with nothing pending
is as it is here. -/
theorem loop_mem_tso (hn : n ≤ Scheduler.Loop.NCPU) (h : ReachF prog (initF n) F) :
    ∃ s : Sys n, Reach prog (init n) s ∧ s.g = F.g ∧ s.ctx = F.ctx ∧
      ∀ j, F.buf j = [] → s.cpu j = F.cpu j :=
  switch_tso_mem windows (stable hn) h

/-- A CPU at the switch is not about to resume a thread whose save is
still in another CPU's buffer. -/
theorem resume_saved (hn : n ≤ Scheduler.Loop.NCPU) (h : ReachF prog (initF n) F) (i j : Fin n)
    (hij : i ≠ j) (hp : (F.cpu j).pc = 231) (cx : Ctxt) :
    Ent.sv ((F.cpu j).l "next") cx ∉ F.buf i := by
  have hins : prog[(F.cpu j).pc]? = some (Instr.switch (.var "cur") (.var "next")) := by
    rw [hp]; exact entry_is.1
  exact no_stale_load windows (stable hn) (excl hn) h i j hij hins cx

/-- Where a CPU that will save thread `τ` stands: on the way to the
switch with `τ` its `cur`, or at the instruction that prepares `τ`. -/
def saving (τ : Nat) (s : Sys n) (k : Fin n) : Prop :=
  (csB (s.cpu k).pc = true ∧ (s.cpu k).l "cur" = τ) ∨ ((s.cpu k).pc = 28 ∧ (s.cpu k).l "t" = τ)

/-- The block across the switch. While a thread's save is in a store
buffer, memory itself, with the buffers as they are, holds RUNNING for
it (a switch's save) or WAKING (a prepared context's). So the store
that publishes a blocker, BLOCKED at pc 289, is behind its save in the
buffer, and a waker's compare-and-swap, which needs BLOCKED in memory,
succeeds only once the context it makes runnable is in the table. -/
theorem pending_running (hn : n ≤ Scheduler.Loop.NCPU) (h : ReachF prog (initF n) F) (i : Fin n)
    {τ : Nat} {cx : Ctxt} (hm : Ent.sv τ cx ∈ F.buf i) :
    F.g "state" τ = RUNNING ∨ F.g "state" τ = WAKING := by
  obtain ⟨s, hr, hg, -, hq⟩ := pending_save (Q := saving τ) windows (stable hn)
    (by
      intro s hr k v ins hins hW hdr hq
      by_cases hsw : ∃ a b, ins = Instr.switch a b
      · obtain ⟨a, b, rfl⟩ := hsw
        have hpc := switch_pc hn hr k v hins
        rcases hq with ⟨hc, -⟩ | ⟨hc, -⟩
        · rw [hpc] at hc; exact absurd hc (by decide)
        · rw [hpc] at hc; cases hc
      · have hs : ∀ a b, ins ≠ Instr.switch a b := fun a b hh => hsw ⟨a, b, hh⟩
        have hmem := step_pc_mem s k v hins hs
        rcases hq with ⟨hc, hcur⟩ | ⟨hc, -⟩
        · obtain ⟨hpc, -, hdef⟩ := into_cs hins hW hdr hs hmem hc
          exact Or.inl ⟨hpc, by rw [← hcur, step_keeps_local prog s k v hins hs hdef]⟩
        · rw [hc] at hmem
          exact absurd hmem (into_28 hins hW hdr hs))
    h i hm
    (by
      intro s _ ins e hins hsv he
      cases ins with
      | switch sa ld =>
        obtain ⟨hp, rfl, -⟩ := switch_where hins
        cases hsv
        exact Or.inl ⟨by rw [hp]; decide, he⟩
      | ctxinit t p =>
        obtain ⟨hp, rfl⟩ := ctxinit_where hins
        cases hsv
        exact Or.inr ⟨hp, he⟩
      | _ => simp [saves?] at hsv)
  rw [← hg]
  obtain ⟨a3, ha3, he3⟩ := refines hr
  obtain ⟨a, ha, he, -, Q, L, -, -, hS, -, -⟩ := Whole3.rel_reach hn ha3
  have hI := (Scheduler.Loop.bound_reach hn ha).1
  have hci := hI.cpu i
  have hst : a3.g "state" = s.g "state" := word_eq he3 "state" (by decide)
  rcases hq with ⟨hc, hcur⟩ | ⟨hc, ht⟩
  · left
    simp only [csB, decide_eq_true_eq] at hc
    have hc3 : (177 ≤ (a3.cpu i).pc ∧ (a3.cpu i).pc ≤ 181) ∨ (a3.cpu i).pc = 184 ∨
        (186 ≤ (a3.cpu i).pc ∧ (a3.cpu i).pc ≤ 192) := by
      rw [pc_eq he3 i]; exact (phi_t _).2.1 hc
    have hpa : 41 ≤ (a.cpu i).pc ∧ (a.cpu i).pc ≤ 90 := by
      rw [he.pc i]; exact (Whole3.phi_tso _ (by omega)).2.1 hc3
    have hns : ¬ Whole3.inScan (a3.cpu i).pc := by unfold Whole3.inScan; omega
    have hrun : Scheduler.Loop.run (a.cpu i) = τ := by
      rw [← hci.curLocal (by omega), he.locOut i hns (by decide),
        local_eq he3 i "cur" (by decide)]
      exact hcur
    rw [← hrun, ← hst]
    exact Whole3.state_of_abs hS (hci.runState (by omega)) (by decide)
  · right
    have hc3 : (a3.cpu i).pc = 28 := by rw [pc_eq he3 i]; exact (phi_t _).2.2.1 hc
    have hpa : (a.cpu i).pc = 28 := by rw [he.pc i, hc3]; rfl
    have hns : ¬ Whole3.inScan (a3.cpu i).pc := by unfold Whole3.inScan; omega
    have hta : (a.cpu i).l "t" = τ := by
      rw [he.locOut i hns (by decide), local_eq he3 i "t" (by decide)]; exact ht
    rw [← hst]
    exact Whole3.state_of_abs hS (hI.crS i τ ⟨hta, Or.inr ⟨by omega, by omega⟩⟩) (by decide)

/-- A thread that memory shows BLOCKED has no save pending anywhere:
its context is in the table. -/
theorem blocked_saved (hn : n ≤ Scheduler.Loop.NCPU) (h : ReachF prog (initF n) F) {τ : Nat}
    (hb : F.g "state" τ = BLOCKED) (i : Fin n) (cx : Ctxt) : Ent.sv τ cx ∉ F.buf i := by
  intro hm
  rcases pending_running hn h i hm with h1 | h1 <;> rw [hb] at h1 <;>
    simp [BLOCKED, RUNNING, WAKING] at h1

/-- A thread whose context is on a CPU (past init) is RUNNING. -/
theorem context_running_tso (hn : n ≤ Scheduler.Loop.NCPU) (h : ReachF prog (initF n) F)
    (k : Fin n) (hpc : 4 ≤ (F.cpu k).pc) : F.view.g "state" (runQ (F.cpu k)) = RUNNING :=
  context_running hn (loop_tso hn h) k hpc

/-- A worker has at most one owner. -/
theorem owner_unique_tso (hn : n ≤ Scheduler.Loop.NCPU) (h : ReachF prog (initF n) F)
    (k k' : Fin n) (τ : Nat) (hw : Scheduler.Loop.isWorker τ) (h1 : ownsQ F.view.g (F.cpu k) τ)
    (h2 : ownsQ F.view.g (F.cpu k') τ) : k = k' :=
  owner_unique hn (loop_tso hn h) k k' τ hw h1 h2

/-- A CPU whose `current` names a thread has that thread RUNNING. -/
theorem current_running_tso (hn : n ≤ Scheduler.Loop.NCPU) (h : ReachF prog (initF n) F)
    (k : Fin n) (hne : F.view.g "current" k.val ≠ 0) :
    F.view.g "state" (F.view.g "current" k.val) = RUNNING :=
  current_running hn (loop_tso hn h) k hne

/-- Preemption is off (count exactly 1) at the switch. -/
theorem preempt_one_at_switch_tso (hn : n ≤ Scheduler.Loop.NCPU) (h : ReachF prog (initF n) F)
    (k : Fin n) (hpc : (F.cpu k).pc = 231) : F.view.g "pcount" k.val = 1 :=
  preempt_one_at_switch hn (loop_tso hn h) k hpc

/-- A CPU's idle thread is RUNNING, on no FIFO and on no wake list. -/
theorem idle_honest_tso (hn : n ≤ Scheduler.Loop.NCPU) (h : ReachF prog (initF n) F) (k : Fin n)
    (hpc : 6 ≤ (F.cpu k).pc) :
    F.view.g "state" (k.val + 1) = RUNNING ∧
    (∀ i M, Chain (Nx F.view.g) (F.view.g "qhead" i) M → k.val + 1 ∉ M) ∧
    (∀ d M, Chain (WSucc F.view) (F.view.g "whead" d) M → k.val + 1 ∉ M) :=
  idle_honest hn (loop_tso hn h) k hpc

/-- A RUNNABLE worker is on a FIFO, or popped by a pick about to claim
it. -/
theorem runnable_queued_tso (hn : n ≤ Scheduler.Loop.NCPU) (h : ReachF prog (initF n) F) (τ : Nat)
    (hw : Scheduler.Loop.isWorker τ) (hs : F.view.g "state" τ = RUNNABLE) :
    (∃ i M, Chain (Nx F.view.g) (F.view.g "qhead" i) M ∧ τ ∈ M) ∨ ∃ k, popped (F.cpu k) τ :=
  runnable_queued hn (loop_tso hn h) τ hw hs

/-- A thread on a FIFO is a worker, and RUNNABLE unless its enqueue
has linked it and not yet stored its state. -/
theorem queued_runnable_tso (hn : n ≤ Scheduler.Loop.NCPU) (h : ReachF prog (initF n) F)
    (i τ : Nat) (M : List Nat) (hc : Chain (Nx F.view.g) (F.view.g "qhead" i) M) (hm : τ ∈ M) :
    Scheduler.Loop.isWorker τ ∧ (F.view.g "state" τ = RUNNABLE ∨ ∃ k, linked (F.cpu k) τ) :=
  queued_runnable hn (loop_tso hn h) i τ M hc hm

/-- A WAKING worker is held by the CPU that won its compare-and-swap,
or is on a wake list or a drainer's chain. -/
theorem waking_held_tso (hn : n ≤ Scheduler.Loop.NCPU) (h : ReachF prog (initF n) F) (τ : Nat)
    (hw : Scheduler.Loop.isWorker τ) (hs : F.view.g "state" τ = WAKING) :
    (∃ k, wakingQ (F.cpu k) τ) ∨
    (∃ d M, Chain (WSucc F.view) (F.view.g "whead" d) M ∧ τ ∈ M) ∨
    (∃ k M, Chain (WSucc F.view) (droot (F.cpu k)) M ∧ τ ∈ M) :=
  waking_held hn (loop_tso hn h) τ hw hs

/-- A thread on a wake list or a drainer's chain is a WAKING worker. -/
theorem listed_waking_tso (hn : n ≤ Scheduler.Loop.NCPU) (h : ReachF prog (initF n) F) (τ : Nat)
    (hl : (∃ d M, Chain (WSucc F.view) (F.view.g "whead" d) M ∧ τ ∈ M) ∨
          (∃ k M, Chain (WSucc F.view) (droot (F.cpu k)) M ∧ τ ∈ M)) :
    Scheduler.Loop.isWorker τ ∧ F.view.g "state" τ = WAKING :=
  listed_waking hn (loop_tso hn h) τ hl

/-- No thread is on a FIFO twice, within one or across two. -/
theorem queues_separate_tso (hn : n ≤ Scheduler.Loop.NCPU) (h : ReachF prog (initF n) F)
    (i i' : Nat) (M M' : List Nat) (hc : Chain (Nx F.view.g) (F.view.g "qhead" i) M)
    (hc' : Chain (Nx F.view.g) (F.view.g "qhead" i') M') :
    M.Nodup ∧ ∀ τ, τ ∈ M → τ ∈ M' → i = i' :=
  queues_separate hn (loop_tso hn h) i i' M M' hc hc'

/-- No thread is on a wake list twice, on two lists, or on a list and
a drainer's chain. -/
theorem lists_separate_tso (hn : n ≤ Scheduler.Loop.NCPU) (h : ReachF prog (initF n) F)
    (d d' : Nat) (k : Fin n) (M M' D : List Nat)
    (hc : Chain (WSucc F.view) (F.view.g "whead" d) M)
    (hc' : Chain (WSucc F.view) (F.view.g "whead" d') M')
    (hD : Chain (WSucc F.view) (droot (F.cpu k)) D) :
    M.Nodup ∧ (∀ τ, τ ∈ M → τ ∈ M' → d = d') ∧ ∀ τ, τ ∈ M → τ ∉ D :=
  lists_separate hn (loop_tso hn h) d d' k M M' D hc hc' hD

/-- Two CPUs inside the lock section of one queue are one CPU. -/
theorem lock_exclusive_tso (hn : n ≤ Scheduler.Loop.NCPU) (h : ReachF prog (initF n) F)
    (k k' : Fin n) (hk : inSec (F.cpu k).pc) (hk' : inSec (F.cpu k').pc)
    (hq : lq (F.cpu k) = lq (F.cpu k')) : k = k' :=
  lock_exclusive (loop_tso hn h) k k' hk hk' hq

end tso

/-- info: 'Scheduler.Whole4.loop_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms loop_tso

/-- info: 'Scheduler.Whole4.resume_saved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms resume_saved

/-- info: 'Scheduler.Whole4.pending_running' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pending_running

/-- info: 'Scheduler.Whole4.owner_unique_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms owner_unique_tso

end Scheduler.Whole4
