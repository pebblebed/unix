-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Switch
import scheduler.loop_tso2
import arch.x86_64.hal.fpu_loop

/-!
# arch/x86_64/hal/fpu_loop_tso.lean

The FPU switch composed with the loop's switch (hal/fpu_loop.lean),
under x86-TSO with a switch's save in the store buffer
(model/Switch.lean): scheduler/loop_tso2.lean's argument, of the
program that has hal/fpu.c's statements in it, with the five
floating-point words added to what a CPU may load before its buffer
drains. PLAN.md, "Memory model", item 12, and row S4.

## What changes

The work's stores are plain: the registers and the owner (the CPU's
own, like its control block), and the area, the mark and the ghost of
the running thread. They wait in the buffer until the next
read-modify-write, which is `schedule`'s (the drain's exchange): the
work stands inside the window that runs from `sched_finish`'s last
stores to it (`Wb` is loop_tso2.lean's through `phi`). Its plain
loads, of the area and the mark, need those two words stable: written
by no other CPU while this one may be lagging.

That window can begin in another thread. `ctx_switch` drains nothing
and `sched_finish`, switched to from the idle thread, makes only plain
stores: so the stores of the thread switched from, the save, the
finish and the resumed thread's return to ring 3 can all be pending at
once, and in the lagging SC state the CPU is still the thread before
the switch, before its first pending store. So the stable set (`Stab`)
names the area and the mark of the thread the CPU runs (`runC`,
scheduler/whole2_thm.lean's `runQ`) from wherever such a window can
begin (`selfB`), and, on the way to the switch (`csB`), those of the
thread it has claimed and will resume (`next`): going back over the
switch, the first becomes the second (`run_next`, `next_slot`).
Nobody else writes them: a write to an area or a mark is the work's,
of the writer's running thread (`write_area`), a thread runs on one
CPU (`run_uniq`), and the thread one CPU runs is not the one another
has claimed (`run_ne_next`); both are scheduler/loop.lean's `ownU`
and `idleHome`.

The rest is loop_tso2.lean's, of this program: the per-instruction
table (`prog_check`, by `decide +kernel`, with the checks that a
window's instruction stepping into `selfB` is in it and keeps `self`,
bar the read of `current` and a fresh context's naming of itself, each
argued), `windows`, `me_id`, `resume_pc`, `save_apart` and the queue
clauses read of the state beneath through hal/fpu_loop.lean's
simulation.

## The theorems

For every state `F` of model/Switch.lean's machine on `prog`:

* `fpu_loop_tso`: the drained view is SC-reachable, so hal/
  fpu_loop.lean's theorems hold of it: `user_registers_loop_tso`,
  `area_is_state_loop_tso`, `skip_sound_loop_tso`.
* `off_cpu_saved_tso`: in memory itself, with the buffers as they
  are, the area of a thread that memory shows not RUNNING is its
  state. A CPU claims a thread by a compare-and-swap that finds it
  RUNNABLE in memory; what it then loads was saved, and the save had
  left the saver's buffer.
* `resume_saved`, `pending_running`, `blocked_saved`: loop_tso2.lean's
  three about a context's save, of this program.
* `buffers_tso`, `mem_tso`: a CPU outside the windows has nothing
  pending; memory is an SC-reachable state's.

hal/fpu_loop_sim.py checks `Stab`'s clauses about the five words on
executions (no CPU at a write of an area or a mark that another may
load in its window; the loads are of words in the set).

## What is assumed

As model/Switch.lean and arch/x86_64/INVARIANTS.md ("Memory model")
have it: stores wait in a per-CPU buffer in order, a load sees its
own CPU's buffer, locked instructions drain it. The registers are
modelled as a word a CPU stores to and loads from; that they are not
memory only makes the model's buffer for them a delay the hardware
does not have.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 2000

namespace Arch.FpuLoop
open Model Model.Switch Scheduler.Fifo
open Scheduler.Whole2 (isSw isSw_false crIdx)
open Threads (BLOCKED RUNNING RUNNABLE WAKING)

variable {n : Nat}

/-! ## The windows and the per-instruction check -/

/-- The windows: scheduler/loop_tso2.lean's, with the work inside the
one that runs from `sched_finish`'s last stores to the drain's
exchange. -/
def Wb (pc : Nat) : Bool := Scheduler.Whole2.Wb (phi pc)
/-- Inside an enqueue's stores. -/
def insB (pc : Nat) : Bool := Scheduler.Whole2.insB (phi pc)
/-- In a window, with the switch ahead and nothing that drains before
it. -/
def csB (pc : Nat) : Bool := Scheduler.Whole2.csB (phi pc)
/-- Where `me` is the CPU's index. -/
def meB (pc : Nat) : Bool := Scheduler.Whole2.meB (phi pc)

/-- The thread whose context a CPU runs (scheduler/whole2_thm.lean's
`runQ`, at this program's pcs): a fresh context knows its thread as
the creator's `t` until it names itself. -/
def runC (c : Cpu) : Nat :=
  if (c.pc = 213 ∨ c.pc = 214) ∧ c.l "fresh" = 1 then c.l "t" else c.l "self"

/-- Where a CPU may plainly load its running thread's area and mark
before its buffer drains: wherever a window that reaches the work can
begin. From the boot context's first store; and from the decision to
switch or to keep on, across the switch and `sched_finish`, to the
loop's head: the switch drains nothing, so the window that holds the
resumed thread's work may have begun in the thread switched from. -/
def selfB (pc : Nat) : Bool := decide ((3 ≤ pc ∧ pc ≤ 36) ∨ 197 ≤ pc)

/-- The work, to its last instruction. -/
def workB (pc : Nat) : Bool := decide (7 ≤ pc ∧ pc ≤ 36)

/-- The words of a CPU's own: its control block, its registers and
their owner. -/
def percpu (w : String) : Bool := Scheduler.Whole2.percpu w || w == "reg" || w == "owner"

/-- A reference to this CPU's slot of a per-CPU word. -/
def ownRef (pc : Nat) (r : Ref) : Bool :=
  r.idx == some .cpu || (r.idx == some (.var "me") && meB pc)

/-- A plain load in a window is of the CPU's own words, an insert's of
its FIFO's head or tail, or the work's of its thread's area or mark. -/
def chkLoad (pc : Nat) : Instr → Bool
  | .load _ r => !Wb pc || (percpu r.name && ownRef pc r) ||
      (insB pc && (r == Ref.at "qhead" (.var "ei") || r == Ref.at "qtail" (.var "ei"))) ||
      (workB pc && (r == Ref.at "area" (.var "self") || r == Ref.at "fcpu" (.var "self")))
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
      (insB pc && r.idx == some (.var "ei")) || (pc == 169 && r.idx == some (.var "pi"))
  | none => true

/-- A write to an area or a mark is the work's, of `self`. -/
def chkArea (pc : Nat) (ins : Instr) : Bool :=
  match ins.wref? with
  | some r => !(r.name == "area" || r.name == "fcpu") ||
      (workB pc && r.idx == some (.var "self"))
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
def chk58 (pc : Nat) (ins : Instr) : Bool :=
  !Wb pc || ins.drains || isSw ins || !((ins.nextPcs pc).any (· == 58))

/-- The one switch is at 212, from `cur` to `next`, and the one
prepared context at 58, of `t`. -/
def chkCtx (pc : Nat) : Instr → Bool
  | .switch a b => pc == 212 && a == .var "cur" && b == .var "next"
  | .ctxinit t _ => pc == 58 && t == .var "t"
  | _ => true

/-- One that can step into `selfB` is in it, and keeps `self`, or is
the read of `current` at 7 or the fresh context's naming of itself at
214. -/
def chkSelf (pc : Nat) (ins : Instr) : Bool :=
  !Wb pc || ins.drains || isSw ins || !((ins.nextPcs pc).any selfB) ||
    (selfB pc && (ins.def? != some "self" || pc == 7 || pc == 214))

/-- Only the switch lands at 213, and only 213 steps to 214. -/
def chkLand (pc : Nat) (ins : Instr) : Bool :=
  isSw ins || pc == 213 || !((ins.nextPcs pc).any (fun q => q == 213 || q == 214))

/-- The per-instruction facts. -/
def insCheck (pc : Nat) (ins : Instr) : Bool :=
  chkLoad pc ins && chkPercpu pc ins && chkQueue pc ins && chkArea pc ins && chkIns pc ins &&
  chkCs pc ins && chk58 pc ins && chkCtx pc ins && chkSelf pc ins && chkLand pc ins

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
    chkLoad pc ins = true ∧ chkPercpu pc ins = true ∧ chkQueue pc ins = true ∧
    chkArea pc ins = true ∧ chkIns pc ins = true ∧ chkCs pc ins = true ∧
    chk58 pc ins = true ∧ chkCtx pc ins = true ∧ chkSelf pc ins = true ∧
    chkLand pc ins = true := by
  rw [prog_eq] at hins
  have hlt : pc < progL.length := (List.getElem?_eq_some_iff.1 hins).1
  have := List.all_eq_true.1 prog_check pc (List.mem_range.2 hlt)
  simp only [hins, insCheck, Bool.and_eq_true] at this
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := this
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

/-- The one switch: at 212, from `cur` to `next`. -/
theorem switch_where {pc : Nat} {a b : Expr} (hins : prog[pc]? = some (Instr.switch a b)) :
    pc = 212 ∧ a = .var "cur" ∧ b = .var "next" := by
  have h := (key pc _ hins).2.2.2.2.2.2.2.1
  simp only [chkCtx, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- The one prepared context: at 58, of `t`. -/
theorem ctxinit_where {pc : Nat} {t : Expr} {p : Nat} (hins : prog[pc]? = some (Instr.ctxinit t p)) :
    pc = 58 ∧ t = .var "t" := by
  have h := (key pc _ hins).2.2.2.2.2.2.2.1
  simp only [chkCtx, Bool.and_eq_true, beq_iff_eq] at h
  exact h

/-- A plain load in a window. -/
theorem load_where {pc : Nat} {x : String} {r : Ref} (hins : prog[pc]? = some (Instr.load x r))
    (hW : Wb pc = true) :
    (percpu r.name = true ∧ ownRef pc r = true) ∨
    (insB pc = true ∧ (r.name = "qhead" ∨ r.name = "qtail") ∧ r.idx = some (.var "ei")) ∨
    (workB pc = true ∧ (r.name = "area" ∨ r.name = "fcpu") ∧ r.idx = some (.var "self")) := by
  have h := (key pc _ hins).1
  simp only [chkLoad, hW, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq] at h
  rcases h with (h | ⟨hi, rfl | rfl⟩) | ⟨hs, rfl | rfl⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨hi, Or.inl rfl, rfl⟩)
  · exact Or.inr (Or.inl ⟨hi, Or.inr rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨hs, Or.inl rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨hs, Or.inr rfl, rfl⟩)

/-- A write to a per-CPU word is to the writer's own slot. -/
theorem write_percpu {pc : Nat} {ins : Instr} {r : Ref} (hins : prog[pc]? = some ins)
    (hrf : ins.wref? = some r) (hn : percpu r.name = true) : ownRef pc r = true := by
  have h := (key pc ins hins).2.1
  simp only [chkPercpu, hrf, hn, Bool.not_true, Bool.false_or] at h
  exact h

/-- A write to a head or a tail: an insert's at `ei`, or the pop's at
`pi`. -/
theorem write_queue {pc : Nat} {ins : Instr} {r : Ref} (hins : prog[pc]? = some ins)
    (hrf : ins.wref? = some r) (hn : r.name = "qhead" ∨ r.name = "qtail") :
    (insB pc = true ∧ r.idx = some (.var "ei")) ∨ (pc = 169 ∧ r.idx = some (.var "pi")) := by
  have h := (key pc ins hins).2.2.1
  have hq : (r.name == "qhead" || r.name == "qtail") = true := by
    rcases hn with hn | hn <;> simp [hn]
  simp only [chkQueue, hrf, hq, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq] at h
  exact h

/-- A write to an area or a mark: the work's, of `self`. -/
theorem write_area {pc : Nat} {ins : Instr} {r : Ref} (hins : prog[pc]? = some ins)
    (hrf : ins.wref? = some r) (hn : r.name = "area" ∨ r.name = "fcpu") :
    workB pc = true ∧ r.idx = some (.var "self") := by
  have h := (key pc ins hins).2.2.2.1
  have hq : (r.name == "area" || r.name == "fcpu") = true := by
    rcases hn with hn | hn <;> simp [hn]
  simp only [chkArea, hrf, hq, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at h
  exact h

/-- A non-draining instruction of a window whose step lands in an
insert's stores is in them, and keeps `ei`. -/
theorem into_ins {pc pc' : Nat} {ins : Instr} (hins : prog[pc]? = some ins) (hW : Wb pc = true)
    (hdr : ins.drains = false) (hns : ∀ a b, ins ≠ Instr.switch a b)
    (hmem : pc' ∈ ins.nextPcs pc) (hin : insB pc' = true) :
    insB pc = true ∧ ins.def? ≠ some "ei" := by
  have h := (key pc ins hins).2.2.2.2.1
  have hany : (ins.nextPcs pc).any insB = true := List.any_eq_true.2 ⟨pc', hmem, hin⟩
  simp only [chkIns, hW, hdr, isSw_false hns, hany, Bool.not_true, Bool.false_or,
    Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  exact h

/-- One whose step lands on the way to the switch is on the way, and
keeps `next` and `cur`. -/
theorem into_cs {pc pc' : Nat} {ins : Instr} (hins : prog[pc]? = some ins) (hW : Wb pc = true)
    (hdr : ins.drains = false) (hns : ∀ a b, ins ≠ Instr.switch a b)
    (hmem : pc' ∈ ins.nextPcs pc) (hin : csB pc' = true) :
    csB pc = true ∧ ins.def? ≠ some "next" ∧ ins.def? ≠ some "cur" := by
  have h := (key pc ins hins).2.2.2.2.2.1
  have hany : (ins.nextPcs pc).any csB = true := List.any_eq_true.2 ⟨pc', hmem, hin⟩
  simp only [chkCs, hW, hdr, isSw_false hns, hany, Bool.not_true, Bool.false_or,
    Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- None steps to the prepared context's instruction. -/
theorem into_58 {pc : Nat} {ins : Instr} (hins : prog[pc]? = some ins) (hW : Wb pc = true)
    (hdr : ins.drains = false) (hns : ∀ a b, ins ≠ Instr.switch a b) : 58 ∉ ins.nextPcs pc := by
  have h := (key pc ins hins).2.2.2.2.2.2.1
  intro hm
  have hany : (ins.nextPcs pc).any (· == 58) = true := List.any_eq_true.2 ⟨58, hm, by simp⟩
  simp [chk58, hW, hdr, isSw_false hns, hany] at h

/-- One whose step lands in `selfB` is in it, and keeps `self` or is
one of the two that set it to what it is. -/
theorem into_self {pc pc' : Nat} {ins : Instr} (hins : prog[pc]? = some ins) (hW : Wb pc = true)
    (hdr : ins.drains = false) (hns : ∀ a b, ins ≠ Instr.switch a b)
    (hmem : pc' ∈ ins.nextPcs pc) (hin : selfB pc' = true) :
    selfB pc = true ∧ (ins.def? ≠ some "self" ∨ pc = 7 ∨ pc = 214) := by
  have h := (key pc ins hins).2.2.2.2.2.2.2.2.1
  have hany : (ins.nextPcs pc).any selfB = true := List.any_eq_true.2 ⟨pc', hmem, hin⟩
  simp only [chkSelf, hW, hdr, isSw_false hns, hany, Bool.not_true, Bool.false_or,
    Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
  exact ⟨h.1, by rcases h.2 with (h | h) | h <;> simp [h]⟩

/-- Where a step that is no switch and not from 213 lands. -/
theorem land {pc pc' : Nat} {ins : Instr} (hins : prog[pc]? = some ins)
    (hns : ∀ a b, ins ≠ Instr.switch a b) (hp : pc ≠ 213) (hmem : pc' ∈ ins.nextPcs pc) :
    pc' ≠ 213 ∧ pc' ≠ 214 := by
  have h := (key pc ins hins).2.2.2.2.2.2.2.2.2
  simp only [chkLand, isSw_false hns, Bool.false_or, Bool.or_eq_true, beq_iff_eq, hp, false_or,
    Bool.not_eq_true', List.any_eq_false, Bool.or_eq_true, beq_iff_eq, not_or] at h
  exact h pc' hmem

/-! ## What the SC invariants give -/

theorem phi_low {p : Nat} (h : p ≤ 7) : phi p = p := by
  unfold phi; split
  · rfl
  · omega

theorem phi_high {p : Nat} (h : 38 ≤ p) : phi p = p - 30 := by
  unfold phi; split
  · omega
  · split
    · omega
    · rfl

theorem phi_eq_183 {p : Nat} (h : phi p = 183) : p = 213 := by
  unfold phi at h; split at h
  · omega
  · split at h <;> omega

/-- Where the loop's own program, scheduler/loop.lean's, is when this
one is past the boot context's first instructions. -/
theorem w2phi_ge {q : Nat} (h : 3 ≤ q) : 2 ≤ Scheduler.Whole2.phi q := by
  by_cases h4 : 4 ≤ q
  · by_cases hlt : q < 239
    · have := (Scheduler.Whole2.phi_roles _ hlt).2.2.2.2.2.1 h4; omega
    · rw [Scheduler.Whole2.phi_big (by omega)]; omega
  · have : q = 3 := by omega
    subst this; decide

section sc
variable {c : Sys n}

/-- The two states beneath a reachable one: scheduler/whole2.lean's
and scheduler/loop.lean's, with the latter's invariant. -/
theorem loop_of (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) c) :
    ∃ a b : Sys n, Reach Scheduler.Whole2.prog (init n) a ∧ rm.absS c = rm.projS a ∧
      Scheduler.Whole2.E a b ∧ Scheduler.Loop.Inv b := by
  obtain ⟨a, ha, he⟩ := rel_reach hn h
  obtain ⟨b, hb, hE, -⟩ := Scheduler.Whole2.rel_reach hn ha
  exact ⟨a, b, ha, he, hE, (Scheduler.Loop.bound_reach hn hb).1⟩

theorem cpu_id (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) c) (k : Fin n) :
    (c.cpu k).id = k.val := (sched hn h).ids k

/-- `me` is the CPU's index wherever the program uses it. -/
theorem me_id (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) c) (k : Fin n)
    (hp : meB (c.cpu k).pc = true) : (c.cpu k).l "me" = (c.cpu k).id := by
  obtain ⟨a, ha, he⟩ := rel_reach hn h
  have := Scheduler.Whole2.me_id hn ha k (by rw [rel_pc rm he k]; exact hp)
  rwa [rel_local rm he k (by decide), rel_id rm he k] at this

/-- A reference to the CPU's own slot evaluates to its number. -/
theorem ownRef_eval (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) c) (k : Fin n)
    {r : Ref} (hr : ownRef (c.cpu k).pc r = true) : r.eval (c.cpu k) = k.val := by
  simp only [ownRef, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hr
  unfold Ref.eval
  rcases hr with hr | ⟨hr, hm⟩
  · rw [hr]; exact cpu_id hn h k
  · rw [hr]
    show (c.cpu k).l "me" = k.val
    rw [me_id hn h k hm, cpu_id hn h k]

/-- Every context a switch resumes is at the loop's entry. -/
theorem resume_pc (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) c) (k : Fin n)
    (hp : (c.cpu k).pc = 212) : (c.ctx ((c.cpu k).l "next")).pc = 213 := by
  obtain ⟨a, ha, he⟩ := rel_reach hn h
  have hpa : (a.cpu k).pc = 182 := by
    rw [rel_pc rm he k]; show phi (c.cpu k).pc = 182; rw [hp]; decide
  have h1 := Scheduler.Whole2.resume_pc hn ha k hpa
  rw [rel_local rm he k (by decide)] at h1
  have h2 : phi (c.ctx ((c.cpu k).l "next")).pc = (a.ctx ((c.cpu k).l "next")).pc :=
    congrArg Ctxt.pc (rel_ctx rm he _)
  exact phi_eq_183 (h2.trans h1)

/-- Where a switch lands. -/
theorem switch_pc (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) c) (k : Fin n)
    (v : Nat) {sa ld : Expr} (hins : prog[(c.cpu k).pc]? = some (Instr.switch sa ld)) :
    ((step prog c k v).cpu k).pc = 213 := by
  obtain ⟨hp, rfl, rfl⟩ := switch_where hins
  rw [step_switch c k v hins]
  simp only [upd_same, swTo, upd_apply, Expr.eval]
  split
  · rw [hp]
  · exact resume_pc hn h k hp

/-- The thread a CPU saves or prepares is not the one another is on
its way to resume (scheduler/loop_tso2.lean's `save_apart`, of the
state beneath). -/
theorem save_apart (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) c) (i j : Fin n)
    (hij : i ≠ j) {ins : Instr} {e : Expr} (hins : prog[(c.cpu i).pc]? = some ins)
    (hsv : saves? ins = some e) (hj : csB (c.cpu j).pc = true) :
    e.eval (c.cpu i) ≠ (c.cpu j).l "next" := by
  obtain ⟨a, ha, he⟩ := rel_reach hn h
  have hja : Scheduler.Whole2.csB (a.cpu j).pc = true := by rw [rel_pc rm he j]; exact hj
  have hnx := rel_local rm he j (x := "next") (by decide)
  cases ins with
  | switch sa ld =>
    obtain ⟨hp, rfl, -⟩ := switch_where hins
    cases hsv
    have hA : Scheduler.Whole2.prog[(a.cpu i).pc]? =
        some (Instr.switch (.var "cur") (.var "next")) := by
      rw [rel_pc rm he i]; show Scheduler.Whole2.prog[phi (c.cpu i).pc]? = _
      rw [hp]; exact Scheduler.Whole2.entry_is
    have := Scheduler.Whole2.save_apart hn ha i j hij hA rfl hja
    show (c.cpu i).l "cur" ≠ _
    rw [← rel_local rm he i (x := "cur") (by decide), ← hnx]; exact this
  | ctxinit t p =>
    obtain ⟨hp, rfl⟩ := ctxinit_where hins
    cases hsv
    have hA : Scheduler.Whole2.prog[(a.cpu i).pc]? = some (Instr.ctxinit (.var "t") 183) := by
      rw [rel_pc rm he i]; show Scheduler.Whole2.prog[phi (c.cpu i).pc]? = _
      rw [hp, Scheduler.Whole2.prog_eq]; rfl
    have := Scheduler.Whole2.save_apart hn ha i j hij hA rfl hja
    show (c.cpu i).l "t" ≠ _
    rw [← rel_local rm he i (x := "t") (by decide), ← hnx]; exact this
  | _ => simp [saves?] at hsv

/-- `runC` is scheduler/whole2_thm.lean's `runQ` of the state beneath. -/
theorem runC_abs {a : Sys n} (he : rm.absS c = rm.projS a) (k : Fin n) :
    Scheduler.Whole2.runQ (a.cpu k) = runC (c.cpu k) := by
  have hpc : ((a.cpu k).pc = 183 ∨ (a.cpu k).pc = 184) ↔
      ((c.cpu k).pc = 213 ∨ (c.cpu k).pc = 214) := by
    rw [rel_pc rm he k]; show (phi _ = 183 ∨ phi _ = 184) ↔ _
    unfold phi; split
    · omega
    · split <;> omega
  unfold Scheduler.Whole2.runQ runC
  simp only [hpc, rel_local rm he k (x := "fresh") (by decide),
    rel_local rm he k (x := "t") (by decide), rel_local rm he k (x := "self") (by decide)]

/-- A thread's context is on one CPU: two CPUs past their first
instructions do not run the same thread. -/
theorem run_uniq (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) c) (i j : Fin n)
    (hi : 3 ≤ (c.cpu i).pc) (hs : runC (c.cpu i) = runC (c.cpu j)) : i = j := by
  obtain ⟨a, b, -, he, hE, hI⟩ := loop_of hn h
  have hrun : ∀ k : Fin n, Scheduler.Loop.run (b.cpu k) = runC (c.cpu k) := fun k =>
    (Scheduler.Whole2.run_eq hE k).trans (runC_abs he k)
  have hpc : ∀ k : Fin n, 3 ≤ (c.cpu k).pc → 2 ≤ (b.cpu k).pc := fun k hk => by
    rw [hE.pc k, rel_pc rm he k]
    refine w2phi_ge ?_
    show 3 ≤ phi (c.cpu k).pc
    unfold phi; split
    · exact hk
    · split <;> omega
  have hr : Scheduler.Loop.run (b.cpu i) = Scheduler.Loop.run (b.cpu j) := by
    rw [hrun i, hrun j]; exact hs
  rcases (hI.cpu i).runKind (hpc i hi) with hid | hw
  · rw [hr, hI.ids i] at hid
    exact (hI.idleHome j i hid).symm
  · exact hI.ownU i j _ hw (Or.inl rfl) (Or.inl hr.symm)

/-- Nor is the thread one CPU runs the thread another has claimed and
is on its way to switch to. -/
theorem run_ne_next (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) c) (i j : Fin n)
    (hij : i ≠ j) (hi : 3 ≤ (c.cpu i).pc) (hj : csB (c.cpu j).pc = true) :
    runC (c.cpu i) ≠ (c.cpu j).l "next" := by
  obtain ⟨a, b, -, he, hE, hI⟩ := loop_of hn h
  have hrun : Scheduler.Loop.run (b.cpu i) = runC (c.cpu i) :=
    (Scheduler.Whole2.run_eq hE i).trans (runC_abs he i)
  have hpi : 2 ≤ (b.cpu i).pc := by
    rw [hE.pc i, rel_pc rm he i]
    refine w2phi_ge ?_
    show 3 ≤ phi (c.cpu i).pc
    unfold phi; split
    · exact hi
    · split <;> omega
  -- CPU j, beneath: between its claim and the switch
  have hja : (167 ≤ (a.cpu j).pc ∧ (a.cpu j).pc ≤ 171) ∨ (a.cpu j).pc = 174 ∨
      (176 ≤ (a.cpu j).pc ∧ (a.cpu j).pc ≤ 182) := by
    have : Scheduler.Whole2.csB (a.cpu j).pc = true := by rw [rel_pc rm he j]; exact hj
    simpa [Scheduler.Whole2.csB] using this
  have hpj : 41 ≤ (b.cpu j).pc ∧ (b.cpu j).pc ≤ 90 := by
    rw [hE.pc j]
    exact (Scheduler.Whole2.phi_roles _ (by omega)).2.2.2.1 (Or.inr ⟨by omega, by omega⟩)
  have hnsj : ¬ Scheduler.Whole2.inScan (a.cpu j).pc := by
    unfold Scheduler.Whole2.inScan; omega
  have hnx : (b.cpu j).l "next" = (c.cpu j).l "next" :=
    (hE.locOut j hnsj (by decide)).trans (rel_local rm he j (by decide))
  have hownj : Scheduler.Loop.owns b.g (b.cpu j) ((b.cpu j).l "next") :=
    Or.inr (Or.inl (Or.inr ⟨rfl, hpj.1, hpj.2⟩))
  intro heq
  rw [← hrun, ← hnx] at heq
  rcases (hI.cpu i).runKind hpi with hri | hw
  · rcases (hI.cpu j).nextKind hpj with h0 | hidle | hwj
    · rw [h0] at heq; rw [heq] at hri; omega
    · rw [hidle, hI.ids j] at heq
      exact hij (hI.idleHome i j heq)
    · rw [← heq, hri, hI.ids i] at hwj
      have := i.isLt
      unfold Scheduler.Loop.isWorker at hwj; omega
  · exact hij (hI.ownU i j _ hw (Or.inl rfl) (heq ▸ hownj))

/-- After the switch, until `sched_finish` has read the slot, the
thread a CPU runs is the `next` its control block records. -/
theorem run_next (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) c) (k : Fin n)
    (hp : 213 ≤ (c.cpu k).pc ∧ (c.cpu k).pc ≤ 220) :
    runC (c.cpu k) = c.g "next" k.val := by
  obtain ⟨a, b, -, he, hE, hI⟩ := loop_of hn h
  have hpa : (a.cpu k).pc = (c.cpu k).pc - 30 := by
    rw [rel_pc rm he k]; exact phi_high (by omega)
  have hpb : 91 ≤ (b.cpu k).pc ∧ (b.cpu k).pc ≤ 117 := by
    rw [hE.pc k]
    have := (Scheduler.Whole2.phi_roles _ (by omega)).2.2.2.2.1
      (show 183 ≤ (a.cpu k).pc ∧ (a.cpu k).pc ≤ 229 ∧ ¬ (225 ≤ (a.cpu k).pc ∧ (a.cpu k).pc ≤ 227)
        from by omega)
    omega
  have := (hI.cpu k).runNext hpb
  rw [(Scheduler.Whole2.run_eq hE k).trans (runC_abs he k), hI.ids k, hE.word (by decide),
    rel_word rm he (by decide)] at this
  exact this

/-- At the switch the slot is the local. -/
theorem next_slot (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) c) (k : Fin n)
    (hp : (c.cpu k).pc = 212) : c.g "next" k.val = (c.cpu k).l "next" := by
  obtain ⟨a, b, -, he, hE, hI⟩ := loop_of hn h
  have hpa : (a.cpu k).pc = 182 := by
    rw [rel_pc rm he k]; show phi (c.cpu k).pc = 182; rw [hp]; decide
  have hpb : (b.cpu k).pc = 90 := by rw [hE.pc k, hpa]; rfl
  have hns : ¬ Scheduler.Whole2.inScan (a.cpu k).pc := by
    unfold Scheduler.Whole2.inScan; omega
  have := (hI.cpu k).nextSlot (by omega)
  rw [hI.ids k, hE.word (by decide), rel_word rm he (by decide), hE.locOut k hns (by decide),
    rel_local rm he k (by decide)] at this
  exact this

/-- A non-draining step inside a window that lands where the running
thread's area is stable does not change which thread that is. -/
theorem runC_step (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) c) (k : Fin n)
    (v : Nat) {ins : Instr} (hins : prog[(c.cpu k).pc]? = some ins)
    (hs : ∀ a b, ins ≠ Instr.switch a b) (hW : Wb (c.cpu k).pc = true)
    (hdr : ins.drains = false) (hsb : selfB ((step prog c k v).cpu k).pc = true) :
    runC ((step prog c k v).cpu k) = runC (c.cpu k) := by
  have hmem := step_pc_mem (prog := prog) c k v hins hs
  obtain ⟨hpc, hdef⟩ := into_self hins hW hdr hs hmem hsb
  by_cases h213 : (c.cpu k).pc = 213
  · -- the test of `fresh`: the slot names the thread on both sides
    have hi : ins = .br (.eq (.var "fresh") (.lit 1)) 217 := by
      have : prog[(c.cpu k).pc]? = some (.br (.eq (.var "fresh") (.lit 1)) 217) := by
        rw [h213, prog_eq]; rfl
      rw [this] at hins; exact (Option.some.inj hins).symm
    subst hi
    have hp' : 213 ≤ ((step prog c k v).cpu k).pc ∧ ((step prog c k v).cpu k).pc ≤ 220 := by
      simp [Instr.nextPcs] at hmem
      omega
    rw [run_next hn (Reach.next k v h) k hp', run_next hn h k (by omega)]
    exact step_g_frame prog c k v hins (fun r hr => by simp [Instr.wref?] at hr)
  by_cases h214 : (c.cpu k).pc = 214
  · have hi : ins = .assign "self" (.var "t") := by
      have : prog[(c.cpu k).pc]? = some (.assign "self" (.var "t")) := by
        rw [h214, prog_eq]; rfl
      rw [this] at hins; exact (Option.some.inj hins).symm
    subst hi
    have hp' : 213 ≤ ((step prog c k v).cpu k).pc ∧ ((step prog c k v).cpu k).pc ≤ 220 := by
      simp [Instr.nextPcs] at hmem
      omega
    rw [run_next hn (Reach.next k v h) k hp', run_next hn h k (by omega)]
    exact step_g_frame prog c k v hins (fun r hr => by simp [Instr.wref?] at hr)
  have hl := land hins hs h213 hmem
  have hr1 : runC ((step prog c k v).cpu k) = ((step prog c k v).cpu k).l "self" := by
    unfold runC; split
    · rename_i hh; exact absurd hh.1 (by have := hl.1; have := hl.2; omega)
    · rfl
  have hr2 : runC (c.cpu k) = (c.cpu k).l "self" := by
    unfold runC; split
    · rename_i hh; exact absurd hh.1 (by omega)
    · rfl
  rw [hr1, hr2]
  rcases hdef with hdef | h7 | h
  · exact step_keeps_local prog c k v hins hs hdef
  · -- the read of `current`: it is `self` already
    have hcur := (sched hn h).cur k (by unfold inWork; omega)
    have hid := cpu_id hn h k
    step_simp h7 prog_eq with [progL]
    simp [hid, hcur]
  · exact absurd h h214

end sc

/-! ## The stable sets -/

/-- What a CPU may plainly load before it drains: its own control
block, registers and owner; inside an insert the head and the tail of
its FIFO; the area and the mark of the thread it runs, wherever a
window that reaches the work can begin; and, on the way to the switch,
those of the thread it has claimed and will resume, since the window
runs on across the switch into that thread's work. -/
def Stab (s : Sys n) (j : Fin n) (w : String) (x : Nat) : Prop :=
  (percpu w = true ∧ x = j.val) ∨
  (insB (s.cpu j).pc = true ∧ (w = "qhead" ∨ w = "qtail") ∧ x = (s.cpu j).l "ei") ∨
  (selfB (s.cpu j).pc = true ∧ (w = "area" ∨ w = "fcpu") ∧ x = runC (s.cpu j)) ∨
  (csB (s.cpu j).pc = true ∧ (w = "area" ∨ w = "fcpu") ∧ x = (s.cpu j).l "next")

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
    rcases load_where hins hW with ⟨hp, ho⟩ | ⟨hin, hw, hidx⟩ | ⟨hwb, hw, hidx⟩
    · exact Or.inl ⟨hp, ownRef_eval hn hr k ho⟩
    · refine Or.inr (Or.inl ⟨hin, hw, ?_⟩)
      unfold Ref.eval; rw [hidx]; rfl
    · simp only [workB, decide_eq_true_eq] at hwb
      refine Or.inr (Or.inr (Or.inl ⟨by simp [selfB]; omega, hw, ?_⟩))
      have : runC (s.cpu k) = (s.cpu k).l "self" := by
        unfold runC; split
        · rename_i hh; exact absurd hh.1 (by omega)
        · rfl
      rw [this]; unfold Ref.eval; rw [hidx]; rfl
  own := by
    intro s hr k v ins hins hW hdr w x hst
    rcases hst with hst | ⟨hin, hw, hx⟩ | ⟨hsb, hw, hx⟩ | ⟨hcs, hw, hx⟩
    · exact Or.inl hst
    · by_cases hsw : ∃ a b, ins = Instr.switch a b
      · obtain ⟨a, b, rfl⟩ := hsw
        rw [switch_pc hn hr k v hins] at hin
        exact absurd hin (by decide)
      · have hs : ∀ a b, ins ≠ Instr.switch a b := fun a b hh => hsw ⟨a, b, hh⟩
        obtain ⟨hpc, hdef⟩ := into_ins hins hW hdr hs (step_pc_mem s k v hins hs) hin
        refine Or.inr (Or.inl ⟨hpc, hw, ?_⟩)
        rw [hx, step_keeps_local prog s k v hins hs hdef]
    · by_cases hsw : ∃ a b, ins = Instr.switch a b
      · -- across the switch: the thread resumed is the `next` it was claimed as
        obtain ⟨a, b, rfl⟩ := hsw
        obtain ⟨hp, -, -⟩ := switch_where hins
        refine Or.inr (Or.inr (Or.inr ⟨by rw [hp]; decide, hw, ?_⟩))
        rw [hx, run_next hn (Reach.next k v hr) k (by rw [switch_pc hn hr k v hins]; omega),
          ← next_slot hn hr k hp]
        exact step_g_frame prog s k v hins (fun r hrf => by simp [Instr.wref?] at hrf)
      · have hs : ∀ a b, ins ≠ Instr.switch a b := fun a b hh => hsw ⟨a, b, hh⟩
        obtain ⟨hpc, -⟩ := into_self hins hW hdr hs (step_pc_mem s k v hins hs) hsb
        refine Or.inr (Or.inr (Or.inl ⟨hpc, hw, ?_⟩))
        rw [hx]; exact runC_step hn hr k v hins hs hW hdr hsb
    · by_cases hsw : ∃ a b, ins = Instr.switch a b
      · obtain ⟨a, b, rfl⟩ := hsw
        rw [switch_pc hn hr k v hins] at hcs
        exact absurd hcs (by decide)
      · have hs : ∀ a b, ins ≠ Instr.switch a b := fun a b hh => hsw ⟨a, b, hh⟩
        obtain ⟨hpc, hdef, -⟩ := into_cs hins hW hdr hs (step_pc_mem s k v hins hs) hcs
        refine Or.inr (Or.inr (Or.inr ⟨hpc, hw, ?_⟩))
        rw [hx, step_keeps_local prog s k v hins hs hdef]
  other := by
    intro s _ k j v hjk w x hst
    unfold Stab at hst ⊢
    rw [step_cpu_ne (prog := prog) s k j v hjk]
    exact hst
  apart := by
    intro s hr i j hij ins r hins hrf hst
    rcases hst with ⟨hp, hx⟩ | ⟨hin, hw, hx⟩ | ⟨hsb, hw, hx⟩ | ⟨hcs, hw, hx⟩
    · -- a per-CPU word: the writer's own slot, and it is not CPU j
      have := ownRef_eval hn hr i (write_percpu hins hrf hp)
      rw [this] at hx
      exact hij (Fin.ext hx)
    · -- a head or a tail: two sections are of two queues
      obtain ⟨a, ha, he⟩ := rel_reach hn hr
      obtain ⟨b, -, -, -, Q, L, hJ, -⟩ := Scheduler.Whole2.rel_reach hn ha
      have hinA : Scheduler.Whole2.insB (a.cpu j).pc = true := by rw [rel_pc rm he j]; exact hin
      simp only [Scheduler.Whole2.insB, decide_eq_true_eq] at hinA
      have hcj : crIdx (a.cpu j) ((a.cpu j).l "ei") := (hJ.cpu j).cr_ei hinA
      rcases write_queue hins hrf hw with ⟨hpi, hidx⟩ | ⟨hpi, hidx⟩
      · have hpiA : Scheduler.Whole2.insB (a.cpu i).pc = true := by
          rw [rel_pc rm he i]; exact hpi
        simp only [Scheduler.Whole2.insB, decide_eq_true_eq] at hpiA
        have hci : crIdx (a.cpu i) ((a.cpu i).l "ei") := (hJ.cpu i).cr_ei hpiA
        have hev : r.eval (s.cpu i) = (s.cpu i).l "ei" := by unfold Ref.eval; rw [hidx]; rfl
        rw [hev, ← rel_local rm he i (x := "ei") (by decide),
          ← rel_local rm he j (x := "ei") (by decide)] at hx
        exact hJ.cr_ne hij hci hcj hx
      · have hpA : (a.cpu i).pc = 139 := by
          rw [rel_pc rm he i]; show phi (s.cpu i).pc = 139; rw [hpi]; decide
        have hci : crIdx (a.cpu i) ((a.cpu i).l "pi") :=
          ((hJ.cpu i).fnd (Or.inr (Or.inr hpA))).cr (by omega)
        have hev : r.eval (s.cpu i) = (s.cpu i).l "pi" := by unfold Ref.eval; rw [hidx]; rfl
        rw [hev, ← rel_local rm he i (x := "pi") (by decide),
          ← rel_local rm he j (x := "ei") (by decide)] at hx
        exact hJ.cr_ne hij hci hcj hx
    · -- an area or a mark: the writer's running thread's, and CPU j runs another
      obtain ⟨hwb, hidx⟩ := write_area hins hrf hw
      simp only [workB, decide_eq_true_eq] at hwb
      have hev : r.eval (s.cpu i) = runC (s.cpu i) := by
        have : runC (s.cpu i) = (s.cpu i).l "self" := by
          unfold runC; split
          · rename_i hh; exact absurd hh.1 (by omega)
          · rfl
        rw [this]; unfold Ref.eval; rw [hidx]; rfl
      rw [hev] at hx
      exact hij (run_uniq hn hr i j (by omega) hx)
    · -- and the thread CPU j has claimed is not the writer's
      obtain ⟨hwb, hidx⟩ := write_area hins hrf hw
      simp only [workB, decide_eq_true_eq] at hwb
      have hev : r.eval (s.cpu i) = runC (s.cpu i) := by
        have : runC (s.cpu i) = (s.cpu i).l "self" := by
          unfold runC; split
          · rename_i hh; exact absurd hh.1 (by omega)
          · rfl
        rw [this]; unfold Ref.eval; rw [hidx]; rfl
      rw [hev] at hx
      exact run_ne_next hn hr i j hij (by omega) hcs hx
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

/-- **Every state the machine reaches has an SC-reachable drained
view**: of the scheduler's words and the floating-point state's
together, with a switch's save in the buffer. -/
theorem fpu_loop_tso (hn : n ≤ Scheduler.Loop.NCPU) (h : ReachF prog (initF n) F) :
    Reach prog (init n) F.view :=
  switch_view windows (stable hn) h

/-- A CPU outside the windows has nothing pending. -/
theorem buffers_tso (hn : n ≤ Scheduler.Loop.NCPU) (h : ReachF prog (initF n) F) (j : Fin n)
    (hj : Wb (F.cpu j).pc = false) : F.buf j = [] :=
  switch_tso_empty windows (stable hn) h j (by simp [hj])

/-- Memory and the context table, with the buffers as they are, are
those of an SC-reachable state in which every CPU with nothing pending
is as it is here. -/
theorem mem_tso (hn : n ≤ Scheduler.Loop.NCPU) (h : ReachF prog (initF n) F) :
    ∃ s : Sys n, Reach prog (init n) s ∧ s.g = F.g ∧ s.ctx = F.ctx ∧
      ∀ j, F.buf j = [] → s.cpu j = F.cpu j :=
  switch_tso_mem windows (stable hn) h

/-- A CPU at the switch is not about to resume a thread whose save is
still in another CPU's buffer. -/
theorem resume_saved (hn : n ≤ Scheduler.Loop.NCPU) (h : ReachF prog (initF n) F) (i j : Fin n)
    (hij : i ≠ j) (hp : (F.cpu j).pc = 212) (cx : Ctxt) :
    Ent.sv ((F.cpu j).l "next") cx ∉ F.buf i := by
  have hins : prog[(F.cpu j).pc]? = some (Instr.switch (.var "cur") (.var "next")) := by
    rw [hp, prog_eq]; rfl
  exact no_stale_load windows (stable hn) (excl hn) h i j hij hins cx

/-- Where a CPU that will save thread `τ` stands: on the way to the
switch with `τ` its `cur`, or at the instruction that prepares `τ`. -/
def saving (τ : Nat) (s : Sys n) (k : Fin n) : Prop :=
  (csB (s.cpu k).pc = true ∧ (s.cpu k).l "cur" = τ) ∨ ((s.cpu k).pc = 58 ∧ (s.cpu k).l "t" = τ)

/-- The block across the switch (scheduler/loop_tso2.lean's, of this
program): while a thread's save is in a store buffer, memory itself
holds RUNNING for it (a switch's save) or WAKING (a prepared
context's). -/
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
          exact absurd hmem (into_58 hins hW hdr hs))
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
  -- the state word is the loop's: read it of the two states beneath
  obtain ⟨a, ha, he⟩ := rel_reach hn hr
  obtain ⟨b, hb, hE, -, Q, L, -, -, hS, -, -⟩ := Scheduler.Whole2.rel_reach hn ha
  have hI := (Scheduler.Loop.bound_reach hn hb).1
  have hci := hI.cpu i
  rw [← rel_word rm he (w := "state") (by decide)]
  rcases hq with ⟨hc, hcur⟩ | ⟨hc, ht⟩
  · left
    have hca : (167 ≤ (a.cpu i).pc ∧ (a.cpu i).pc ≤ 171) ∨ (a.cpu i).pc = 174 ∨
        (176 ≤ (a.cpu i).pc ∧ (a.cpu i).pc ≤ 182) := by
      have : Scheduler.Whole2.csB (a.cpu i).pc = true := by rw [rel_pc rm he i]; exact hc
      simpa [Scheduler.Whole2.csB] using this
    have hpb : 41 ≤ (b.cpu i).pc ∧ (b.cpu i).pc ≤ 90 := by
      rw [hE.pc i]
      exact (Scheduler.Whole2.phi_roles _ (by omega)).2.2.2.1 (Or.inr ⟨by omega, by omega⟩)
    have hns : ¬ Scheduler.Whole2.inScan (a.cpu i).pc := by
      unfold Scheduler.Whole2.inScan; omega
    have hrun : Scheduler.Loop.run (b.cpu i) = τ := by
      rw [← hci.curLocal (by omega), hE.locOut i hns (by decide), rel_local rm he i (by decide)]
      exact hcur
    rw [← hrun]
    exact Scheduler.Whole2.state_of_abs hS (hci.runState (by omega)) (by decide)
  · right
    have hpa : (a.cpu i).pc = 28 := by
      rw [rel_pc rm he i]; show phi (s.cpu i).pc = 28; rw [hc]; decide
    have hpb : (b.cpu i).pc = 28 := by rw [hE.pc i, hpa]; rfl
    have hns : ¬ Scheduler.Whole2.inScan (a.cpu i).pc := by
      unfold Scheduler.Whole2.inScan; omega
    have hta : (b.cpu i).l "t" = τ := by
      rw [hE.locOut i hns (by decide), rel_local rm he i (by decide)]; exact ht
    exact Scheduler.Whole2.state_of_abs hS (hI.crS i τ ⟨hta, Or.inr ⟨by omega, by omega⟩⟩)
      (by decide)

/-- A thread that memory shows BLOCKED has no save pending anywhere:
its context is in the table, and (`off_cpu_saved_tso`) its area in
memory is its state. -/
theorem blocked_saved (hn : n ≤ Scheduler.Loop.NCPU) (h : ReachF prog (initF n) F) {τ : Nat}
    (hb : F.g "state" τ = BLOCKED) (i : Fin n) (cx : Ctxt) : Ent.sv τ cx ∉ F.buf i := by
  intro hm
  rcases pending_running hn h i hm with h1 | h1 <;> rw [hb] at h1 <;>
    simp [BLOCKED, RUNNING, WAKING] at h1

/-- In ring 3 a thread has its own registers, with every store buffer
as it is: the registers and the ghost are the CPU's own pending or
drained values, the thread the one its control block names. -/
theorem user_registers_loop_tso (hn : n ≤ Scheduler.Loop.NCPU) (h : ReachF prog (initF n) F)
    (k : Fin n) (hp : ring3 (F.cpu k).pc) :
    F.view.g "reg" k.val = F.view.g "val" (F.view.g "current" k.val) :=
  user_registers_loop hn (fpu_loop_tso hn h) k hp

/-- A thread's area is its state, of the drained view. -/
theorem area_is_state_loop_tso (hn : n ≤ Scheduler.Loop.NCPU) (h : ReachF prog (initF n) F)
    (τ : Nat) :
    F.view.g "area" τ = F.view.g "val" τ ∨
      ∃ k : Fin n, bdirty (F.cpu k).pc ∧ F.view.g "current" k.val = τ :=
  area_is_state_loop hn (fpu_loop_tso hn h) τ

/-- **In memory itself**, whatever is still in the buffers: the area
of a thread that memory shows not RUNNING is its state. So the save a
CPU made before it switched from a thread has left that CPU's buffer
by the time memory shows the thread RUNNABLE or BLOCKED, and the CPU
that claims it from memory and resumes it loads what was saved. -/
theorem off_cpu_saved_tso (hn : n ≤ Scheduler.Loop.NCPU) (h : ReachF prog (initF n) F)
    (τ : Nat) (hs : F.g "state" τ ≠ RUNNING) : F.g "area" τ = F.g "val" τ := by
  obtain ⟨s, hr, hg, -, -⟩ := mem_tso hn h
  rw [← hg] at hs ⊢
  exact off_cpu_saved hn hr τ hs

/-- The skipped load is sound under TSO. -/
theorem skip_sound_loop_tso (hn : n ≤ Scheduler.Loop.NCPU) (h : ReachF prog (initF n) F)
    (k : Fin n) (hp : 22 ≤ (F.cpu k).pc ∧ (F.cpu k).pc ≤ 24) :
    F.view.g "reg" k.val = F.view.g "val" (F.view.g "current" k.val) :=
  skip_sound_loop hn (fpu_loop_tso hn h) k hp

end tso

/-- info: 'Arch.FpuLoop.fpu_loop_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fpu_loop_tso

/-- info: 'Arch.FpuLoop.resume_saved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms resume_saved

/-- info: 'Arch.FpuLoop.user_registers_loop_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms user_registers_loop_tso

/-- info: 'Arch.FpuLoop.pending_running' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pending_running

/-- info: 'Arch.FpuLoop.off_cpu_saved_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms off_cpu_saved_tso

end Arch.FpuLoop
