-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.whole_thm
import model.Switch

/-!
# scheduler/loop_tso.lean

The scheduler loop under x86-TSO (PLAN.md, "Memory model"): the last
proved module without such a theorem. The program is the one the C is,
scheduler/whole.lean's `prog`: `schedule` and `sched_finish` with the
real run queue and the real wake list in their calls. (loop.lean's own
program has stand-ins in those calls whose plain stores and loads are
not the C's; its theorems reach the real program through
scheduler/whole_r.lean's simulation, and reach x86-TSO through here.)

## What is new in this program

Every earlier TSO theorem excluded it for one instruction, the
`switch` at pc 170: the loop stores `prev`, `prevst`, `next`,
`need_resched` and `slice` in its CPU's control block and switches
with all five pending, and `sched_finish`, the resumed thread, loads
the first three back on that CPU before anything drains. The machine
is model/Switch.lean's: the buffer stays with the CPU across a switch,
and the switch's save is an entry in it. Nothing drains between the
switch and the publication of `prev`:

* a yield's `prev` is enqueued under its queue's lock, whose
  acquisition is a read-modify-write (pc 193);
* a block's `prev` is published by a plain store of BLOCKED (pc 213),
  behind the save in the same buffer;
* an idle `prev` is published to nobody: an idle thread runs only on
  its own CPU.

## The windows and what is read inside them

`Wb`: from an entry (a store, the switch's save at 170, the prepared
context at 28) to the next read-modify-write. The longest is the
switch's: 164 to 170, on through `sched_finish` (171 to 193 for a
yield; 212 round the loop's top to the next wake at 25 or the drain's
exchange at 66 for a block or an idle `prev`).

Plain loads inside a window are of two kinds, the stable set `Stab`:

* the CPU's own control block (`current`, `idle`, `prev`, `prevst`,
  `next`, `blk` at its own index; 10, 19, 20, 176 to 179, 215). No
  other CPU writes them: every access to a per-CPU word is at `.cpu`
  or at `me`, and `me` is the CPU's index wherever it is used
  (`me_id`, from loop.lean's `CpuOK.me`: after a switch `me` is the
  resumed thread's stale copy until pc 175 sets it again, and nothing
  reads it in between);
* the head and the tail of the FIFO an enqueue is inserting into (48,
  52, 88, 92, 201, 205), under that queue's lock, as in
  scheduler/runqueue_tso.lean: a writer of a head or a tail is inside
  its queue's section (`crIdx`) and two sections are of two queues
  (`JQ.cr_ne`).

The wake list's link, which a drainer loads plainly and model/Wait.lean
exists for, is not loaded inside a window here: the drain's enqueue
releases its queue's lock, which drains, before the next link is read
(68 and 70 are outside `Wb`), and the push's link stores are followed
by the loop's next exchange. So this program needs no stale reader.

The context a switch resumes is the stable set `CStab`: `next`, from
the last instruction that can precede the switch in a window (155) to
the switch. No other CPU saves or prepares it (`save_apart`): a save
is of the saver's running thread, a prepared context is of a WAKING
thread, and `next` is this CPU's claim or its own idle thread
(loop.lean's `ownU`, `idleHome`, `crS`). Every resumed context is at
the loop's entry, pc 171 (`resume_pc`), which is in `Wb`.

## What is proved

For every state `F` the machine reaches (model/Switch.lean, `ReachF`),
with at most NCPU CPUs:

* `loop_tso`: `F.view`, every buffer drained and every pending save in
  the table, is SC-reachable. So scheduler/whole_thm.lean's theorems
  hold of it, with `F`'s own pcs and locals: the loop's five
  (`context_running_tso`, `owner_unique_tso`, `current_running_tso`,
  `preempt_one_at_switch_tso`, `idle_honest_tso`) and the
  composition's (`runnable_queued_tso`, `queued_runnable_tso`,
  `waking_held_tso`, `listed_waking_tso`, `queues_separate_tso`,
  `lists_separate_tso`, `lock_exclusive_tso`).
* `resume_saved`: a CPU at the switch is not about to resume a thread
  whose save is still in another CPU's buffer. On the machine the
  thread's stack and stack pointer are in memory by then.
* `pending_running`, `blocked_saved`: the block across the switch.
  While a thread's save is in a store buffer, memory itself holds
  RUNNING for it (WAKING for a context being prepared): the BLOCKED
  that `sched_finish` stores for a blocker (pc 213) is behind the save
  in the same buffer. So a thread that memory shows BLOCKED has its
  context in the table, and a waker's compare-and-swap, which needs
  BLOCKED in memory, never makes runnable a thread whose stack is
  still in a buffer. This holds of a block with a sleep-queue lock and
  of one without (a pinned interrupt thread), and asks nothing of the
  serve.
* `loop_buffers_tso`: a CPU outside the windows has nothing pending;
  in particular one spinning for a queue's lock or scanning a queue.
* `loop_mem_tso`: memory and the context table themselves, with the
  buffers as they are, are those of an SC-reachable state.

scheduler/loop_tso_sim.py runs the machine on this program beside the
lagging SC state and checks the hypotheses below on executions.

## What it does not cover

* The tick. An interrupt between two instructions of a window is not
  in the model (a stub is a CPU of its own, model/Sem.lean); the
  loop's windows are inside `schedule`, entered with preemption off,
  and what the tick stub writes there (`need_resched`, `slice`) no
  proof reads (scheduler/loop.lean).
* The sleep-queue serve (pc 218) is a `prim` here, as in loop.lean:
  the lock's words are scheduler/sleepq.lean's. The C's serve is the
  lock's release, a read-modify-write, so on the machine the BLOCKED
  store has left the buffer when the lock is free; here it may still
  be pending after pc 218, which is more behaviours, not fewer.
  scheduler/sleepq.lean's block is an exchange where this one is a
  store and a release; the two programs composed (the sleep queue's
  wait with this loop under it, 7b's shape) is owed.
* The bounds of scheduler/whole_live.lean, which count SC steps: a
  trace form, owed.
* One thread per CPU at a time, and the C compiler, as in
  model/DRF.lean.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Scheduler.Whole
open Model Model.Switch Scheduler.Fifo
open Threads (BLOCKED RUNNING RUNNABLE WAKING)

variable {n : Nat}

/-! ## The windows and the per-instruction check -/

/-- The windows: from an entry to the next read-modify-write (and the
pc off the program's end, which the loop's test names). -/
def Wb (pc : Nat) : Bool :=
  decide ((3 ≤ pc ∧ pc ≤ 25) ∨ (28 ≤ pc ∧ pc ≤ 40) ∨ (47 ≤ pc ∧ pc ≤ 56) ∨ (59 ≤ pc ∧ pc ≤ 66) ∨
          (87 ≤ pc ∧ pc ≤ 96) ∨ (131 ≤ pc ∧ pc ≤ 134) ∨ pc = 136 ∨ (155 ≤ pc ∧ pc ≤ 159) ∨
          pc = 162 ∨ (164 ≤ pc ∧ pc ≤ 193) ∨ (200 ≤ pc ∧ pc ≤ 209) ∨ 212 ≤ pc)

/-- Inside an enqueue's stores: from its link store to its release. -/
def insB (pc : Nat) : Bool :=
  decide ((47 ≤ pc ∧ pc ≤ 56) ∨ (87 ≤ pc ∧ pc ≤ 96) ∨ (200 ≤ pc ∧ pc ≤ 209))

/-- In a window, with the switch ahead and nothing that drains before
it. -/
def csB (pc : Nat) : Bool :=
  decide ((155 ≤ pc ∧ pc ≤ 159) ∨ pc = 162 ∨ (164 ≤ pc ∧ pc ≤ 170))

/-- Where `me` is the CPU's index: everywhere but the five
instructions from the switch's resumption to its reload. -/
def meB (pc : Nat) : Bool := decide ((1 ≤ pc ∧ pc ≤ 170) ∨ 176 ≤ pc)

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
      (insB pc && r.idx == some (.var "ei")) || (pc == 131 && r.idx == some (.var "pi"))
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

/-- The one switch is at 170, from `cur` to `next`, and the one
prepared context at 28, of `t`. -/
def chkCtx (pc : Nat) : Instr → Bool
  | .switch a b => pc == 170 && a == .var "cur" && b == .var "next"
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

/-- The one switch: at 170, from `cur` to `next`. -/
theorem switch_where {pc : Nat} {a b : Expr} (hins : prog[pc]? = some (Instr.switch a b)) :
    pc = 170 ∧ a = .var "cur" ∧ b = .var "next" := by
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
    (insB pc = true ∧ r.idx = some (.var "ei")) ∨ (pc = 131 ∧ r.idx = some (.var "pi")) := by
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

/-! ## What the SC invariants give -/

set_option maxRecDepth 100000 in
/-- The map at the pcs this module names. -/
theorem phi_tso : ∀ p, p < 223 →
    (((1 ≤ p ∧ p ≤ 170) ∨ 176 ≤ p) → (1 ≤ phi p ∧ phi p ≤ 90) ∨ 96 ≤ phi p) ∧
    (((155 ≤ p ∧ p ≤ 159) ∨ p = 162 ∨ (164 ≤ p ∧ p ≤ 170)) → 41 ≤ phi p ∧ phi p ≤ 90) ∧
    (p = 28 → phi p = 28) := by decide +kernel

/-- A step keeps its CPU's index. -/
theorem step_id (P : List Instr) (s : Sys n) (k : Fin n) (v : Nat) :
    ((step P s k v).cpu k).id = (s.cpu k).id := by
  rcases hins : P[(s.cpu k).pc]? with _ | ins
  · have : step P s k v = s := by unfold step; rw [hins]
    rw [this]
  · cases ins with
    | switch sa ld => rw [step_switch s k v hins]; simp [swTo]
    | ctxinit e p => rw [step_ctxinit s k v hins]; simp
    | _ =>
      rw [step_exec P s k v hins (fun a b h => nomatch h) (fun t p h => nomatch h)]
      simp only [upd_same]
      exact Model.exec_id _ _ _ _

section sc
variable {c : Sys n}

/-- A CPU's index is its number. -/
theorem cpu_id (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) c) (k : Fin n) :
    (c.cpu k).id = k.val := by
  obtain ⟨a, ha, he, -⟩ := rel_reach hn h
  rw [← he.id k]
  exact (Scheduler.Loop.bound_reach hn ha).1.ids k

/-- `me` is the CPU's index wherever the program uses it. -/
theorem me_id (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) c) (k : Fin n)
    (hp : meB (c.cpu k).pc = true) : (c.cpu k).l "me" = (c.cpu k).id := by
  obtain ⟨a, ha, he, -⟩ := rel_reach hn h
  have hI := (Scheduler.Loop.bound_reach hn ha).1
  simp only [meB, decide_eq_true_eq] at hp
  have hpa : (1 ≤ (a.cpu k).pc ∧ (a.cpu k).pc ≤ 90) ∨ 96 ≤ (a.cpu k).pc := by
    rw [he.pc k]
    by_cases hlt : (c.cpu k).pc < 223
    · exact (phi_tso _ hlt).1 hp
    · rw [phi_big (by omega)]; omega
  rw [← he.locNe k (x := "me") (by decide) (by decide), ← he.id k]
  exact (hI.cpu k).me hpa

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
    (hp : (c.cpu k).pc = 170) : (c.ctx ((c.cpu k).l "next")).pc = 171 := by
  obtain ⟨a, ha, he, -⟩ := rel_reach hn h
  have hI := (Scheduler.Loop.bound_reach hn ha).1
  have hc := hI.cpu k
  have hpa : (a.cpu k).pc = 90 := by rw [he.pc k, hp]; rfl
  have hns : ¬ inScan (c.cpu k).pc := by unfold inScan; omega
  have hnx : (a.cpu k).l "next" = (c.cpu k).l "next" := he.locOut k hns (by decide)
  have hprep : Scheduler.Loop.prepared (a.ctx ((a.cpu k).l "next")) ((a.cpu k).l "next") := by
    rcases hc.nextKind (by omega) with h0 | hidle | hw
    · exact absurd h0 (hc.nextNZ (by omega))
    · rcases hI.prepIdle k (by omega) with hr | hpr
      · exfalso
        have hcur := hc.curLocal (by omega)
        rcases hc.nextNeCur (by omega) with h0 | hne
        · exact hc.nextNZ (by omega) h0
        · apply hne
          rw [hidle, hcur, hr, hI.ids k]
      · rw [hidle, hI.ids k]; exact hpr
    · have hown : Scheduler.Loop.owns a.g (a.cpu k) ((a.cpu k).l "next") :=
        Or.inr (Or.inl (Or.inr ⟨rfl, by omega, by omega⟩))
      exact hI.prep _ hw (Or.inl (hI.ownS k _ hw hown))
  have hpc : (a.ctx ((a.cpu k).l "next")).pc = 91 := hprep.1
  have hphi : phi (c.ctx ((c.cpu k).l "next")).pc = 91 := by
    have h1 : phi (c.ctx ((c.cpu k).l "next")).pc = (a.ctx ((c.cpu k).l "next")).pc :=
      congrArg Ctxt.pc (rel_ctx rm he ((c.cpu k).l "next"))
    rw [h1, ← hnx]; exact hpc
  by_cases hlt : (c.ctx ((c.cpu k).l "next")).pc < 223
  · exact (phi_roles _ hlt).1.1 hphi
  · rw [phi_big (by omega)] at hphi; omega

/-- Where a switch lands. -/
theorem switch_pc (hn : n ≤ Scheduler.Loop.NCPU) (h : Reach prog (init n) c) (k : Fin n)
    (v : Nat) {sa ld : Expr} (hins : prog[(c.cpu k).pc]? = some (Instr.switch sa ld)) :
    ((step prog c k v).cpu k).pc = 171 := by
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
  obtain ⟨a, ha, he, -⟩ := rel_reach hn h
  have hI := (Scheduler.Loop.bound_reach hn ha).1
  simp only [csB, decide_eq_true_eq] at hj
  have hcj := hI.cpu j
  have hpj : 41 ≤ (a.cpu j).pc ∧ (a.cpu j).pc ≤ 90 := by
    rw [he.pc j]; exact (phi_tso _ (by omega)).2.1 hj
  have hnsj : ¬ inScan (c.cpu j).pc := by unfold inScan; omega
  have hnx : (a.cpu j).l "next" = (c.cpu j).l "next" := he.locOut j hnsj (by decide)
  rw [← hnx]
  have hownj : Scheduler.Loop.owns a.g (a.cpu j) ((a.cpu j).l "next") :=
    Or.inr (Or.inl (Or.inr ⟨rfl, hpj.1, hpj.2⟩))
  have hkj := hcj.nextKind hpj
  cases ins with
  | switch sa ld =>
    obtain ⟨hp, rfl, -⟩ := switch_where hins
    cases hsv
    have hpa : (a.cpu i).pc = 90 := by rw [he.pc i, hp]; rfl
    have hci := hI.cpu i
    have hnsi : ¬ inScan (c.cpu i).pc := by unfold inScan; omega
    have hcur : (c.cpu i).l "cur" = Scheduler.Loop.run (a.cpu i) := by
      rw [← he.locOut i hnsi (x := "cur") (by decide)]; exact hci.curLocal (by omega)
    show (c.cpu i).l "cur" ≠ _
    rw [hcur]
    intro heq
    rcases hci.runKind (by omega) with hri | hw
    · -- an idle thread: only its own CPU's `next` names it
      rcases hkj with h0 | hidle | hwj
      · rw [h0] at heq; rw [heq] at hri; omega
      · rw [hidle, hI.ids j] at heq
        exact hij (hI.idleHome i j heq)
      · rw [← heq, hri, hI.ids i] at hwj
        have := i.isLt
        unfold Scheduler.Loop.isWorker at hwj; omega
    · -- a worker: one owner
      exact hij (hI.ownU i j _ hw (Or.inl rfl) (heq ▸ hownj))
  | ctxinit t p =>
    obtain ⟨hp, rfl⟩ := ctxinit_where hins
    cases hsv
    have hpa : (a.cpu i).pc = 28 := by rw [he.pc i, hp]; rfl
    have hci := hI.cpu i
    have hnsi : ¬ inScan (c.cpu i).pc := by unfold inScan; omega
    have ht : (c.cpu i).l "t" = (a.cpu i).l "t" := (he.locOut i hnsi (by decide)).symm
    show (c.cpu i).l "t" ≠ _
    rw [ht]
    intro heq
    have hw : Scheduler.Loop.isWorker ((a.cpu i).l "t") := hci.tWorkerC (by omega)
    have hwk : (a.g "state" ((a.cpu i).l "t")) = WAKING :=
      hI.crS i _ ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩
    have hrun : (a.g "state" ((a.cpu i).l "t")) = RUNNING := hI.ownS j _ hw (heq ▸ hownj)
    rw [hwk] at hrun
    simp [WAKING, RUNNING] at hrun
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
      obtain ⟨a, -, -, -, Q, L, hJ, -⟩ := rel_reach hn hr
      simp only [insB, decide_eq_true_eq] at hin
      have hcj : crIdx (s.cpu j) ((s.cpu j).l "ei") := (hJ.cpu j).cr_ei hin
      rcases write_queue hins hrf hw with ⟨hpi, hidx⟩ | ⟨hpi, hidx⟩
      · simp only [insB, decide_eq_true_eq] at hpi
        have hci : crIdx (s.cpu i) ((s.cpu i).l "ei") := (hJ.cpu i).cr_ei hpi
        have hev : r.eval (s.cpu i) = (s.cpu i).l "ei" := by unfold Ref.eval; rw [hidx]; rfl
        rw [hev] at hx
        exact hJ.cr_ne hij hci hcj hx
      · have hci : crIdx (s.cpu i) ((s.cpu i).l "pi") :=
          ((hJ.cpu i).fnd (Or.inr (Or.inr hpi))).cr (by omega)
        have hev : r.eval (s.cpu i) = (s.cpu i).l "pi" := by unfold Ref.eval; rw [hidx]; rfl
        rw [hev] at hx
        exact hJ.cr_ne hij hci hcj hx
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
    (hij : i ≠ j) (hp : (F.cpu j).pc = 170) (cx : Ctxt) :
    Ent.sv ((F.cpu j).l "next") cx ∉ F.buf i := by
  have hins : prog[(F.cpu j).pc]? = some (Instr.switch (.var "cur") (.var "next")) := by
    rw [hp]; exact entry_is
  exact no_stale_load windows (stable hn) (excl hn) h i j hij hins cx

/-- Where a CPU that will save thread `τ` stands: on the way to the
switch with `τ` its `cur`, or at the instruction that prepares `τ`. -/
def saving (τ : Nat) (s : Sys n) (k : Fin n) : Prop :=
  (csB (s.cpu k).pc = true ∧ (s.cpu k).l "cur" = τ) ∨ ((s.cpu k).pc = 28 ∧ (s.cpu k).l "t" = τ)

/-- The block across the switch. While a thread's save is in a store
buffer, memory itself, with the buffers as they are, holds RUNNING for
it (a switch's save) or WAKING (a prepared context's). So the store
that publishes a blocker, BLOCKED at pc 213, is behind its save in the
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
  obtain ⟨a, ha, he, -, Q, L, -, -, hS, -, -⟩ := rel_reach hn hr
  have hI := (Scheduler.Loop.bound_reach hn ha).1
  have hci := hI.cpu i
  rcases hq with ⟨hc, hcur⟩ | ⟨hc, ht⟩
  · left
    simp only [csB, decide_eq_true_eq] at hc
    have hpa : 41 ≤ (a.cpu i).pc ∧ (a.cpu i).pc ≤ 90 := by
      rw [he.pc i]; exact (phi_tso _ (by omega)).2.1 hc
    have hns : ¬ inScan (s.cpu i).pc := by unfold inScan; omega
    have hrun : Scheduler.Loop.run (a.cpu i) = τ := by
      rw [← hci.curLocal (by omega), he.locOut i hns (by decide)]; exact hcur
    rw [← hrun]
    exact state_of_abs hS (hci.runState (by omega)) (by decide)
  · right
    have hpa : (a.cpu i).pc = 28 := by rw [he.pc i, hc]; rfl
    have hns : ¬ inScan (s.cpu i).pc := by unfold inScan; omega
    have hta : (a.cpu i).l "t" = τ := by rw [he.locOut i hns (by decide)]; exact ht
    exact state_of_abs hS (hI.crS i τ ⟨hta, Or.inr ⟨by omega, by omega⟩⟩) (by decide)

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
    (k : Fin n) (hpc : (F.cpu k).pc = 170) : F.view.g "pcount" k.val = 1 :=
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
    (k k' : Fin n) (hk : inCrit (F.cpu k)) (hk' : inCrit (F.cpu k'))
    (hq : lq (F.cpu k) = lq (F.cpu k')) : k = k' :=
  lock_exclusive hn (loop_tso hn h) k k' hk hk' hq

end tso

/-- info: 'Scheduler.Whole.loop_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms loop_tso

/-- info: 'Scheduler.Whole.resume_saved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms resume_saved

/-- info: 'Scheduler.Whole.pending_running' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pending_running

/-- info: 'Scheduler.Whole.owner_unique_tso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms owner_unique_tso

end Scheduler.Whole
