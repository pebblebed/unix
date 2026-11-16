-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Switch
import scheduler.loop_tso3
import threads.life2_tso_thm

/-!
# threads/life2_tso_stab.lean

threads/life2_tso_prog.lean's program under x86-TSO, with a switch's
save in the store buffer (model/Switch.lean): arch/x86_64/hal/
fpu_loop_tso.lean's argument, of the program with a thread's making
and its end in it. PLAN.md, S4's grain (6).

## The windows and the stable set

`Wb` is the least set of pcs that holds every store, the switch and
the prepared context and is closed under the successors of its
instructions that do not drain: 246 of the 449 pcs, and the pc off
the program's end (thread_exit's link store, 194, opens one that runs
into `schedule`'s since PLAN.md's X12d: its push's exchange drains,
and nothing after it does). Twenty-five plain loads are in it. What each may
read before its CPU's buffer drains (`Stab`), and why no other CPU
writes it meanwhile (`stable`, the clause `apart`):

* the CPU's own words, its control block, its registers and their
  owner (7, 171, 186, 191, 210, 219, 220, 398 to 401, 441): a write
  to one is to the writer's own slot (`write_percpu`);
* inside an insert, the head and the tail of its FIFO (248, 253, 297,
  302, 423, 428): two sections are of two queues, scheduler/
  loop_tso3.lean's argument through `rel_reach`;
* the words of the thread the CPU runs, `start`, `sblk`, `area`,
  `fcpu` and the ghost `val` (12, 15, 143, 172, 175, 178), from
  wherever a window that reaches them can begin, which is before the
  switch, in the thread switched from: so also those of the thread a
  CPU has claimed and is on its way to switch to (`csB`, keyed by
  `next`). Three kinds of instruction write them. A thread's own
  work, of the thread its CPU runs: a thread runs on one CPU and is
  not the one another has claimed (`run_uniq`, `run_ne_next`). The
  maker's stores of the start block and the flag (142, 145), of a
  record firmly in its hand: such a record is BLOCKED (the token's
  `firm_blocked`), and a thread run or claimed is RUNNING or an idle
  thread. thread_free's reset (39 to 41), of a record no CPU owns
  (`recycle_published`);
* the cache's count, inside the cache's sections (53, 106): its two
  writes are inside them, and the sections exclude each other
  (threads/life2_cache.lean's `CL.mutex`).

The words PLAN.md's item names that are not here need no clause:
`chead`, `reaping` and the link a pop reads are loaded with nothing
pending (each load follows a read-modify-write of its CPU), as is the
waker's read of `state` (155, after its take), the reaper's of a
zombie's state (34) and of its link (36) in this program, where the
store of `reaping` before them is made at once; `born`, `enr`, `dead`
are exchanged or stored, never loaded.

## The theorems

For every state `F` of model/Switch.lean's machine on `prog`:

* `life_view`: the drained view is SC-reachable, so every theorem of
  threads/life2_tso_thm.lean holds of it;
* `life_mem`, `life_buffers`: memory with the buffers as they are is
  an SC-reachable state's, in which a CPU with nothing pending is
  where it is; a CPU outside the windows has nothing pending;
* `resume_saved`: no CPU is at the switch about to resume a thread
  whose save is in another CPU's buffer.

threads/life2_sim.py's `tso` mode runs this program's machine beside
life2.lean's and counts, of each windowed load, the writes another
CPU makes to its word while the loader lags: none.

## What is assumed

As model/Switch.lean and arch/x86_64/INVARIANTS.md ("Memory model")
have it. This module is of the comparison program; that an x86-TSO
run of life2.lean's own program is one of this program's is
threads/life2_tso.lean.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 2000

namespace Threads.Life2.P2
open Model Model.Switch Scheduler.Fifo
open Scheduler.Whole3 (isSw isSw_false crIdx)
open Threads (BLOCKED RUNNING RUNNABLE WAKING)
open Scheduler.Loop (NCPU isWorker)

variable {n : Nat}

/-! ## The windows and the per-instruction check -/

/-- The windows: from an entry to the next read-modify-write (and the
pc off the program's end, which the loop's test names). -/
def Wb (pc : Nat) : Bool :=
  decide ((3 ≤ pc ∧ pc ≤ 22) ∨ (39 ≤ pc ∧ pc ≤ 44) ∨ (51 ≤ pc ∧ pc ≤ 55) ∨
    (65 ≤ pc ∧ pc ≤ 66) ∨ (77 ≤ pc ∧ pc ≤ 81) ∨ (89 ≤ pc ∧ pc ≤ 91) ∨
    (104 ≤ pc ∧ pc ≤ 109) ∨ (132 ≤ pc ∧ pc ≤ 133) ∨ (142 ≤ pc ∧ pc ≤ 153) ∨
    (160 ≤ pc ∧ pc ≤ 225) ∨
    (228 ≤ pc ∧ pc ≤ 240) ∨ (247 ≤ pc ∧ pc ≤ 260) ∨ (263 ≤ pc ∧ pc ≤ 270) ∨
    (296 ≤ pc ∧ pc ≤ 309) ∨ (349 ≤ pc ∧ pc ≤ 356) ∨ pc = 358 ∨ (377 ≤ pc ∧ pc ≤ 381) ∨
    pc = 384 ∨ (386 ≤ pc ∧ pc ≤ 415) ∨ (422 ≤ pc ∧ pc ≤ 435) ∨ 438 ≤ pc)

/-- Inside an enqueue's stores: from its link store to its release. -/
def insB (pc : Nat) : Bool :=
  decide ((247 ≤ pc ∧ pc ≤ 260) ∨ (296 ≤ pc ∧ pc ≤ 309) ∨ (422 ≤ pc ∧ pc ≤ 435))

/-- In a window, with the switch ahead and nothing that drains before
it. -/
def csB (pc : Nat) : Bool :=
  decide ((377 ≤ pc ∧ pc ≤ 381) ∨ pc = 384 ∨ (386 ≤ pc ∧ pc ≤ 392))

/-- Where `me` is the CPU's index: everywhere but the five
instructions from the switch's resumption to its reload. -/
def meB (pc : Nat) : Bool := decide ((1 ≤ pc ∧ pc ≤ 392) ∨ 398 ≤ pc)

/-- Where a CPU may plainly load the words of the thread it runs
before its buffer drains: wherever a window can begin, which is past
the boot context's first two instructions. -/
def selfB (pc : Nat) : Bool := decide (3 ≤ pc)

/-- The work. -/
def workB (pc : Nat) : Bool := decide (7 ≤ pc ∧ pc ≤ 206)

/-- thread_free's reset. -/
def resetB (pc : Nat) : Bool := decide (39 ≤ pc ∧ pc ≤ 41)

/-- The maker's stores of the start block and the flag. -/
def forkB (pc : Nat) : Bool := decide (142 ≤ pc ∧ pc ≤ 145)

/-- Inside one of the cache's sections, past its first store. -/
def cacheB (pc : Nat) : Bool := decide ((51 ≤ pc ∧ pc ≤ 55) ∨ (104 ≤ pc ∧ pc ≤ 109))

/-- The words of a CPU's own: its control block, its registers and
their owner. -/
def percpu (w : String) : Bool := Scheduler.Whole3.percpu w || w == "reg" || w == "owner"

/-- The words of a thread that the thread itself loads plainly. -/
def isPT (w : String) : Bool :=
  w == "area" || w == "fcpu" || w == "val" || w == "start" || w == "sblk"

/-- A reference to this CPU's slot of a per-CPU word. -/
def ownRef (pc : Nat) (r : Ref) : Bool :=
  r.idx == some .cpu || (r.idx == some (.var "me") && meB pc)

/-- A plain load in a window is of the CPU's own words, an insert's of
its FIFO's head or tail, the work's of a word of its thread, or the
cache's count inside a section. -/
def chkLoad (pc : Nat) : Instr → Bool
  | .load _ r => !Wb pc || (percpu r.name && ownRef pc r) ||
      (insB pc && (r == Ref.at "qhead" (.var "ei") || r == Ref.at "qtail" (.var "ei"))) ||
      (workB pc && isPT r.name && r.idx == some (.var "self")) ||
      (cacheB pc && r == Ref.scalar "cfree")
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
      (insB pc && r.idx == some (.var "ei")) || (pc == 349 && r.idx == some (.var "pi"))
  | none => true

/-- A write to a word of a thread is the work's, of `self`, or the
reset's or the maker's, of `ct`. -/
def chkPT (pc : Nat) (ins : Instr) : Bool :=
  match ins.wref? with
  | some r => !isPT r.name || (workB pc && r.idx == some (.var "self")) ||
      ((resetB pc || forkB pc) && r.idx == some (.var "ct"))
  | none => true

/-- A write to the cache's count is one of the two inside the
sections. -/
def chkCfree (pc : Nat) (ins : Instr) : Bool :=
  match ins.wref? with
  | some r => !(r.name == "cfree") || pc == 54 || pc == 107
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
def chk228 (pc : Nat) (ins : Instr) : Bool :=
  !Wb pc || ins.drains || isSw ins || !((ins.nextPcs pc).any (· == 228))

/-- The one switch is at 392, from `cur` to `next`, and the one
prepared context at 228, of `t`. -/
def chkCtx (pc : Nat) : Instr → Bool
  | .switch a b => pc == 392 && a == .var "cur" && b == .var "next"
  | .ctxinit t _ => pc == 228 && t == .var "t"
  | _ => true

/-- One that can step into `selfB` is in it, and keeps `self`, or is
the read of `current` at 7 or the fresh context's naming of itself at
394. -/
def chkSelf (pc : Nat) (ins : Instr) : Bool :=
  !Wb pc || ins.drains || isSw ins || !((ins.nextPcs pc).any selfB) ||
    (selfB pc && (ins.def? != some "self" || pc == 7 || pc == 394))

/-- Only the switch lands at 393, and only 393 steps to 394. -/
def chkLand (pc : Nat) (ins : Instr) : Bool :=
  isSw ins || pc == 393 || !((ins.nextPcs pc).any (fun q => q == 393 || q == 394))

/-- One that can step into a section's stores is in them. -/
def chkCache (pc : Nat) (ins : Instr) : Bool :=
  !Wb pc || ins.drains || isSw ins || !((ins.nextPcs pc).any cacheB) || cacheB pc

/-- The per-instruction facts. -/
def insCheck (pc : Nat) (ins : Instr) : Bool :=
  chkLoad pc ins && chkPercpu pc ins && chkQueue pc ins && chkPT pc ins && chkCfree pc ins &&
  chkIns pc ins && chkCs pc ins && chk228 pc ins && chkCtx pc ins && chkSelf pc ins &&
  chkLand pc ins && chkCache pc ins

def progCheck : Bool :=
  (List.range prog.length).all fun pc =>
    match prog[pc]? with
    | none => true
    | some ins => insCheck pc ins

set_option maxRecDepth 100000 in
theorem prog_check : progCheck = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem windows_check : Switch.windowsCheck prog Wb = true := by decide +kernel

theorem windows : Switch.Windows prog (fun pc => Wb pc = true) :=
  Switch.Windows.of_check windows_check

theorem key (pc : Nat) (ins : Instr) (hins : prog[pc]? = some ins) :
    chkLoad pc ins = true ∧ chkPercpu pc ins = true ∧ chkQueue pc ins = true ∧
    chkPT pc ins = true ∧ chkCfree pc ins = true ∧ chkIns pc ins = true ∧ chkCs pc ins = true ∧
    chk228 pc ins = true ∧ chkCtx pc ins = true ∧ chkSelf pc ins = true ∧
    chkLand pc ins = true ∧ chkCache pc ins = true := by
  have hlt : pc < prog.length := (List.getElem?_eq_some_iff.1 hins).1
  have := List.all_eq_true.1 prog_check pc (List.mem_range.2 hlt)
  simp only [hins, insCheck, Bool.and_eq_true] at this
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩ :=
    this
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

/-- The one switch: at 392, from `cur` to `next`. -/
theorem switch_where {pc : Nat} {a b : Expr} (hins : prog[pc]? = some (Instr.switch a b)) :
    pc = 392 ∧ a = .var "cur" ∧ b = .var "next" := by
  have h := (key pc _ hins).2.2.2.2.2.2.2.2.1
  simp only [chkCtx, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- The one prepared context: at 228, of `t`. -/
theorem ctxinit_where {pc : Nat} {t : Expr} {p : Nat} (hins : prog[pc]? = some (Instr.ctxinit t p)) :
    pc = 228 ∧ t = .var "t" := by
  have h := (key pc _ hins).2.2.2.2.2.2.2.2.1
  simp only [chkCtx, Bool.and_eq_true, beq_iff_eq] at h
  exact h

/-- A plain load in a window. -/
theorem load_where {pc : Nat} {x : String} {r : Ref} (hins : prog[pc]? = some (Instr.load x r))
    (hW : Wb pc = true) :
    (percpu r.name = true ∧ ownRef pc r = true) ∨
    (insB pc = true ∧ (r.name = "qhead" ∨ r.name = "qtail") ∧ r.idx = some (.var "ei")) ∨
    (workB pc = true ∧ isPT r.name = true ∧ r.idx = some (.var "self")) ∨
    (cacheB pc = true ∧ r = Ref.scalar "cfree") := by
  have h := (key pc _ hins).1
  simp only [chkLoad, hW, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq] at h
  rcases h with ((h | ⟨hi, rfl | rfl⟩) | ⟨⟨hs, hpt⟩, hidx⟩) | ⟨hc, rfl⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨hi, Or.inl rfl, rfl⟩)
  · exact Or.inr (Or.inl ⟨hi, Or.inr rfl, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hs, hpt, hidx⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hc, rfl⟩))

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
    (insB pc = true ∧ r.idx = some (.var "ei")) ∨ (pc = 349 ∧ r.idx = some (.var "pi")) := by
  have h := (key pc ins hins).2.2.1
  have hq : (r.name == "qhead" || r.name == "qtail") = true := by
    rcases hn with hn | hn <;> simp [hn]
  simp only [chkQueue, hrf, hq, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq] at h
  exact h

/-- A write to a word of a thread: the work's, of `self`; or the
reset's or the maker's, of `ct`. -/
theorem write_pt {pc : Nat} {ins : Instr} {r : Ref} (hins : prog[pc]? = some ins)
    (hrf : ins.wref? = some r) (hn : isPT r.name = true) :
    (workB pc = true ∧ r.idx = some (.var "self")) ∨
    ((resetB pc = true ∨ forkB pc = true) ∧ r.idx = some (.var "ct")) := by
  have h := (key pc ins hins).2.2.2.1
  simp only [chkPT, hrf, hn, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq] at h
  exact h

/-- A write to the cache's count is inside a section. -/
theorem write_cfree {pc : Nat} {ins : Instr} {r : Ref} (hins : prog[pc]? = some ins)
    (hrf : ins.wref? = some r) (hn : r.name = "cfree") : pc = 54 ∨ pc = 107 := by
  have h := (key pc ins hins).2.2.2.2.1
  simp only [chkCfree, hrf, hn, beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.or_eq_true,
    beq_iff_eq] at h
  exact h

/-- A non-draining instruction of a window whose step lands in an
insert's stores is in them, and keeps `ei`. -/
theorem into_ins {pc pc' : Nat} {ins : Instr} (hins : prog[pc]? = some ins) (hW : Wb pc = true)
    (hdr : ins.drains = false) (hns : ∀ a b, ins ≠ Instr.switch a b)
    (hmem : pc' ∈ ins.nextPcs pc) (hin : insB pc' = true) :
    insB pc = true ∧ ins.def? ≠ some "ei" := by
  have h := (key pc ins hins).2.2.2.2.2.1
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
  have h := (key pc ins hins).2.2.2.2.2.2.1
  have hany : (ins.nextPcs pc).any csB = true := List.any_eq_true.2 ⟨pc', hmem, hin⟩
  simp only [chkCs, hW, hdr, isSw_false hns, hany, Bool.not_true, Bool.false_or,
    Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- None steps to the prepared context's instruction. -/
theorem into_228 {pc : Nat} {ins : Instr} (hins : prog[pc]? = some ins) (hW : Wb pc = true)
    (hdr : ins.drains = false) (hns : ∀ a b, ins ≠ Instr.switch a b) : 228 ∉ ins.nextPcs pc := by
  have h := (key pc ins hins).2.2.2.2.2.2.2.1
  intro hm
  have hany : (ins.nextPcs pc).any (· == 228) = true := List.any_eq_true.2 ⟨228, hm, by simp⟩
  simp [chk228, hW, hdr, isSw_false hns, hany] at h

/-- One whose step lands in `selfB` is in it, and keeps `self` or is
one of the two that set it to what it is. -/
theorem into_self {pc pc' : Nat} {ins : Instr} (hins : prog[pc]? = some ins) (hW : Wb pc = true)
    (hdr : ins.drains = false) (hns : ∀ a b, ins ≠ Instr.switch a b)
    (hmem : pc' ∈ ins.nextPcs pc) (hin : selfB pc' = true) :
    selfB pc = true ∧ (ins.def? ≠ some "self" ∨ pc = 7 ∨ pc = 394) := by
  have h := (key pc ins hins).2.2.2.2.2.2.2.2.2.1
  have hany : (ins.nextPcs pc).any selfB = true := List.any_eq_true.2 ⟨pc', hmem, hin⟩
  simp only [chkSelf, hW, hdr, isSw_false hns, hany, Bool.not_true, Bool.false_or,
    Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
  exact ⟨h.1, by rcases h.2 with (h | h) | h <;> simp [h]⟩

/-- Where a step that is no switch and not from 393 lands. -/
theorem land {pc pc' : Nat} {ins : Instr} (hins : prog[pc]? = some ins)
    (hns : ∀ a b, ins ≠ Instr.switch a b) (hp : pc ≠ 393) (hmem : pc' ∈ ins.nextPcs pc) :
    pc' ≠ 393 ∧ pc' ≠ 394 := by
  have h := (key pc ins hins).2.2.2.2.2.2.2.2.2.2.1
  simp only [chkLand, isSw_false hns, Bool.false_or, Bool.or_eq_true, beq_iff_eq, hp, false_or,
    Bool.not_eq_true', List.any_eq_false, Bool.or_eq_true, beq_iff_eq, not_or] at h
  exact h pc' hmem

/-- One whose step lands in a section's stores is in them. -/
theorem into_cache {pc pc' : Nat} {ins : Instr} (hins : prog[pc]? = some ins) (hW : Wb pc = true)
    (hdr : ins.drains = false) (hns : ∀ a b, ins ≠ Instr.switch a b)
    (hmem : pc' ∈ ins.nextPcs pc) (hin : cacheB pc' = true) : cacheB pc = true := by
  have h := (key pc ins hins).2.2.2.2.2.2.2.2.2.2.2
  have hany : (ins.nextPcs pc).any cacheB = true := List.any_eq_true.2 ⟨pc', hmem, hin⟩
  simp only [chkCache, hW, hdr, isSw_false hns, hany, Bool.not_true, Bool.false_or] at h
  exact h

/-! ## What the SC invariants give -/

set_option maxRecDepth 100000 in
/-- Where scheduler/loop.lean's program is, by this program's pc. -/
theorem lpc_c : ∀ p, p < 449 →
    ((393 ≤ p ∧ p ≤ 400) → 91 ≤ lpc p ∧ lpc p ≤ 117) ∧
    (p = 392 → lpc p = 90) ∧
    (csB p = true → 41 ≤ lpc p ∧ lpc p ≤ 90 ∧ ¬ Scheduler.Whole3.inScan (phi p)) ∧
    (csB p = true → Scheduler.Whole3.csB (phi p) = true) ∧
    (insB p = true → Scheduler.Whole3.insB (phi p) = true) := by
  decide +kernel

section sc
variable {c : Sys n}

/-- The state of scheduler/loop.lean's program beneath a reachable
one, with its invariant. -/
theorem loop_of (hn : n ≤ NCPU) (h : Reach prog (init n) c) :
    ∃ a b : Sys n, Reach Scheduler.Whole3.prog (init n) a ∧ rm.absS c = rm.projS a ∧
      Br c b ∧ Scheduler.Loop.Inv b := by
  obtain ⟨a, ha, he⟩ := rel_reach hn h
  obtain ⟨b, hb, hE, -, Q, L, -, -, hS, -, -⟩ := Scheduler.Whole3.rel_reach hn ha
  exact ⟨a, b, ha, he, br_of he hE hS, (Scheduler.Loop.bound_reach hn hb).1⟩

theorem cpu_id (hn : n ≤ NCPU) (h : Reach prog (init n) c) (k : Fin n) :
    (c.cpu k).id = k.val := (sch2 hn h).ids k

/-- A reference to the CPU's own slot evaluates to its number. -/
theorem ownRef_eval (hn : n ≤ NCPU) (h : Reach prog (init n) c) (k : Fin n)
    {r : Ref} (hr : ownRef (c.cpu k).pc r = true) : r.eval (c.cpu k) = k.val := by
  simp only [ownRef, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hr
  unfold Ref.eval
  rcases hr with hr | ⟨hr, hm⟩
  · rw [hr]; exact cpu_id hn h k
  · rw [hr]
    show (c.cpu k).l "me" = k.val
    simp only [meB, decide_eq_true_eq] at hm
    rw [(sch2 hn h).me k hm, cpu_id hn h k]

/-- Where a switch lands. -/
theorem switch_pc (hn : n ≤ NCPU) (h : Reach prog (init n) c) (k : Fin n)
    (v : Nat) {sa ld : Expr} (hins : prog[(c.cpu k).pc]? = some (Instr.switch sa ld)) :
    ((step prog c k v).cpu k).pc = 393 := by
  obtain ⟨hp, rfl, rfl⟩ := switch_where hins
  rw [step_switch c k v hins]
  simp only [upd_same, swTo, upd_apply, Expr.eval]
  split
  · rw [hp]
  · exact ((sch2 hn h).swEntry k hp).2

/-- The thread a CPU saves or prepares is not the one another is on
its way to resume (scheduler/loop_tso3.lean's `save_apart`, of the
state beneath). -/
theorem save_apart (hn : n ≤ NCPU) (h : Reach prog (init n) c) (i j : Fin n)
    (hij : i ≠ j) {ins : Instr} {e : Expr} (hins : prog[(c.cpu i).pc]? = some ins)
    (hsv : saves? ins = some e) (hj : csB (c.cpu j).pc = true) :
    e.eval (c.cpu i) ≠ (c.cpu j).l "next" := by
  obtain ⟨a, ha, he⟩ := rel_reach hn h
  have hja : Scheduler.Whole3.csB (a.cpu j).pc = true := by
    rw [rel_pc rm he j]
    exact (lpc_c _ ((sch2 hn h).pcLt j)).2.2.2.1 hj
  have hnx := rel_local rm he j (x := "next") (by decide)
  cases ins with
  | switch sa ld =>
    obtain ⟨hp, rfl, -⟩ := switch_where hins
    cases hsv
    have hA : Scheduler.Whole3.prog[(a.cpu i).pc]? =
        some (Instr.switch (.var "cur") (.var "next")) := by
      rw [rel_pc rm he i]; show Scheduler.Whole3.prog[phi (c.cpu i).pc]? = _
      rw [hp]; exact Scheduler.Whole3.entry_is
    have := Scheduler.Whole3.save_apart hn ha i j hij hA rfl hja
    show (c.cpu i).l "cur" ≠ _
    rw [← rel_local rm he i (x := "cur") (by decide), ← hnx]; exact this
  | ctxinit t p =>
    obtain ⟨hp, rfl⟩ := ctxinit_where hins
    cases hsv
    have hA : Scheduler.Whole3.prog[(a.cpu i).pc]? = some (Instr.ctxinit (.var "t") 193) := by
      rw [rel_pc rm he i]; show Scheduler.Whole3.prog[phi (c.cpu i).pc]? = _
      rw [hp, Scheduler.Whole3.prog_eq]; rfl
    have := Scheduler.Whole3.save_apart hn ha i j hij hA rfl hja
    show (c.cpu i).l "t" ≠ _
    rw [← rel_local rm he i (x := "t") (by decide), ← hnx]; exact this
  | _ => simp [saves?] at hsv

/-- A thread's context is on one CPU: two CPUs past their first
instructions do not run the same thread. -/
theorem run_uniq (hn : n ≤ NCPU) (h : Reach prog (init n) c) (i j : Fin n)
    (hi : 2 ≤ (c.cpu i).pc) (hj : 2 ≤ (c.cpu j).pc)
    (hs : run2 (c.cpu i) = run2 (c.cpu j)) : i = j := by
  have hF := sch2 hn h
  rcases hF.runKind i hi with hid | hw
  · rcases hF.runKind j hj with hjd | hjw
    · rw [hs, hjd, hF.ids i, hF.ids j] at hid
      exact (Fin.ext (by omega)).symm
    · rw [← hs, hid, hF.ids i] at hjw
      have := i.isLt
      unfold isWorker at hjw; omega
  · exact hF.ownU i j _ hw (Or.inl rfl) (Or.inl hs.symm)

/-- What a CPU on its way to the switch has chosen: no thread, its
idle thread, or a worker. -/
theorem next_kind (hn : n ≤ NCPU) (h : Reach prog (init n) c) (j : Fin n)
    (hj : csB (c.cpu j).pc = true) :
    (c.cpu j).l "next" = 0 ∨ (c.cpu j).l "next" = j.val + 1 ∨ isWorker ((c.cpu j).l "next") := by
  obtain ⟨a, b, -, -, hB, hI⟩ := loop_of hn h
  obtain ⟨h1, h2, h3⟩ := (lpc_c _ ((sch2 hn h).pcLt j)).2.2.1 hj
  have hpj : 41 ≤ (b.cpu j).pc ∧ (b.cpu j).pc ≤ 90 := by rw [hB.pc j]; exact ⟨h1, h2⟩
  have := (hI.cpu j).nextKind hpj
  rw [hB.nxt j h3, hI.ids j] at this
  exact this

/-- Nor is the thread one CPU runs the thread another has claimed and
is on its way to switch to. -/
theorem run_ne_next (hn : n ≤ NCPU) (h : Reach prog (init n) c) (i j : Fin n)
    (hij : i ≠ j) (hi : 2 ≤ (c.cpu i).pc) (hj : csB (c.cpu j).pc = true) :
    run2 (c.cpu i) ≠ (c.cpu j).l "next" := by
  have hF := sch2 hn h
  have hpk : pk2 (c.cpu j) ((c.cpu j).l "next") := by
    simp only [csB, decide_eq_true_eq] at hj
    exact ⟨rfl, Or.inr (by omega)⟩
  intro heq
  rcases hF.runKind i hi with hid | hw
  · rcases next_kind hn h j hj with h0 | hidle | hwj
    · rw [h0] at heq; rw [heq] at hid; omega
    · rw [hidle, hid, hF.ids i] at heq
      exact hij (Fin.ext (by omega))
    · rw [← heq, hid, hF.ids i] at hwj
      have := i.isLt
      unfold isWorker at hwj; omega
  · exact hij (hF.ownU i j _ hw (Or.inl rfl) (heq ▸ Or.inr (Or.inl hpk)))

/-- After the switch, until `sched_finish` has read the slot, the
thread a CPU runs is the `next` its control block records. -/
theorem run_next (hn : n ≤ NCPU) (h : Reach prog (init n) c) (k : Fin n)
    (hp : 393 ≤ (c.cpu k).pc ∧ (c.cpu k).pc ≤ 400) :
    run2 (c.cpu k) = c.g "next" k.val := by
  obtain ⟨a, b, -, -, hB, hI⟩ := loop_of hn h
  have hlt := (sch2 hn h).pcLt k
  have hpb : 91 ≤ (b.cpu k).pc ∧ (b.cpu k).pc ≤ 117 := by
    rw [hB.pc k]; exact (lpc_c _ hlt).1 hp
  have := (hI.cpu k).runNext hpb
  rw [run2_br hB k hlt, hI.ids k, hB.word "next" _ (by decide) (by decide)] at this
  exact this

/-- At the switch the slot is the local. -/
theorem next_slot (hn : n ≤ NCPU) (h : Reach prog (init n) c) (k : Fin n)
    (hp : (c.cpu k).pc = 392) : c.g "next" k.val = (c.cpu k).l "next" := by
  obtain ⟨a, b, -, -, hB, hI⟩ := loop_of hn h
  have hlt := (sch2 hn h).pcLt k
  have hpb : (b.cpu k).pc = 90 := by rw [hB.pc k]; exact (lpc_c _ hlt).2.1 hp
  have h3 := ((lpc_c _ hlt).2.2.1 (by rw [hp]; decide)).2.2
  have := (hI.cpu k).nextSlot (by omega)
  rw [hI.ids k, hB.word "next" _ (by decide) (by decide), hB.nxt k h3] at this
  exact this

theorem run2_self {c : Cpu} (h : c.pc ≠ 393 ∧ c.pc ≠ 394) : run2 c = c.l "self" := by
  unfold run2; split
  · rename_i hh; exact absurd hh.1 (by omega)
  · rfl

/-- A non-draining step inside a window does not change which thread
the CPU runs. -/
theorem run2_step (hn : n ≤ NCPU) (h : Reach prog (init n) c) (k : Fin n)
    (v : Nat) {ins : Instr} (hins : prog[(c.cpu k).pc]? = some ins)
    (hs : ∀ a b, ins ≠ Instr.switch a b) (hW : Wb (c.cpu k).pc = true)
    (hdr : ins.drains = false) (hsb : selfB ((step prog c k v).cpu k).pc = true) :
    run2 ((step prog c k v).cpu k) = run2 (c.cpu k) := by
  have hmem := step_pc_mem (prog := prog) c k v hins hs
  obtain ⟨hpc, hdef⟩ := into_self hins hW hdr hs hmem hsb
  by_cases h393 : (c.cpu k).pc = 393
  · -- the test of `fresh`: the slot names the thread on both sides
    have hi : ins = .br (.eq (.var "fresh") (.lit 1)) 397 := by
      have : prog[(c.cpu k).pc]? = some (.br (.eq (.var "fresh") (.lit 1)) 397) := by
        rw [h393, at_same (by omega) (by omega)]; exact Life2.at_393
      rw [this] at hins; exact (Option.some.inj hins).symm
    subst hi
    have hp' : 393 ≤ ((step prog c k v).cpu k).pc ∧ ((step prog c k v).cpu k).pc ≤ 400 := by
      simp [Instr.nextPcs] at hmem
      omega
    rw [run_next hn (Reach.next k v h) k hp', run_next hn h k (by omega)]
    exact step_g_frame prog c k v hins (fun r hr => by simp [Instr.wref?] at hr)
  by_cases h394 : (c.cpu k).pc = 394
  · have hi : ins = .assign "self" (.var "t") := by
      have : prog[(c.cpu k).pc]? = some (.assign "self" (.var "t")) := by
        rw [h394, at_same (by omega) (by omega)]; exact Life2.at_394
      rw [this] at hins; exact (Option.some.inj hins).symm
    subst hi
    have hp' : 393 ≤ ((step prog c k v).cpu k).pc ∧ ((step prog c k v).cpu k).pc ≤ 400 := by
      simp [Instr.nextPcs] at hmem
      omega
    rw [run_next hn (Reach.next k v h) k hp', run_next hn h k (by omega)]
    exact step_g_frame prog c k v hins (fun r hr => by simp [Instr.wref?] at hr)
  have hl := land hins hs h393 hmem
  rw [run2_self hl, run2_self ⟨h393, h394⟩]
  rcases hdef with hdef | h7 | h
  · exact step_keeps_local prog c k v hins hs hdef
  · -- the read of `current`: it is `self` already
    have hcur := (sched hn h).cur k (by unfold inWork; omega)
    have hid := cpu_id hn h k
    rw [step_same (by omega) (by omega)]
    sstep h7 7
    simp [hid, hcur]
  · exact absurd h h394

end sc

/-! ## The stable sets -/

/-- What a CPU may plainly load before it drains: its own control
block, registers and owner; inside an insert the head and the tail of
its FIFO; the words of the thread it runs; on the way to the switch,
those of the thread it has claimed and will resume, since the window
runs on across the switch into that thread's work; and inside a
section of the cache's lock, the cache's count. -/
def Stab (s : Sys n) (j : Fin n) (w : String) (x : Nat) : Prop :=
  (percpu w = true ∧ x = j.val) ∨
  (insB (s.cpu j).pc = true ∧ (w = "qhead" ∨ w = "qtail") ∧ x = (s.cpu j).l "ei") ∨
  (selfB (s.cpu j).pc = true ∧ isPT w = true ∧ x = run2 (s.cpu j)) ∨
  (csB (s.cpu j).pc = true ∧ isPT w = true ∧ x = (s.cpu j).l "next") ∨
  (cacheB (s.cpu j).pc = true ∧ w = "cfree" ∧ x = 0)

/-- The context a CPU may resume before it drains: `next`, on the way
to the switch. -/
def CStab (s : Sys n) (j : Fin n) (t : Nat) : Prop :=
  csB (s.cpu j).pc = true ∧ t = (s.cpu j).l "next"

/-- A write to a word of a thread is not to the thread another CPU
runs or has claimed. -/
theorem pt_apart (hn : n ≤ NCPU) {s : Sys n} (hr : Reach prog (init n) s) (i j : Fin n)
    (hij : i ≠ j) {ins : Instr} {r : Ref} (hins : prog[(s.cpu i).pc]? = some ins)
    (hrf : ins.wref? = some r) (hw : isPT r.name = true) :
    (selfB (s.cpu j).pc = true → r.eval (s.cpu i) ≠ run2 (s.cpu j)) ∧
    (csB (s.cpu j).pc = true → r.eval (s.cpu i) ≠ (s.cpu j).l "next") := by
  have hF := sch2 hn hr
  obtain ⟨hL, hT, -⟩ := inv_reach hn hr
  have hpkj : csB (s.cpu j).pc = true → pk2 (s.cpu j) ((s.cpu j).l "next") := fun hcs => by
    simp only [csB, decide_eq_true_eq] at hcs
    exact ⟨rfl, Or.inr (by omega)⟩
  rcases write_pt hins hrf hw with ⟨hwb, hidx⟩ | ⟨hrb, hidx⟩
  · -- the work's, of the thread the writer runs
    simp only [workB, decide_eq_true_eq] at hwb
    have hev : r.eval (s.cpu i) = run2 (s.cpu i) := by
      rw [run2_self (by omega)]; unfold Ref.eval; rw [hidx]; rfl
    rw [hev]
    refine ⟨fun hsb e => ?_, fun hcs => run_ne_next hn hr i j hij (by omega) hcs⟩
    simp only [selfB, decide_eq_true_eq] at hsb
    exact hij (run_uniq hn hr i j (by omega) (by omega) e)
  · have hev : r.eval (s.cpu i) = (s.cpu i).l "ct" := by unfold Ref.eval; rw [hidx]; rfl
    rw [hev]
    rcases hrb with hrb | hfb
    · -- the reset's, of a record no CPU owns
      simp only [resetB, decide_eq_true_eq] at hrb
      have hct := (hT.cpu i).ctrz (by simp [keyG, tcls]; omega)
      simp [keyG, tL] at hct
      have hno := (recycle_published hn hr i (by omega)).2.2.2.2.1
      rw [hct]
      exact ⟨fun _ e => hno j (Or.inl e.symm), fun hcs e => hno j (Or.inr (Or.inl (e ▸ hpkj hcs)))⟩
    · -- the maker's, of a record firmly in its hand
      simp only [forkB, decide_eq_true_eq] at hfb
      have hcw := (hT.cpu i).ctW (by simp [keyG, tcls]; omega)
      have hcn := (hT.cpu i).ctN (by simp [keyG, tcls]; omega)
      simp [keyG, tL] at hcw hcn
      have hw' : isWorker ((s.cpu i).l "ct") := by rw [isWorker_iff]; omega
      have hfirm : firm (s.cpu i) ((s.cpu i).l "ct") := Or.inl ⟨Or.inr (by omega), rfl⟩
      have hblk := (firm_blocked hn hr hw' hfirm).2.1
      refine ⟨fun hsb e => ?_, fun hcs e => ?_⟩
      · simp only [selfB, decide_eq_true_eq] at hsb
        rcases hF.runKind j (by omega) with hid | _
        · rw [e, hid, hF.ids j] at hw'
          have := j.isLt
          unfold isWorker at hw'; omega
        · have := hF.ownS j _ hw' (Or.inl e.symm)
          rw [hblk] at this
          simp [BLOCKED, RUNNING] at this
      · have := hF.ownS j _ hw' (Or.inr (Or.inl (e ▸ hpkj hcs)))
        rw [hblk] at this
        simp [BLOCKED, RUNNING] at this

theorem stable (hn : n ≤ NCPU) :
    Switch.Stable (n := n) prog (fun pc => Wb pc = true) Stab CStab where
  resume := by
    intro s hr k v sa ld hins
    rw [switch_pc hn hr k v hins]; decide
  load := by
    intro s hr k x r hins hW
    rcases load_where hins hW with ⟨hp, ho⟩ | ⟨hin, hw, hidx⟩ | ⟨hwb, hw, hidx⟩ | ⟨hc, rfl⟩
    · exact Or.inl ⟨hp, ownRef_eval hn hr k ho⟩
    · refine Or.inr (Or.inl ⟨hin, hw, ?_⟩)
      unfold Ref.eval; rw [hidx]; rfl
    · simp only [workB, decide_eq_true_eq] at hwb
      refine Or.inr (Or.inr (Or.inl ⟨by simp [selfB]; omega, hw, ?_⟩))
      rw [run2_self (by omega)]; unfold Ref.eval; rw [hidx]; rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hc, rfl, rfl⟩)))
  own := by
    intro s hr k v ins hins hW hdr w x hst
    rcases hst with hst | ⟨hin, hw, hx⟩ | ⟨hsb, hw, hx⟩ | ⟨hcs, hw, hx⟩ | ⟨hcb, hw, hx⟩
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
        refine Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hp]; decide, hw, ?_⟩)))
        rw [hx, run_next hn (Reach.next k v hr) k (by rw [switch_pc hn hr k v hins]; omega),
          ← next_slot hn hr k hp]
        exact step_g_frame prog s k v hins (fun r hrf => by simp [Instr.wref?] at hrf)
      · have hs : ∀ a b, ins ≠ Instr.switch a b := fun a b hh => hsw ⟨a, b, hh⟩
        obtain ⟨hpc, -⟩ := into_self hins hW hdr hs (step_pc_mem s k v hins hs) hsb
        refine Or.inr (Or.inr (Or.inl ⟨hpc, hw, ?_⟩))
        rw [hx]; exact run2_step hn hr k v hins hs hW hdr hsb
    · by_cases hsw : ∃ a b, ins = Instr.switch a b
      · obtain ⟨a, b, rfl⟩ := hsw
        rw [switch_pc hn hr k v hins] at hcs
        exact absurd hcs (by decide)
      · have hs : ∀ a b, ins ≠ Instr.switch a b := fun a b hh => hsw ⟨a, b, hh⟩
        obtain ⟨hpc, hdef, -⟩ := into_cs hins hW hdr hs (step_pc_mem s k v hins hs) hcs
        refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hpc, hw, ?_⟩)))
        rw [hx, step_keeps_local prog s k v hins hs hdef]
    · by_cases hsw : ∃ a b, ins = Instr.switch a b
      · obtain ⟨a, b, rfl⟩ := hsw
        rw [switch_pc hn hr k v hins] at hcb
        exact absurd hcb (by decide)
      · have hs : ∀ a b, ins ≠ Instr.switch a b := fun a b hh => hsw ⟨a, b, hh⟩
        exact Or.inr (Or.inr (Or.inr (Or.inr
          ⟨into_cache hins hW hdr hs (step_pc_mem s k v hins hs) hcb, hw, hx⟩)))
  other := by
    intro s _ k j v hjk w x hst
    unfold Stab at hst ⊢
    rw [step_cpu_ne (prog := prog) s k j v hjk]
    exact hst
  apart := by
    intro s hr i j hij ins r hins hrf hst
    rcases hst with
      ⟨hp, hx⟩ | ⟨hin, hw, hx⟩ | ⟨hsb, hw, hx⟩ | ⟨hcs, hw, hx⟩ | ⟨hcb, hw, hx⟩
    · -- a per-CPU word: the writer's own slot, and it is not CPU j
      have := ownRef_eval hn hr i (write_percpu hins hrf hp)
      rw [this] at hx
      exact hij (Fin.ext hx)
    · -- a head or a tail: two sections are of two queues
      obtain ⟨a, ha, he⟩ := rel_reach hn hr
      obtain ⟨b, -, -, -, Q, L, hJ, -⟩ := Scheduler.Whole3.rel_reach hn ha
      have hlt := (sch2 hn hr).pcLt
      have hinA : Scheduler.Whole3.insB (a.cpu j).pc = true := by
        rw [rel_pc rm he j]; exact (lpc_c _ (hlt j)).2.2.2.2 hin
      simp only [Scheduler.Whole3.insB, decide_eq_true_eq] at hinA
      have hcj : crIdx (a.cpu j) ((a.cpu j).l "ei") := (hJ.cpu j).cr_ei hinA
      rcases write_queue hins hrf hw with ⟨hpi, hidx⟩ | ⟨hpi, hidx⟩
      · have hpiA : Scheduler.Whole3.insB (a.cpu i).pc = true := by
          rw [rel_pc rm he i]; exact (lpc_c _ (hlt i)).2.2.2.2 hpi
        simp only [Scheduler.Whole3.insB, decide_eq_true_eq] at hpiA
        have hci : crIdx (a.cpu i) ((a.cpu i).l "ei") := (hJ.cpu i).cr_ei hpiA
        have hev : r.eval (s.cpu i) = (s.cpu i).l "ei" := by unfold Ref.eval; rw [hidx]; rfl
        rw [hev, ← rel_local rm he i (x := "ei") (by decide),
          ← rel_local rm he j (x := "ei") (by decide)] at hx
        exact hJ.cr_ne hij hci hcj hx
      · have hpA : (a.cpu i).pc = 149 := by
          rw [rel_pc rm he i]; show phi (s.cpu i).pc = 149; rw [hpi]; decide
        have hci : crIdx (a.cpu i) ((a.cpu i).l "pi") :=
          ((hJ.cpu i).fnd (Or.inr (Or.inr hpA))).cr (by omega)
        have hev : r.eval (s.cpu i) = (s.cpu i).l "pi" := by unfold Ref.eval; rw [hidx]; rfl
        rw [hev, ← rel_local rm he i (x := "pi") (by decide),
          ← rel_local rm he j (x := "ei") (by decide)] at hx
        exact hJ.cr_ne hij hci hcj hx
    · -- a word of the thread CPU j runs
      exact (pt_apart hn hr i j hij hins hrf hw).1 hsb hx
    · exact (pt_apart hn hr i j hij hins hrf hw).2 hcs hx
    · -- the cache's count: the writer is inside a section, and so is CPU j
      obtain ⟨-, -, hC⟩ := inv_reach hn hr
      simp only [cacheB, decide_eq_true_eq] at hcb
      have hi : inCache (s.cpu i).pc := by
        rcases write_cfree hins hrf hw with h | h <;> (unfold inCache; omega)
      exact hij (hC.mutex hi (by unfold inCache; omega))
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
theorem excl (hn : n ≤ NCPU) : Excl prog n := by
  intro s hr i j hij sa ld hinsj ins e hins hsv
  obtain ⟨hp, -, rfl⟩ := switch_where hinsj
  exact save_apart hn hr i j hij hins hsv (by rw [hp]; decide)

/-! ## The theorems under TSO -/

section tso
variable {F : SysF n}

/-- **Every state the machine reaches on this program has an
SC-reachable drained view**, with a switch's save in the buffer. -/
theorem life_view (hn : n ≤ NCPU) (h : ReachF prog (initF n) F) :
    Reach prog (init n) F.view :=
  switch_view windows (stable hn) h

/-- A CPU outside the windows has nothing pending. -/
theorem life_buffers (hn : n ≤ NCPU) (h : ReachF prog (initF n) F) (j : Fin n)
    (hj : Wb (F.cpu j).pc = false) : F.buf j = [] :=
  switch_tso_empty windows (stable hn) h j (by simp [hj])

/-- Memory and the context table, with the buffers as they are, are
those of an SC-reachable state in which every CPU with nothing pending
is as it is here. -/
theorem life_mem (hn : n ≤ NCPU) (h : ReachF prog (initF n) F) :
    ∃ s : Sys n, Reach prog (init n) s ∧ s.g = F.g ∧ s.ctx = F.ctx ∧
      ∀ j, F.buf j = [] → s.cpu j = F.cpu j :=
  switch_tso_mem windows (stable hn) h

/-- A CPU at the switch is not about to resume a thread whose save is
still in another CPU's buffer. -/
theorem resume_saved (hn : n ≤ NCPU) (h : ReachF prog (initF n) F) (i j : Fin n)
    (hij : i ≠ j) (hp : (F.cpu j).pc = 392) (cx : Ctxt) :
    Ent.sv ((F.cpu j).l "next") cx ∉ F.buf i := by
  have hins : prog[(F.cpu j).pc]? = some (Instr.switch (.var "cur") (.var "next")) := by
    rw [hp, at_same (by omega) (by omega)]; exact Life2.at_392
  exact no_stale_load windows (stable hn) (excl hn) h i j hij hins cx

end tso

/-- info: 'Threads.Life2.P2.life_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms life_view

/-- info: 'Threads.Life2.P2.resume_saved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms resume_saved

end Threads.Life2.P2
