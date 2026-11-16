-- Copyright 2026 Pebblebed Management Company, LLC.
import threads.life2
import threads.thread_life_inv

/-!
# threads/life2_inv.lean

The key of threads/life2.lean's program: what threads/
thread_life_inv.lean's invariant reads of a CPU here, and the
instructions that cannot change it.

thread_life_inv.lean's `LL (G) (κ : Fin n → Key)` and every lemma
after it are stated of memory and of a `Key` per CPU, with no program
in sight. This module gives the `Key` of a CPU of life2.lean's
program (`key2`), so that `L2 s := LL (gR s.g) (fun c => key2 (s.cpu
c))` is the lifetime invariant of this program, and proves that an
instruction that touches nothing the key reads keeps it
(`neutral_step2`), with the table of those instructions checked on
the program text (`tblN2`, `coverN2`): of the 449 instructions, the
ones left (`Xpcs2`) are what the step theorem argues by name.

The roles. `rp` is thread_life.lean's pc inside thread_reap and the
exit's push: p - 13 at 23..37; 25 at 38..42 (thread_free: the reset,
its `dead` store at 42); 26 at 43..69 (the cache's push and the
live count's drop; 69 is `rz = rn`); p - 43 at 70..78; p - 146 at
the exit's 190..200; 55 at 201..203 (the exit's choices of the
loop's arms); 0 elsewhere. There is one copy of `schedule`, so an
exiting thread is known in it by its
role: `ex` is 193..203, or 207..382 with the local `role` 6 and
`self` not the CPU's idle thread; `st` is 214..378 and `pst` 389..382
with the same condition. `pub`, `a24` and `a25` are
thread_life_inv.lean's formulas on loop.lean's pc,
`Scheduler.Whole3.phi (phi p)`.

So the key reads the pc only through its classes (`pcc`), and the
locals `role`, `self` and the CPU's id beside thread_life_inv.lean's
`readL`; `neutral2` is thread_life_inv.lean's `neutral` with `role`
among the locals not written and the classes for the pc's.

Checked on executions before it was proved of anything: `LL` read
through `key2` holds after every step of 40 of threads/life2_sim.py's
runs (98 exits, 92 frees, 85 records recycled), and fails with the
role dropped from `ex` or with `pst` begun at 388.

What is proved here is the key and the frame; the step theorem of
`L2` (PLAN.md, S4's grain (4)) is not. A note for it: at 38..42 the
key reads the record as `rz` (thread_life.lean's thread_free(rz))
and the instructions name it `ct`; `ct = rz` there (38's assignment)
is not a clause of `LL`, so the step theorem carries it beside.
-/

set_option warningAsError true

namespace Threads.Life2
open Model
open Threads.Life (Key PcK LL readW readL gR wword? wlocal? set_gR exec_gR upd_key)

variable {n : Nat}

/-! ## The key -/

/-- loop.lean's pc of this program's pc `p`. -/
def lpc (p : Nat) : Nat := Scheduler.Whole3.phi (phi p)

/-- thread_life.lean's pc inside thread_reap and the exit's push. -/
def rp2 (p : Nat) : Nat :=
  if 23 ≤ p ∧ p ≤ 37 then p - 13
  else if 38 ≤ p ∧ p ≤ 42 then 25
  else if 43 ≤ p ∧ p ≤ 69 then 26
  else if 70 ≤ p ∧ p ≤ 78 then p - 43
  else if 190 ≤ p ∧ p ≤ 200 then p - 146
  else if 201 ≤ p ∧ p ≤ 203 then 55
  else 0

/-- The classes of a pc the key reads. -/
structure PcC where
  rp : Nat
  /-- In the exit, from the mark to the call of `schedule`. -/
  ex0 : Bool
  /-- In `schedule` up to the switch, where an exiting thread is. -/
  exL : Bool
  stL : Bool
  pstL : Bool
  pub : Bool
  a24 : Bool
  a25 : Bool
  deriving DecidableEq

def pcc (p : Nat) : PcC :=
  { rp := rp2 p,
    ex0 := decide (193 ≤ p ∧ p ≤ 203),
    exL := decide (207 ≤ p ∧ p ≤ 392),
    stL := decide (214 ≤ p ∧ p ≤ 388),
    pstL := decide (389 ≤ p ∧ p ≤ 392),
    pub := decide ((91 ≤ lpc p ∧ lpc p ≤ 100) ∨ lpc p = 103 ∨ lpc p = 108 ∨ lpc p = 109),
    a24 := decide (lpc p = 24),
    a25 := decide (lpc p = 25) }

/-- The CPU is an exiting thread's, by its role. -/
def exiting (c : Cpu) : Bool := decide (c.l "role" = 6 ∧ c.l "self" ≠ c.id + 1)

def kpc2 (c : Cpu) : PcK :=
  { rp := (pcc c.pc).rp,
    ex := (pcc c.pc).ex0 || ((pcc c.pc).exL && exiting c),
    st := (pcc c.pc).stL && exiting c,
    pst := (pcc c.pc).pstL && exiting c,
    pub := (pcc c.pc).pub,
    a24 := (pcc c.pc).a24,
    a25 := (pcc c.pc).a25 }

/-- What the invariant reads of a CPU of this program. -/
def key2 (c : Cpu) : Key :=
  { k := kpc2 c, id := c.id, l := fun x => if readL x then c.l x else 0 }

/-- The lifetime invariant of this program. -/
def L2 (s : Sys n) : Prop := LL (gR s.g) (fun c => key2 (s.cpu c))

/-! ## Steps that touch nothing the key reads -/

def neutral2 (p : Nat) (ins : Instr) : Bool :=
  ins.plain &&
  (match wword? ins with | some w => !readW w | none => true) &&
  (match wlocal? ins with | some x => !readL x && x != "role" | none => true) &&
  (ins.succs p).all (fun q => decide (pcc q = pcc p))

theorem exec_key2 {g : Store} {c : Cpu} {v : Nat} {ins : Instr} (hp : ins.plain = true)
    (h : ∀ x, wlocal? ins = some x → readL x = false ∧ x ≠ "role")
    (hs : ∀ q ∈ ins.succs c.pc, pcc q = pcc c.pc) : key2 (execInstr g c v ins).2 = key2 c := by
  have hpc := hs _ (exec_pc_succs g c v hp)
  have hl : (fun y => if readL y = true then (execInstr g c v ins).2.l y else 0) =
      (fun y => if readL y = true then c.l y else 0) := by
    cases ins <;> simp only [execInstr, wlocal?, Option.some.injEq, forall_eq'] at h ⊢ <;>
      first
      | rfl
      | exact upd_key h.1 _
  have hself : (execInstr g c v ins).2.l "self" = c.l "self" := by
    have := congrFun hl "self"
    simpa [readL] using this
  have hrole : (execInstr g c v ins).2.l "role" = c.l "role" := by
    cases ins <;> simp only [execInstr, wlocal?, Option.some.injEq, forall_eq'] at h ⊢ <;>
      first
      | rfl
      | exact upd_ne _ _ _ _ (Ne.symm h.2)
  have hex : exiting (execInstr g c v ins).2 = exiting c := by
    simp only [exiting, hself, hrole, exec_id]
  simp only [key2, kpc2, hpc, hex, exec_id, hl]

theorem L2_congr {s s' : Sys n} (hg : gR s'.g = gR s.g)
    (hk : ∀ c, key2 (s'.cpu c) = key2 (s.cpu c)) (h : L2 s) : L2 s' := by
  unfold L2 at h ⊢
  rw [hg, funext hk]; exact h

/-- A neutral instruction keeps the invariant. -/
theorem neutral_step2 {s : Sys n} {k : Fin n} {v : Nat} {ins : Instr}
    (hins : prog[(s.cpu k).pc]? = some ins) (hn : neutral2 (s.cpu k).pc ins = true)
    (h : L2 s) : L2 (step prog s k v) := by
  simp only [neutral2, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hn
  obtain ⟨⟨⟨hpl, hw⟩, hl⟩, hs⟩ := hn
  rw [step_plain hins hpl]
  refine L2_congr ?_ ?_ h
  · refine exec_gR ?_
    intro w e; rw [e] at hw; simpa using hw
  · intro c
    by_cases hck : c = k
    · subst hck
      simp only [upd_same]
      refine exec_key2 hpl ?_ hs
      intro x e; rw [e] at hl
      simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at hl
      exact hl
    · simp only [upd_ne _ _ _ _ hck]

/-! ## The table -/

def allAt2 (f : Nat → Instr → Bool) (ps : List Nat) : Bool :=
  ps.all fun p => match progL[p]? with
    | some i => f p i
    | none => false

theorem allAt2_mem {f : Nat → Instr → Bool} {ps : List Nat} (h : allAt2 f ps = true) {p : Nat}
    (hp : p ∈ ps) : ∃ ins, prog[p]? = some ins ∧ f p ins = true := by
  have := List.all_eq_true.1 h p hp
  rw [prog_eq]
  revert this
  cases progL[p]? with
  | none => simp
  | some i => exact fun hf => ⟨i, rfl, hf⟩

/-- The pcs whose instruction is not neutral, by evaluation. -/
def leftPcs : List Nat :=
  (List.range 449).filter fun p => match progL[p]? with
    | some i => !neutral2 p i
    | none => true

/-- The pcs the step theorem argues by name: thread_reap from its
flag's exchange (22..37, 42, 69..78), the cache's link stores (51,
105), the exit (189..200, 203) and the enrolment's branch (204, 206),
the writes of `self` (1, 7, 394) and `role` (20), and of the
scheduler's instructions those that write the state word, `st` or
`t`, record the thread switched from, switch, branch into or out of
an exiting thread's classes, or branch in sched_finish. -/
def Xpcs2 : List Nat :=
  [1, 3, 7, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 42, 51, 69,
   70, 71, 72, 73, 74, 75, 76, 77, 78, 105, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198,
   199, 200, 203, 204, 206, 208, 209, 212, 213, 223, 224, 225, 228, 259, 308, 356, 386, 387,
   388, 392, 394, 402, 405, 434, 439]

def Npcs2 : List Nat := (List.range 449).filter (fun p => !Xpcs2.contains p)

set_option maxRecDepth 100000 in
/-- The list is exactly what evaluation leaves: 68 pcs. -/
theorem left_eq : leftPcs = Xpcs2 := by decide +kernel

theorem left_length : Xpcs2.length = 68 := by decide

set_option maxRecDepth 100000 in
theorem tblN2 : allAt2 neutral2 Npcs2 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem coverN2 : ∀ p, p < 449 → p ∈ Npcs2 ∨ p ∈ Xpcs2 := by decide +kernel

/-- **The frame of the key.** A CPU at any of the 381 pcs outside
`Xpcs2` keeps the lifetime invariant. -/
theorem neutral_pc2 {s : Sys n} {k : Fin n} {v : Nat} (hN : (s.cpu k).pc ∈ Npcs2)
    (h : L2 s) : L2 (step prog s k v) := by
  obtain ⟨ins, hins, hn⟩ := allAt2_mem tblN2 hN
  exact neutral_step2 hins hn h

/-- info: 'Threads.Life2.neutral_pc2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms neutral_pc2

end Threads.Life2
