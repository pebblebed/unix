-- Copyright 2026 Pebblebed Management Company, LLC.
import scheduler.runqueue2_thm
import model.Havoc

/-!
# scheduler/runqueue2_h.lean

The requeue's first read of `qof[t]`, as a read of any value
(model/Havoc.lean). sched_requeue reads `qof[t]` with no lock, to
learn which queue's lock to take, and reads it again under that lock
before it acts. The first read is a plain load of a word other CPUs
write, made with the caller's stores possibly pending, and nothing
is right or wrong about what it returns: 0 and the requeue returns
0; anything else and it takes that queue's lock and looks again.

`progH` is `prog` with that load (pc 6) replaced by a `choose` below
`NQUEUES + 1`. Two things are proved here.

* The invariant of scheduler/runqueue2_inv.lean holds of every state
  `progH` reaches under SC (`inv_reachH`). The step at pc 6 uses
  nothing about the value, and every other step is `prog`'s.
* Every state `prog` reaches under x86-TSO, `progH` reaches under
  x86-TSO (`reachT_havoc`). The bound a `choose` needs is that the
  value read is at most `NQUEUES`, and that is true of every value of
  `qof`, in memory or pending in a buffer, in every TSO state `prog`
  reaches (`qof_le_tso`): the only stores to `qof` write 0 or
  `q + 1`, and `q` is below `NQUEUES` wherever it is stored, being
  chosen below it (the enqueue) or one less than a value read from
  `qof` (the requeue).

The bound comes from an invariant and the simulation carries it; no
instruction and no semantics is added to the language. The reason is
that `choose` is already the model's read of any value, and
time/callout.lean's unlocked peek is written with it, so the two
agree; what `choose` lacks is only the range, and here the range is
a fact.

scheduler/runqueue2_tso.lean applies model/Lag.lean to `progH`.
-/

set_option warningAsError true

namespace Scheduler.RunQueue2
open Model

variable {n : Nat}

/-! ## The program with the first read free -/

/-- The loads read as any value: the requeue's first read of
`qof[t]`, below `NQUEUES + 1`. -/
def Hq (pc : Nat) : Option Nat := if pc = 6 then some (NQUEUES + 1) else none

/-- `prog` with the requeue's first read a read of any value. -/
def progH : List Instr := havoc Hq prog

theorem progH_at6 : progH[6]? = some (.choose "on" (.lit (NQUEUES + 1))) := by
  rw [progH, havoc_getElem?, prog_eq]; rfl

theorem inv_stepH (s : Sys n) (k : Fin n) (v : Nat) (h : Inv s) : Inv (step progH s k v) := by
  by_cases hp : (s.cpu k).pc = 6
  · have e : step progH s k v =
        { s with cpu := upd s.cpu k { s.cpu k with pc := 7, l := upd (s.cpu k).l "on" (if v < 17 then v else 0) } } := by
      simp [step, hp, progH_at6, execInstr, Expr.eval, NQUEUES] <;> rfl
    rw [e]; local_step k h hp
  · have e : step progH s k v = step prog s k v :=
      step_havoc prog s k v (by simp [Hq, hp])
    rw [e]; exact inv_step s k v h

/-- The invariant holds of every state `progH` reaches. -/
theorem inv_reachH {s : Sys n} (h : Reach progH (init n) s) : Inv s :=
  Reach.inv (inv_init n) (fun s k v hs => inv_stepH s k v hs) h

/-! ## Every value of `qof` is in range, under TSO -/

/-- The locals a value of `qof` is made from, in range: the first read
(`on`, pcs 7 to 11, not 0 at 11) and the queue (`q`, in the requeue
from 12 and in the enqueue from 118). Pc 10 follows a jump and is no
branch's target. -/
def LQ (c : Cpu) : Prop :=
  c.pc ≠ 10 ∧ ((7 ≤ c.pc ∧ c.pc ≤ 11) → c.l "on" ≤ NQUEUES) ∧ (c.pc = 11 → c.l "on" ≠ 0) ∧
  ((12 ≤ c.pc ∧ c.pc ≤ 59) → c.l "q" < NQUEUES) ∧ ((118 ≤ c.pc ∧ c.pc ≤ 138) → c.l "q" < NQUEUES)

/-- A store that is one of two, both in range at a word. -/
theorem ite_store_le {p : Prop} {inst : Decidable p} {f g : Store} {A : String} {τ N : Nat}
    (hf : f A τ ≤ N) (hg : g A τ ≤ N) : (@ite Store p inst f g) A τ ≤ N := by
  cases inst with
  | isTrue h => simpa [h] using hf
  | isFalse h => simpa [h] using hg

theorem choose_lt (w : Nat) : (if w < 16 then w else 0) < 16 := by
  by_cases h : w < 16 <;> simp [h]

/-- One instruction of `prog` at a known pc keeps the range. -/
macro "rng_step" hp:ident hins:ident hL:ident hg:ident hb:ident : tactic =>
  `(tactic| (
      simp [prog_eq, $hp:ident] at $hins:ident
      subst $hins
      have hrd := fun i => bufRead_le $hg $hb i
      have hdr := bufDrain_le $hg $hb
      refine ⟨?_, ?_, ?_⟩
      · (simp [LQ, execT, Expr.eval, Ref.eval, Ref.at, Cond.eval, NQUEUES, $hp:ident,
               upd_apply] at $hL:ident ⊢) <;>
          first | omega | exact hrd _ | exact choose_lt _ | (split <;> omega) | (simp_all; done)
      · intro τ
        (simp [execT, Expr.eval, Ref.eval, Ref.at, Store.set_def]) <;>
          first | exact $hg τ | exact hdr τ
                | exact ite_store_le (by simp [Store.set_def]; exact hdr τ) (hdr τ)
      · intro e he
        (simp [execT, Expr.eval, Ref.eval, Ref.at] at he) <;>
          first | exact $hb e he
                | (rcases he with he | he
                   · exact $hb e he
                   · subst he; (simp [LQ, NQUEUES, $hp:ident] at $hL:ident ⊢) <;>
                       first | omega | (simp_all; done))))

set_option maxRecDepth 4000 in
theorem range_step_0_24 (g : Store) (b : Buf) (c : Cpu) (v : Nat) (ins : Instr)
    (hins : prog[c.pc]? = some ins) (hL : LQ c) (hg : ∀ τ, g "qof" τ ≤ NQUEUES)
    (hb : ∀ e, e ∈ b → e.1 = "qof" → e.2.2 ≤ NQUEUES)
    (hlo : 0 ≤ c.pc) (hhi : c.pc < 24) :
    LQ (execT g b c v ins).2.2 ∧ (∀ τ, (execT g b c v ins).1 "qof" τ ≤ NQUEUES) ∧
    (∀ e, e ∈ (execT g b c v ins).2.1 → e.1 = "qof" → e.2.2 ≤ NQUEUES) := by
  have hL := hL
  rcases (by omega :
      c.pc = 0 ∨ c.pc = 1 ∨ c.pc = 2 ∨ c.pc = 3 ∨ c.pc = 4 ∨ c.pc = 5 ∨ c.pc = 6 ∨ c.pc = 7 ∨
      c.pc = 8 ∨ c.pc = 9 ∨ c.pc = 10 ∨ c.pc = 11 ∨ c.pc = 12 ∨ c.pc = 13 ∨ c.pc = 14 ∨ c.pc = 15 ∨
      c.pc = 16 ∨ c.pc = 17 ∨ c.pc = 18 ∨ c.pc = 19 ∨ c.pc = 20 ∨ c.pc = 21 ∨ c.pc = 22 ∨ c.pc = 23) with
    hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp
  all_goals rng_step hp hins hL hg hb

set_option maxRecDepth 4000 in
theorem range_step_24_48 (g : Store) (b : Buf) (c : Cpu) (v : Nat) (ins : Instr)
    (hins : prog[c.pc]? = some ins) (hL : LQ c) (hg : ∀ τ, g "qof" τ ≤ NQUEUES)
    (hb : ∀ e, e ∈ b → e.1 = "qof" → e.2.2 ≤ NQUEUES)
    (hlo : 24 ≤ c.pc) (hhi : c.pc < 48) :
    LQ (execT g b c v ins).2.2 ∧ (∀ τ, (execT g b c v ins).1 "qof" τ ≤ NQUEUES) ∧
    (∀ e, e ∈ (execT g b c v ins).2.1 → e.1 = "qof" → e.2.2 ≤ NQUEUES) := by
  have hL := hL
  rcases (by omega :
      c.pc = 24 ∨ c.pc = 25 ∨ c.pc = 26 ∨ c.pc = 27 ∨ c.pc = 28 ∨ c.pc = 29 ∨ c.pc = 30 ∨ c.pc = 31 ∨
      c.pc = 32 ∨ c.pc = 33 ∨ c.pc = 34 ∨ c.pc = 35 ∨ c.pc = 36 ∨ c.pc = 37 ∨ c.pc = 38 ∨ c.pc = 39 ∨
      c.pc = 40 ∨ c.pc = 41 ∨ c.pc = 42 ∨ c.pc = 43 ∨ c.pc = 44 ∨ c.pc = 45 ∨ c.pc = 46 ∨ c.pc = 47) with
    hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp
  all_goals rng_step hp hins hL hg hb

set_option maxRecDepth 4000 in
theorem range_step_48_72 (g : Store) (b : Buf) (c : Cpu) (v : Nat) (ins : Instr)
    (hins : prog[c.pc]? = some ins) (hL : LQ c) (hg : ∀ τ, g "qof" τ ≤ NQUEUES)
    (hb : ∀ e, e ∈ b → e.1 = "qof" → e.2.2 ≤ NQUEUES)
    (hlo : 48 ≤ c.pc) (hhi : c.pc < 72) :
    LQ (execT g b c v ins).2.2 ∧ (∀ τ, (execT g b c v ins).1 "qof" τ ≤ NQUEUES) ∧
    (∀ e, e ∈ (execT g b c v ins).2.1 → e.1 = "qof" → e.2.2 ≤ NQUEUES) := by
  have hL := hL
  rcases (by omega :
      c.pc = 48 ∨ c.pc = 49 ∨ c.pc = 50 ∨ c.pc = 51 ∨ c.pc = 52 ∨ c.pc = 53 ∨ c.pc = 54 ∨ c.pc = 55 ∨
      c.pc = 56 ∨ c.pc = 57 ∨ c.pc = 58 ∨ c.pc = 59 ∨ c.pc = 60 ∨ c.pc = 61 ∨ c.pc = 62 ∨ c.pc = 63 ∨
      c.pc = 64 ∨ c.pc = 65 ∨ c.pc = 66 ∨ c.pc = 67 ∨ c.pc = 68 ∨ c.pc = 69 ∨ c.pc = 70 ∨ c.pc = 71) with
    hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp
  all_goals rng_step hp hins hL hg hb

set_option maxRecDepth 4000 in
theorem range_step_72_96 (g : Store) (b : Buf) (c : Cpu) (v : Nat) (ins : Instr)
    (hins : prog[c.pc]? = some ins) (hL : LQ c) (hg : ∀ τ, g "qof" τ ≤ NQUEUES)
    (hb : ∀ e, e ∈ b → e.1 = "qof" → e.2.2 ≤ NQUEUES)
    (hlo : 72 ≤ c.pc) (hhi : c.pc < 96) :
    LQ (execT g b c v ins).2.2 ∧ (∀ τ, (execT g b c v ins).1 "qof" τ ≤ NQUEUES) ∧
    (∀ e, e ∈ (execT g b c v ins).2.1 → e.1 = "qof" → e.2.2 ≤ NQUEUES) := by
  have hL := hL
  rcases (by omega :
      c.pc = 72 ∨ c.pc = 73 ∨ c.pc = 74 ∨ c.pc = 75 ∨ c.pc = 76 ∨ c.pc = 77 ∨ c.pc = 78 ∨ c.pc = 79 ∨
      c.pc = 80 ∨ c.pc = 81 ∨ c.pc = 82 ∨ c.pc = 83 ∨ c.pc = 84 ∨ c.pc = 85 ∨ c.pc = 86 ∨ c.pc = 87 ∨
      c.pc = 88 ∨ c.pc = 89 ∨ c.pc = 90 ∨ c.pc = 91 ∨ c.pc = 92 ∨ c.pc = 93 ∨ c.pc = 94 ∨ c.pc = 95) with
    hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp
  all_goals rng_step hp hins hL hg hb

set_option maxRecDepth 4000 in
theorem range_step_96_120 (g : Store) (b : Buf) (c : Cpu) (v : Nat) (ins : Instr)
    (hins : prog[c.pc]? = some ins) (hL : LQ c) (hg : ∀ τ, g "qof" τ ≤ NQUEUES)
    (hb : ∀ e, e ∈ b → e.1 = "qof" → e.2.2 ≤ NQUEUES)
    (hlo : 96 ≤ c.pc) (hhi : c.pc < 120) :
    LQ (execT g b c v ins).2.2 ∧ (∀ τ, (execT g b c v ins).1 "qof" τ ≤ NQUEUES) ∧
    (∀ e, e ∈ (execT g b c v ins).2.1 → e.1 = "qof" → e.2.2 ≤ NQUEUES) := by
  have hL := hL
  rcases (by omega :
      c.pc = 96 ∨ c.pc = 97 ∨ c.pc = 98 ∨ c.pc = 99 ∨ c.pc = 100 ∨ c.pc = 101 ∨ c.pc = 102 ∨ c.pc = 103 ∨
      c.pc = 104 ∨ c.pc = 105 ∨ c.pc = 106 ∨ c.pc = 107 ∨ c.pc = 108 ∨ c.pc = 109 ∨ c.pc = 110 ∨ c.pc = 111 ∨
      c.pc = 112 ∨ c.pc = 113 ∨ c.pc = 114 ∨ c.pc = 115 ∨ c.pc = 116 ∨ c.pc = 117 ∨ c.pc = 118 ∨ c.pc = 119) with
    hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp
  all_goals rng_step hp hins hL hg hb

set_option maxRecDepth 4000 in
theorem range_step_120_143 (g : Store) (b : Buf) (c : Cpu) (v : Nat) (ins : Instr)
    (hins : prog[c.pc]? = some ins) (hL : LQ c) (hg : ∀ τ, g "qof" τ ≤ NQUEUES)
    (hb : ∀ e, e ∈ b → e.1 = "qof" → e.2.2 ≤ NQUEUES)
    (hlo : 120 ≤ c.pc) (hhi : c.pc < 143) :
    LQ (execT g b c v ins).2.2 ∧ (∀ τ, (execT g b c v ins).1 "qof" τ ≤ NQUEUES) ∧
    (∀ e, e ∈ (execT g b c v ins).2.1 → e.1 = "qof" → e.2.2 ≤ NQUEUES) := by
  have hL := hL
  rcases (by omega :
      c.pc = 120 ∨ c.pc = 121 ∨ c.pc = 122 ∨ c.pc = 123 ∨ c.pc = 124 ∨ c.pc = 125 ∨ c.pc = 126 ∨ c.pc = 127 ∨
      c.pc = 128 ∨ c.pc = 129 ∨ c.pc = 130 ∨ c.pc = 131 ∨ c.pc = 132 ∨ c.pc = 133 ∨ c.pc = 134 ∨ c.pc = 135 ∨
      c.pc = 136 ∨ c.pc = 137 ∨ c.pc = 138 ∨ c.pc = 139 ∨ c.pc = 140 ∨ c.pc = 141 ∨ c.pc = 142) with
    hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp|hp
  all_goals rng_step hp hins hL hg hb

/-- Each instruction keeps every value of `qof`, in memory or pending,
at most NQUEUES, and the locals a value of `qof` is made from in
range. -/
theorem range_step (g : Store) (b : Buf) (c : Cpu) (v : Nat) (ins : Instr)
    (hins : prog[c.pc]? = some ins) (hL : LQ c) (hg : ∀ τ, g "qof" τ ≤ NQUEUES)
    (hb : ∀ e, e ∈ b → e.1 = "qof" → e.2.2 ≤ NQUEUES) :
    LQ (execT g b c v ins).2.2 ∧ (∀ τ, (execT g b c v ins).1 "qof" τ ≤ NQUEUES) ∧
    (∀ e, e ∈ (execT g b c v ins).2.1 → e.1 = "qof" → e.2.2 ≤ NQUEUES) := by
  by_cases h1 : c.pc < 24
  · exact range_step_0_24 g b c v ins hins hL hg hb (by omega) h1
  by_cases h2 : c.pc < 48
  · exact range_step_24_48 g b c v ins hins hL hg hb (by omega) h2
  by_cases h3 : c.pc < 72
  · exact range_step_48_72 g b c v ins hins hL hg hb (by omega) h3
  by_cases h4 : c.pc < 96
  · exact range_step_72_96 g b c v ins hins hL hg hb (by omega) h4
  by_cases h5 : c.pc < 120
  · exact range_step_96_120 g b c v ins hins hL hg hb (by omega) h5
  by_cases h6 : c.pc < 143
  · exact range_step_120_143 g b c v ins hins hL hg hb (by omega) h6
  · have hnone : prog[c.pc]? = none := by
      rw [prog_eq]; apply List.getElem?_eq_none; simp; omega
    rw [hnone] at hins; cases hins

/-- No context operation is in the program. -/
def noCtx (ins : Instr) : Bool :=
  match ins with
  | .switch .. => false
  | .ctxinit .. => false
  | _ => true

theorem prog_noCtx : prog.all noCtx = true := by rw [prog_eq]; decide

theorem no_ctx {pc : Nat} {ins : Instr} (hins : prog[pc]? = some ins) : noCtx ins = true :=
  List.all_eq_true.1 prog_noCtx ins (List.mem_of_getElem? hins)

/-- Under x86-TSO, every value of `qof`, in memory or pending in a
buffer, is at most `NQUEUES`. -/
theorem qof_le_tso {T : SysT n} (h : ReachT prog (initT n) T) :
    (∀ τ, T.g "qof" τ ≤ NQUEUES) ∧ (∀ i e, e ∈ T.buf i → e.1 = "qof" → e.2.2 ≤ NQUEUES) ∧
    ∀ i, LQ (T.cpu i) :=
  reachT_range "qof" NQUEUES LQ (fun id => by simp [LQ])
    (fun pc a b hins => by have := no_ctx hins; simp [noCtx] at this)
    (fun pc t p hins => by have := no_ctx hins; simp [noCtx] at this)
    range_step h

/-- Every x86-TSO state `prog` reaches, `progH` reaches: the value the
first read loads is a value `progH` may choose. -/
theorem reachT_havoc {T : SysT n} (h : ReachT prog (initT n) T) : ReachT progH (initT n) T :=
  havoc_reachT (H := Hq) (fun T i x r B hr hins hH => by
    have hp : (T.cpu i).pc = 6 := by
      unfold Hq at hH; split at hH
      · assumption
      · cases hH
    have hB : B = NQUEUES + 1 := by
      unfold Hq at hH; simp [hp] at hH; exact hH.symm
    rw [hp, prog_eq] at hins
    simp at hins
    obtain ⟨-, hr'⟩ := hins
    subst hr'
    obtain ⟨hg, hb, -⟩ := qof_le_tso hr
    rw [hB]
    exact Nat.lt_succ_of_le (bufRead_le hg (hb i) _)) h

end Scheduler.RunQueue2
