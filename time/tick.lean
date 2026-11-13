-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang
import model.Sem
import model.Lag

/-!
# time/tick.lean

The tick stub's bookkeeping (time/tick.h; time/INVARIANTS.md): the
program. `tick_stub` advances the one count shared by every CPU by an
indivisible fetch-and-add, then calls the scheduler's tick entry and
the callouts' stub, both `prim`s (scheduler/sched.c's `sched_tick`,
which keeps the CPU's own count in its CCB; time/callout_glue.c's
`callout_tick_stub`). `ticks_read` is one load of the count.

The count is every CPU's ticks together (HACKING.md, "Three tick
counts"), not a CPU's own, so it is written by every CPU, and the
read-modify-write is what keeps one CPU's increment from overwriting
another's. The proved statement is `write_where`: the fetch-and-add
is the program's only write, and the count the only word written.
Its memory order is relaxed in the C (time/tick_gen.lean): the count
orders nothing.

PLAN.md's brief for this module (M1's g3) asked for a CPU's own
count, `ticks[cpu] += 1` as load and store, written by its own CPU
alone. That count is `ccb[c].ticks`, advanced by sched_tick, which
the grain leaves alone; tick.c's count is the shared one, so the
fetch-and-add stays and the theorem is the one above.

The test: a CPU ticks or reads, forever. `prog_eq` numbers it.
-/

set_option warningAsError true

namespace Time.Tick
open Model

/-- The count, one word. -/
def ticksR : Ref := Ref.scalar "ticks"

/-- `tick_stub()`: count, then the scheduler's tick, then the
callouts' stub. -/
def stub : Stmt :=
  .seq (.fetchAdd "_" ticksR (.lit 1)) (.seq (.prim "sched_tick") (.prim "callout_tick_stub"))

/-- `ticks_read()`: the count, one load. -/
def read : Stmt := .load "t" ticksR

/-- The test: a CPU ticks or reads. -/
def test : Stmt :=
  .«while» .tt (.seq (.choose "op" (.lit 2))
    (.ite (.eq (.var "op") (.lit 0)) (.call "tick_stub()" stub) (.call "t = ticks_read()" read)))

def prog : List Instr := compile test 0

/-- The program as a literal, so pcs can be named. -/
def progL : List Instr :=
    [
      .br .tt 9,   -- 0
      .choose "op" (.lit 2),   -- 1
      .br (.eq (.var "op") (.lit 0)) 7,   -- 2
      .fetchAdd "_" (Ref.scalar "ticks") (.lit 1),   -- 3
      .prim "sched_tick",   -- 4
      .prim "callout_tick_stub",   -- 5
      .jmp 8,   -- 6
      .load "t" (Ref.scalar "ticks"),   -- 7
      .jmp 0   -- 8
    ]

theorem prog_eq : prog = progL := by decide

/-- The program's one write is pc 3, the stub's fetch-and-add of the
count, by whichever CPU runs it: no plain store of the count, and no
other word written. -/
theorem write_where {pc : Nat} {ins : Instr} {r : Ref} (hins : prog[pc]? = some ins)
    (hr : ins.wref? = some r) :
    pc = 3 ∧ r = ticksR ∧ ins = .fetchAdd "_" ticksR (.lit 1) := by
  rw [prog_eq] at hins
  rcases pc with _ | _ | _ | _ | _ | _ | _ | _ | _ | pc <;> simp [progL] at hins <;> subst hins <;>
    simp_all [Instr.wref?, ticksR]

/-- info: 'Time.Tick.write_where' depends on axioms: [propext] -/
#guard_msgs in #print axioms write_where

end Time.Tick
