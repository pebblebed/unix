-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang
import model.Sem
import model.Chain
import model.Tactics
import concurrency.corelock

/-!
# time/callout.lean

Callouts (time/callout.h; time/INVARIANTS.md): the program. One list
per CPU, sorted by deadline, under that CPU's core lock (class
callout, concurrency/LOCKORDER; concurrency/corelock.lean inlined by
`call`), taken with interrupts masked. `callout_set` inserts in
order on the caller's CPU; `callout_cancel` takes the arming CPU's
lock from any CPU, finds the callout and unlinks it; `callout_run_due`,
the timer thread's pass, pops each due head and runs its function
under the lock, so a cancel from anywhere waits for it; `callout_due`
is the tick stub's question, asked without the lock.

The model's abstractions. A callout's function is a `prim`: its
effect is its caller's (sched_wake, sleepq_kick). The stub's two
unlocked reads are reads of any value (`choose`): the head may be
changing under a cancel on another CPU, and nothing is proved of the
answer but that it is an answer. The masking is two prims. A CPU's
tick count is a word the test's tick advances, standing for the stub
on that CPU; the stub's arrival is not modelled (scheduler/loop_irq).

The test. A CPU ticks, asks, runs its due callouts, or acts for the
owner of a callout: `cown[co]` is claimed by compare-and-swap (the
owner is a thread, and a thread is on one CPU at a time), and says
whether the owner knows the callout unarmed (0, so it may arm it) or
has armed it (1, so it may cancel it, on whatever CPU it now runs).

This file is the program only; time/callout_inv.lean has its
invariant, time/callout_thm.lean the theorems, and
time/callout_sim.py runs it on random interleavings and checks the
invariant after every step.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Time.Callout
open Model

/-- Callouts are 1..NCO in the test; 0 is NULL. -/
def NCO : Nat := 4
def v (x : String) : Expr := .var x
def cNULL : Expr := .sym "NULL" 0
def seqs : List Stmt → Stmt
  | [] => .skip
  | [s] => s
  | s :: r => .seq s (seqs r)

def dlOf (c : Expr) : Ref := Ref.at "dl" c
def fnOf (c : Expr) : Ref := Ref.at "cfn" c
def argOf (c : Expr) : Ref := Ref.at "carg" c
def nextOf (c : Expr) : Ref := Ref.at "cnext" c
def cpuOf (c : Expr) : Ref := Ref.at "ccpu" c
def armedOf (c : Expr) : Ref := Ref.at "armed" c
def headOf (c : Expr) : Ref := Ref.at "chead" c
def ticksOf (c : Expr) : Ref := Ref.at "ticks" c
def lkNext (c : Expr) : Ref := Ref.at "cl_next" c
def lkOwner (c : Expr) : Ref := Ref.at "cl_owner" c
def ownOf (c : Expr) : Ref := Ref.at "cown" c

def lock (q : String) : Stmt :=
  .seq (.prim "intr_disable")
    (.call s!"corelock_acquire(&callout_lock[{q}])" (Concurrency.CoreLock.acquire (lkNext (v q)) (lkOwner (v q)) "tk" "sv"))
def unlock (q : String) : Stmt :=
  .seq (.call s!"corelock_release(&callout_lock[{q}])" (Concurrency.CoreLock.release (lkOwner (v q))))
    (.prim "intr_restore")

/-- `callout_set(co, dt, fn, arg)`. The mask comes first: the caller
may be preemptible, and the CPU read is the one whose list and whose
ticks are used. -/
def set : Stmt := seqs [
  .prim "intr_disable",
  .assign "me" .cpu,
  .call "corelock_acquire(&callout_lock[me])"
    (Concurrency.CoreLock.acquire (lkNext (v "me")) (lkOwner (v "me")) "tk" "sv"),
  .load "a" (armedOf (v "co")),
  .ite (.ne (v "a") (.lit 0)) (.prim "callout_bad_set") (seqs [
    .load "now" (ticksOf (v "me")),
    .assign "d" (.add (v "now") (v "dt")),
    .store (dlOf (v "co")) (v "d"),
    .store (fnOf (v "co")) (v "fn"),
    .store (argOf (v "co")) (v "arg"),
    .store (cpuOf (v "co")) (v "me"),
    .store (armedOf (v "co")) (.lit 1),
    .assign "pv" cNULL,
    .load "cu" (headOf (v "me")),
    .assign "go" (.lit 1),
    .«while» (.and (.ne (v "cu") cNULL) (.eq (v "go") (.lit 1))) (seqs [
      .load "cd" (dlOf (v "cu")),
      .ite (.lt (v "d") (v "cd")) (.assign "go" (.lit 0))
        (.seq (.assign "pv" (v "cu")) (.load "cu" (nextOf (v "cu"))))]),
    .store (nextOf (v "co")) (v "cu"),
    .ite (.eq (v "pv") cNULL) (.store (headOf (v "me")) (v "co")) (.store (nextOf (v "pv")) (v "co"))]),
  unlock "me"]

/-- `callout_cancel(co)`. -/
def cancel : Stmt := seqs [
  .assign "removed" (.lit 0),
  .load "cc" (cpuOf (v "co")),
  lock "cc",
  .load "a" (armedOf (v "co")),
  .ite (.ne (v "a") (.lit 0)) (seqs [
    .assign "pv" cNULL,
    .load "cu" (headOf (v "cc")),
    .assign "go" (.lit 1),
    .«while» (.and (.ne (v "cu") cNULL) (.eq (v "go") (.lit 1)))
      (.ite (.eq (v "cu") (v "co")) (seqs [
          .load "nx" (nextOf (v "co")),
          .ite (.eq (v "pv") cNULL) (.store (headOf (v "cc")) (v "nx")) (.store (nextOf (v "pv")) (v "nx")),
          .store (armedOf (v "co")) (.lit 0),
          .assign "removed" (.lit 1),
          .assign "go" (.lit 0)])
        (.seq (.assign "pv" (v "cu")) (.load "cu" (nextOf (v "cu")))))]) .skip,
  unlock "cc"]

/-- `callout_run_due()`: the timer thread's pass. -/
def runDue : Stmt := seqs [
  .assign "me" .cpu,
  .assign "more" (.lit 1),
  .«while» (.eq (v "more") (.lit 1)) (seqs [
    lock "me",
    .load "rc" (headOf (v "me")),
    .assign "due" (.lit 0),
    .ite (.ne (v "rc") cNULL) (seqs [
      .load "rd" (dlOf (v "rc")),
      .load "now" (ticksOf (v "me")),
      .ite (.lt (v "now") (v "rd")) .skip (.assign "due" (.lit 1))]) .skip,
    .ite (.eq (v "due") (.lit 1)) (seqs [
      .load "nx" (nextOf (v "rc")),
      .store (headOf (v "me")) (v "nx"),
      .store (armedOf (v "rc")) (.lit 0),
      .prim "callout_fn"])
      (.assign "more" (.lit 0)),
    unlock "me"])]

/-- `callout_due()`: the stub's unlocked question. The head and its
deadline are read without the lock and may be stale either way; the
model reads any value for them, and no proof reads the answer. -/
def due : Stmt := seqs [
  .call "hc = callout_peek_head()" (.choose "hc" (.lit (NCO + 1))),
  .assign "r" (.lit 0),
  .ite (.ne (v "hc") cNULL) (seqs [
    .call "hd = callout_peek_deadline(hc)" (.choose "hd" (.lit 8)),
    .load "now" (ticksOf .cpu),
    .ite (.lt (v "now") (v "hd")) .skip (.assign "r" (.lit 1))]) .skip]

/-- The test: a CPU ticks, asks, runs its due callouts, or acts as the
owner of a callout it claims: arms one it knows unarmed, cancels one
it armed. -/
def test : Stmt :=
  .«while» .tt (seqs [
    .choose "op" (.lit 5),
    .ite (.eq (v "op") (.lit 0))
      (.seq (.load "t" (ticksOf .cpu)) (.store (ticksOf .cpu) (.add (v "t") (.lit 1))))
    (.ite (.eq (v "op") (.lit 1)) (.call "callout_due()" due)
    (.ite (.eq (v "op") (.lit 2)) (.call "callout_run_due()" runDue)
    (seqs [
      .choose "co" (.lit NCO),
      .assign "co" (.add (v "co") (.lit 1)),
      .ite (.eq (v "op") (.lit 3))
        (seqs [
          .cas "o" (ownOf (v "co")) (.lit 0) (.lit 2),
          .ite (.eq (v "o") (.lit 0)) (seqs [
            .choose "dt" (.lit 3),
            .call "callout_set(co, dt, fn, arg)" set,
            .xchg "o" (ownOf (v "co")) (.lit 1)]) .skip])
        (seqs [
          .cas "o" (ownOf (v "co")) (.lit 1) (.lit 2),
          .ite (.eq (v "o") (.lit 1)) (seqs [
            .call "removed = callout_cancel(co)" cancel,
            .xchg "o" (ownOf (v "co")) (.lit 0)]) .skip])])))])

def prog : List Instr := compile test 0

set_option maxRecDepth 16000 in
/-- The program as a literal, so pcs can be named. -/
def progL : List Instr :=
    [
      .br .tt 136,   -- 0
      .choose "op" (.lit 5),   -- 1
      .br (.eq (.var "op") (.lit 0)) 6,   -- 2
      .load "t" (Ref.at "ticks" .cpu),   -- 3
      .store (Ref.at "ticks" .cpu) (.add (.var "t") (.lit 1)),   -- 4
      .jmp 135,   -- 5
      .br (.eq (.var "op") (.lit 1)) 17,   -- 6
      .choose "hc" (.lit 5),   -- 7
      .assign "r" (.lit 0),   -- 8
      .br (.ne (.var "hc") (.sym "NULL" 0)) 16,   -- 9
      .choose "hd" (.lit 8),   -- 10
      .load "now" (Ref.at "ticks" .cpu),   -- 11
      .br (.lt (.var "now") (.var "hd")) 14,   -- 12
      .jmp 15,   -- 13
      .assign "r" (.lit 1),   -- 14
      .jmp 16,   -- 15
      .jmp 135,   -- 16
      .br (.eq (.var "op") (.lit 2)) 50,   -- 17
      .assign "me" .cpu,   -- 18
      .assign "more" (.lit 1),   -- 19
      .br (.eq (.var "more") (.lit 1)) 49,   -- 20
      .prim "intr_disable",   -- 21
      .prim "preempt_disable",   -- 22
      .fetchAdd "tk" (Ref.at "cl_next" (.var "me")) (.lit 1),   -- 23
      .load "sv" (Ref.at "cl_owner" (.var "me")),   -- 24
      .br (.ne (.var "sv") (.var "tk")) 29,   -- 25
      .prim "pause",   -- 26
      .load "sv" (Ref.at "cl_owner" (.var "me")),   -- 27
      .jmp 25,   -- 28
      .load "rc" (Ref.at "chead" (.var "me")),   -- 29
      .assign "due" (.lit 0),   -- 30
      .br (.ne (.var "rc") (.sym "NULL" 0)) 38,   -- 31
      .load "rd" (Ref.at "dl" (.var "rc")),   -- 32
      .load "now" (Ref.at "ticks" (.var "me")),   -- 33
      .br (.lt (.var "now") (.var "rd")) 36,   -- 34
      .jmp 37,   -- 35
      .assign "due" (.lit 1),   -- 36
      .jmp 38,   -- 37
      .br (.eq (.var "due") (.lit 1)) 44,   -- 38
      .load "nx" (Ref.at "cnext" (.var "rc")),   -- 39
      .store (Ref.at "chead" (.var "me")) (.var "nx"),   -- 40
      .store (Ref.at "armed" (.var "rc")) (.lit 0),   -- 41
      .prim "callout_fn",   -- 42
      .jmp 45,   -- 43
      .assign "more" (.lit 0),   -- 44
      .fetchAdd "_" (Ref.at "cl_owner" (.var "me")) (.lit 1),   -- 45
      .prim "preempt_enable",   -- 46
      .prim "intr_restore",   -- 47
      .jmp 20,   -- 48
      .jmp 135,   -- 49
      .choose "co" (.lit 4),   -- 50
      .assign "co" (.add (.var "co") (.lit 1)),   -- 51
      .br (.eq (.var "op") (.lit 3)) 98,   -- 52
      .cas "o" (Ref.at "cown" (.var "co")) (.lit 0) (.lit 2),   -- 53
      .br (.eq (.var "o") (.lit 0)) 97,   -- 54
      .choose "dt" (.lit 3),   -- 55
      .prim "intr_disable",   -- 56
      .assign "me" .cpu,   -- 57
      .prim "preempt_disable",   -- 58
      .fetchAdd "tk" (Ref.at "cl_next" (.var "me")) (.lit 1),   -- 59
      .load "sv" (Ref.at "cl_owner" (.var "me")),   -- 60
      .br (.ne (.var "sv") (.var "tk")) 65,   -- 61
      .prim "pause",   -- 62
      .load "sv" (Ref.at "cl_owner" (.var "me")),   -- 63
      .jmp 61,   -- 64
      .load "a" (Ref.at "armed" (.var "co")),   -- 65
      .br (.ne (.var "a") (.lit 0)) 69,   -- 66
      .prim "callout_bad_set",   -- 67
      .jmp 92,   -- 68
      .load "now" (Ref.at "ticks" (.var "me")),   -- 69
      .assign "d" (.add (.var "now") (.var "dt")),   -- 70
      .store (Ref.at "dl" (.var "co")) (.var "d"),   -- 71
      .store (Ref.at "cfn" (.var "co")) (.var "fn"),   -- 72
      .store (Ref.at "carg" (.var "co")) (.var "arg"),   -- 73
      .store (Ref.at "ccpu" (.var "co")) (.var "me"),   -- 74
      .store (Ref.at "armed" (.var "co")) (.lit 1),   -- 75
      .assign "pv" (.sym "NULL" 0),   -- 76
      .load "cu" (Ref.at "chead" (.var "me")),   -- 77
      .assign "go" (.lit 1),   -- 78
      .br (.and (.ne (.var "cu") (.sym "NULL" 0)) (.eq (.var "go") (.lit 1))) 87,   -- 79
      .load "cd" (Ref.at "dl" (.var "cu")),   -- 80
      .br (.lt (.var "d") (.var "cd")) 84,   -- 81
      .assign "go" (.lit 0),   -- 82
      .jmp 86,   -- 83
      .assign "pv" (.var "cu"),   -- 84
      .load "cu" (Ref.at "cnext" (.var "cu")),   -- 85
      .jmp 79,   -- 86
      .store (Ref.at "cnext" (.var "co")) (.var "cu"),   -- 87
      .br (.eq (.var "pv") (.sym "NULL" 0)) 91,   -- 88
      .store (Ref.at "chead" (.var "me")) (.var "co"),   -- 89
      .jmp 92,   -- 90
      .store (Ref.at "cnext" (.var "pv")) (.var "co"),   -- 91
      .fetchAdd "_" (Ref.at "cl_owner" (.var "me")) (.lit 1),   -- 92
      .prim "preempt_enable",   -- 93
      .prim "intr_restore",   -- 94
      .xchg "o" (Ref.at "cown" (.var "co")) (.lit 1),   -- 95
      .jmp 97,   -- 96
      .jmp 135,   -- 97
      .cas "o" (Ref.at "cown" (.var "co")) (.lit 1) (.lit 2),   -- 98
      .br (.eq (.var "o") (.lit 1)) 135,   -- 99
      .assign "removed" (.lit 0),   -- 100
      .load "cc" (Ref.at "ccpu" (.var "co")),   -- 101
      .prim "intr_disable",   -- 102
      .prim "preempt_disable",   -- 103
      .fetchAdd "tk" (Ref.at "cl_next" (.var "cc")) (.lit 1),   -- 104
      .load "sv" (Ref.at "cl_owner" (.var "cc")),   -- 105
      .br (.ne (.var "sv") (.var "tk")) 110,   -- 106
      .prim "pause",   -- 107
      .load "sv" (Ref.at "cl_owner" (.var "cc")),   -- 108
      .jmp 106,   -- 109
      .load "a" (Ref.at "armed" (.var "co")),   -- 110
      .br (.ne (.var "a") (.lit 0)) 130,   -- 111
      .assign "pv" (.sym "NULL" 0),   -- 112
      .load "cu" (Ref.at "chead" (.var "cc")),   -- 113
      .assign "go" (.lit 1),   -- 114
      .br (.and (.ne (.var "cu") (.sym "NULL" 0)) (.eq (.var "go") (.lit 1))) 129,   -- 115
      .br (.eq (.var "cu") (.var "co")) 126,   -- 116
      .load "nx" (Ref.at "cnext" (.var "co")),   -- 117
      .br (.eq (.var "pv") (.sym "NULL" 0)) 121,   -- 118
      .store (Ref.at "chead" (.var "cc")) (.var "nx"),   -- 119
      .jmp 122,   -- 120
      .store (Ref.at "cnext" (.var "pv")) (.var "nx"),   -- 121
      .store (Ref.at "armed" (.var "co")) (.lit 0),   -- 122
      .assign "removed" (.lit 1),   -- 123
      .assign "go" (.lit 0),   -- 124
      .jmp 128,   -- 125
      .assign "pv" (.var "cu"),   -- 126
      .load "cu" (Ref.at "cnext" (.var "cu")),   -- 127
      .jmp 115,   -- 128
      .jmp 130,   -- 129
      .fetchAdd "_" (Ref.at "cl_owner" (.var "cc")) (.lit 1),   -- 130
      .prim "preempt_enable",   -- 131
      .prim "intr_restore",   -- 132
      .xchg "o" (Ref.at "cown" (.var "co")) (.lit 0),   -- 133
      .jmp 135,   -- 134
      .jmp 0   -- 135
    ]

set_option maxRecDepth 100000 in
theorem prog_eq : prog = progL := by decide

end Time.Callout
