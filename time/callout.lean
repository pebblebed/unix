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
the timer thread's pass, pops each due head under the lock and calls
its function after the release and the unmask (PLAN.md, X12a (i):
the function, a wake or a kick, was the largest term of the masked
bound while it ran under the lock); `callout_due` is the tick stub's
question, asked without the lock.

The running word. `crun[cpu]` names the callout whose function that
CPU's timer thread is at: exchanged in under the lock after the
disarm, exchanged to NULL after the call. A cancel that finds its
callout disarmed loads the arming CPU's `crun` under the list's lock
and, while it names the callout, releases, unmasks and goes round:
the cancel is still synchronous (callout_thm.lean, `cancel_sync`),
and its wait is not masked. The function and its argument are read
under the lock, so nothing follows the callout's pointer after the
release.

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
/-- The callout whose function a CPU's timer thread is at, or NULL. -/
def runOf (c : Expr) : Ref := Ref.at "crun" c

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

/-- `callout_cancel(co)`. A function runs outside its list's lock, so
a cancel that finds the callout disarmed asks whether the timer
thread of the arming CPU is still at its function (`crun`), and if so
releases, unmasks and looks again: the wait is not masked. -/
def cancel : Stmt := seqs [
  .assign "removed" (.lit 0),
  .load "cc" (cpuOf (v "co")),
  .assign "again" (.lit 1),
  .«while» (.eq (v "again") (.lit 1)) (seqs [
    .assign "again" (.lit 0),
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
          (.seq (.assign "pv" (v "cu")) (.load "cu" (nextOf (v "cu")))))])
      (seqs [
        .load "rn" (runOf (v "cc")),
        .ite (.eq (v "rn") (v "co")) (.assign "again" (.lit 1)) .skip]),
    unlock "cc"])]

/-- `callout_run_due()`: the timer thread's pass. A due head is popped
and disarmed under the lock, its function and argument read there and
the callout named in this CPU's `crun`; the function is called after
the release and the unmask, and `crun` cleared after it. -/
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
      .xchg "_" (runOf (v "me")) (v "rc"),
      .load "f" (fnOf (v "rc")),
      .load "ar" (argOf (v "rc"))])
      (.assign "more" (.lit 0)),
    unlock "me",
    .ite (.eq (v "due") (.lit 1)) (seqs [
      .prim "callout_fn",
      .xchg "_" (runOf (v "me")) cNULL]) .skip])]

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
      .br .tt 150,   -- 0
      .choose "op" (.lit 5),   -- 1
      .br (.eq (.var "op") (.lit 0)) 6,   -- 2
      .load "t" (Ref.at "ticks" .cpu),   -- 3
      .store (Ref.at "ticks" .cpu) (.add (.var "t") (.lit 1)),   -- 4
      .jmp 149,   -- 5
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
      .jmp 149,   -- 16
      .br (.eq (.var "op") (.lit 2)) 56,   -- 17
      .assign "me" .cpu,   -- 18
      .assign "more" (.lit 1),   -- 19
      .br (.eq (.var "more") (.lit 1)) 55,   -- 20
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
      .br (.eq (.var "due") (.lit 1)) 46,   -- 38
      .load "nx" (Ref.at "cnext" (.var "rc")),   -- 39
      .store (Ref.at "chead" (.var "me")) (.var "nx"),   -- 40
      .store (Ref.at "armed" (.var "rc")) (.lit 0),   -- 41
      .xchg "_" (Ref.at "crun" (.var "me")) (.var "rc"),   -- 42
      .load "f" (Ref.at "cfn" (.var "rc")),   -- 43
      .load "ar" (Ref.at "carg" (.var "rc")),   -- 44
      .jmp 47,   -- 45
      .assign "more" (.lit 0),   -- 46
      .fetchAdd "_" (Ref.at "cl_owner" (.var "me")) (.lit 1),   -- 47
      .prim "preempt_enable",   -- 48
      .prim "intr_restore",   -- 49
      .br (.eq (.var "due") (.lit 1)) 54,   -- 50
      .prim "callout_fn",   -- 51
      .xchg "_" (Ref.at "crun" (.var "me")) (.sym "NULL" 0),   -- 52
      .jmp 54,   -- 53
      .jmp 20,   -- 54
      .jmp 149,   -- 55
      .choose "co" (.lit 4),   -- 56
      .assign "co" (.add (.var "co") (.lit 1)),   -- 57
      .br (.eq (.var "op") (.lit 3)) 104,   -- 58
      .cas "o" (Ref.at "cown" (.var "co")) (.lit 0) (.lit 2),   -- 59
      .br (.eq (.var "o") (.lit 0)) 103,   -- 60
      .choose "dt" (.lit 3),   -- 61
      .prim "intr_disable",   -- 62
      .assign "me" .cpu,   -- 63
      .prim "preempt_disable",   -- 64
      .fetchAdd "tk" (Ref.at "cl_next" (.var "me")) (.lit 1),   -- 65
      .load "sv" (Ref.at "cl_owner" (.var "me")),   -- 66
      .br (.ne (.var "sv") (.var "tk")) 71,   -- 67
      .prim "pause",   -- 68
      .load "sv" (Ref.at "cl_owner" (.var "me")),   -- 69
      .jmp 67,   -- 70
      .load "a" (Ref.at "armed" (.var "co")),   -- 71
      .br (.ne (.var "a") (.lit 0)) 75,   -- 72
      .prim "callout_bad_set",   -- 73
      .jmp 98,   -- 74
      .load "now" (Ref.at "ticks" (.var "me")),   -- 75
      .assign "d" (.add (.var "now") (.var "dt")),   -- 76
      .store (Ref.at "dl" (.var "co")) (.var "d"),   -- 77
      .store (Ref.at "cfn" (.var "co")) (.var "fn"),   -- 78
      .store (Ref.at "carg" (.var "co")) (.var "arg"),   -- 79
      .store (Ref.at "ccpu" (.var "co")) (.var "me"),   -- 80
      .store (Ref.at "armed" (.var "co")) (.lit 1),   -- 81
      .assign "pv" (.sym "NULL" 0),   -- 82
      .load "cu" (Ref.at "chead" (.var "me")),   -- 83
      .assign "go" (.lit 1),   -- 84
      .br (.and (.ne (.var "cu") (.sym "NULL" 0)) (.eq (.var "go") (.lit 1))) 93,   -- 85
      .load "cd" (Ref.at "dl" (.var "cu")),   -- 86
      .br (.lt (.var "d") (.var "cd")) 90,   -- 87
      .assign "go" (.lit 0),   -- 88
      .jmp 92,   -- 89
      .assign "pv" (.var "cu"),   -- 90
      .load "cu" (Ref.at "cnext" (.var "cu")),   -- 91
      .jmp 85,   -- 92
      .store (Ref.at "cnext" (.var "co")) (.var "cu"),   -- 93
      .br (.eq (.var "pv") (.sym "NULL" 0)) 97,   -- 94
      .store (Ref.at "chead" (.var "me")) (.var "co"),   -- 95
      .jmp 98,   -- 96
      .store (Ref.at "cnext" (.var "pv")) (.var "co"),   -- 97
      .fetchAdd "_" (Ref.at "cl_owner" (.var "me")) (.lit 1),   -- 98
      .prim "preempt_enable",   -- 99
      .prim "intr_restore",   -- 100
      .xchg "o" (Ref.at "cown" (.var "co")) (.lit 1),   -- 101
      .jmp 103,   -- 102
      .jmp 149,   -- 103
      .cas "o" (Ref.at "cown" (.var "co")) (.lit 1) (.lit 2),   -- 104
      .br (.eq (.var "o") (.lit 1)) 149,   -- 105
      .assign "removed" (.lit 0),   -- 106
      .load "cc" (Ref.at "ccpu" (.var "co")),   -- 107
      .assign "again" (.lit 1),   -- 108
      .br (.eq (.var "again") (.lit 1)) 147,   -- 109
      .assign "again" (.lit 0),   -- 110
      .prim "intr_disable",   -- 111
      .prim "preempt_disable",   -- 112
      .fetchAdd "tk" (Ref.at "cl_next" (.var "cc")) (.lit 1),   -- 113
      .load "sv" (Ref.at "cl_owner" (.var "cc")),   -- 114
      .br (.ne (.var "sv") (.var "tk")) 119,   -- 115
      .prim "pause",   -- 116
      .load "sv" (Ref.at "cl_owner" (.var "cc")),   -- 117
      .jmp 115,   -- 118
      .load "a" (Ref.at "armed" (.var "co")),   -- 119
      .br (.ne (.var "a") (.lit 0)) 139,   -- 120
      .assign "pv" (.sym "NULL" 0),   -- 121
      .load "cu" (Ref.at "chead" (.var "cc")),   -- 122
      .assign "go" (.lit 1),   -- 123
      .br (.and (.ne (.var "cu") (.sym "NULL" 0)) (.eq (.var "go") (.lit 1))) 138,   -- 124
      .br (.eq (.var "cu") (.var "co")) 135,   -- 125
      .load "nx" (Ref.at "cnext" (.var "co")),   -- 126
      .br (.eq (.var "pv") (.sym "NULL" 0)) 130,   -- 127
      .store (Ref.at "chead" (.var "cc")) (.var "nx"),   -- 128
      .jmp 131,   -- 129
      .store (Ref.at "cnext" (.var "pv")) (.var "nx"),   -- 130
      .store (Ref.at "armed" (.var "co")) (.lit 0),   -- 131
      .assign "removed" (.lit 1),   -- 132
      .assign "go" (.lit 0),   -- 133
      .jmp 137,   -- 134
      .assign "pv" (.var "cu"),   -- 135
      .load "cu" (Ref.at "cnext" (.var "cu")),   -- 136
      .jmp 124,   -- 137
      .jmp 143,   -- 138
      .load "rn" (Ref.at "crun" (.var "cc")),   -- 139
      .br (.eq (.var "rn") (.var "co")) 143,   -- 140
      .assign "again" (.lit 1),   -- 141
      .jmp 143,   -- 142
      .fetchAdd "_" (Ref.at "cl_owner" (.var "cc")) (.lit 1),   -- 143
      .prim "preempt_enable",   -- 144
      .prim "intr_restore",   -- 145
      .jmp 109,   -- 146
      .xchg "o" (Ref.at "cown" (.var "co")) (.lit 0),   -- 147
      .jmp 149,   -- 148
      .jmp 0   -- 149
    ]

set_option maxRecDepth 100000 in
theorem prog_eq : prog = progL := by decide

end Time.Callout
