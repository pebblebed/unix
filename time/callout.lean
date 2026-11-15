-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang
import model.Sem
import model.Chain
import model.Tactics
import concurrency.corelock

/-!
# time/callout.lean

Callouts (time/callout.h; time/INVARIANTS.md): the program. One list
per CPU, doubly linked and in no order, under that CPU's core lock
(class callout, concurrency/LOCKORDER; concurrency/corelock.lean
inlined by `call`), taken with interrupts masked. No masked section
walks a number of links that grows with the number of callouts
(PLAN.md, X12c; the first program of this name kept each list in
deadline order and walked it masked in `callout_set` and
`callout_cancel`): `callout_set` links at the head of the caller's
CPU's list; `callout_cancel` takes the arming CPU's lock from any CPU
and unlinks the callout through its back link; `callout_run_due`, the
timer thread's pass, walks the list from the head, examining at most
CALLOUT_BATCH callouts in one section, then releases, unmasks and
comes back to where the list now stands; it calls a due callout's
function after the release and the unmask (PLAN.md, X12a (i));
`callout_due` is the tick stub's question, asked without the lock.

Why no walk in two of the three, and a cursor in the third. A walk
resumed after a release must survive the list changing under it. A
set's or a cancel's walk is one of many at once on a list, and none
of them can be kept right by the others; so those two were given a
structure that needs no walk. The pass is alone on its list (one
timer thread a CPU), so its place can be a word of the list,
`cscan[cpu]`, that the lock's holders keep right: a cancel that
unlinks the callout at the cursor moves the cursor on first, a set
links at the head and so never ahead of the cursor, and the pass
finds its place again whatever happened while it was unmasked
(callout_thm.lean, `cursor_listed`).

The hint. With no order the head says nothing of what is due, so the
list keeps `cmin[cpu]`, no later than the deadline of any callout the
pass is past (all of them, between passes): a set lowers it before it
links, a pass resets it where it starts and lowers it at each callout
it finds not yet due, and before a pass returns it reads the hint
again against the tick count and goes round if it has been reached
(`hint_low`, `run_due_clean`). The stub's question is whether the
hint has been reached. A cancel leaves the hint as it is, so a
cancelled callout's deadline costs one pass that finds nothing due.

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
effect is its caller's (sched_wake, sleepq_kick). The stub's
unlocked read of the hint is a read of any value (`choose`): a set
or a pass may be writing it, and nothing is proved of the answer but
that it is an answer. The masking is two prims. A CPU's tick count is
a word the test's tick advances, standing for the stub on that CPU;
the stub's arrival is not modelled (scheduler/loop_irq).
CALLOUT_BATCH and CALLOUT_NEVER are symbols whose values the proofs
see (16; 2^64 - 1) and time/callout.h defines the same.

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

/-- The back link: a list is doubly linked, so an unlink needs no
walk. -/
def prevOf (c : Expr) : Ref := Ref.at "cprev" c
/-- The pass's cursor on a CPU's list: the next callout its timer
thread will examine, NULL when the pass is whole. -/
def scanOf (c : Expr) : Ref := Ref.at "cscan" c
/-- The hint the tick stub reads: no later than the deadline of any
callout the pass is past, CALLOUT_NEVER when there is none. -/
def minOf (c : Expr) : Ref := Ref.at "cmin" c
/-- The links a pass examines in one masked section, at most. -/
def cBATCH : Expr := .sym "CALLOUT_BATCH" 16
/-- The hint when the pass has passed nothing: no tick reaches it. -/
def cNEVER : Expr := .sym "CALLOUT_NEVER" 18446744073709551615

def lock (q : String) : Stmt :=
  .seq (.prim "intr_disable")
    (.call s!"corelock_acquire(&callout_lock[{q}])" (Concurrency.CoreLock.acquire (lkNext (v q)) (lkOwner (v q)) "tk" "sv"))
def unlock (q : String) : Stmt :=
  .seq (.call s!"corelock_release(&callout_lock[{q}])" (Concurrency.CoreLock.release (lkOwner (v q))))
    (.prim "intr_restore")

/-- `callout_set(co, dt, fn, arg)`. The mask comes first: the caller
may be preemptible, and the CPU read is the one whose list and whose
ticks are used. The callout goes to the head of the list, which is in
no order: no walk. The hint is lowered before the link, so it is never
above a listed deadline the pass is past. -/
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
    .load "mn" (minOf (v "me")),
    .ite (.lt (v "d") (v "mn")) (.store (minOf (v "me")) (v "d")) .skip,
    .load "cu" (headOf (v "me")),
    .store (nextOf (v "co")) (v "cu"),
    .store (prevOf (v "co")) cNULL,
    .store (armedOf (v "co")) (.lit 1),
    .ite (.ne (v "cu") cNULL) (.store (prevOf (v "cu")) (v "co")) .skip,
    .store (headOf (v "me")) (v "co")]),
  unlock "me"]

/-- `callout_cancel(co)`. An armed callout is unlinked through its
back link: no walk. If the pass's cursor stands at it the cursor moves
on first, so the pass never resumes at a callout that has left the
list. A function runs outside its list's lock, so a cancel that finds
the callout disarmed asks whether the timer thread of the arming CPU
is still at its function (`crun`), and if so releases, unmasks and
looks again: the wait is not masked. -/
def cancel : Stmt := seqs [
  .assign "removed" (.lit 0),
  .load "cc" (cpuOf (v "co")),
  .assign "again" (.lit 1),
  .«while» (.eq (v "again") (.lit 1)) (seqs [
    .assign "again" (.lit 0),
    lock "cc",
    .load "a" (armedOf (v "co")),
    .ite (.ne (v "a") (.lit 0)) (seqs [
      .load "pv" (prevOf (v "co")),
      .load "nx" (nextOf (v "co")),
      .load "sc" (scanOf (v "cc")),
      .ite (.eq (v "sc") (v "co")) (.store (scanOf (v "cc")) (v "nx")) .skip,
      .ite (.eq (v "pv") cNULL) (.store (headOf (v "cc")) (v "nx")) (.store (nextOf (v "pv")) (v "nx")),
      .ite (.ne (v "nx") cNULL) (.store (prevOf (v "nx")) (v "pv")) .skip,
      .store (armedOf (v "co")) (.lit 0),
      .assign "removed" (.lit 1)])
      (seqs [
        .load "rn" (runOf (v "cc")),
        .ite (.eq (v "rn") (v "co")) (.assign "again" (.lit 1)) .skip]),
    unlock "cc"])]

/-- `callout_run_due()`: the timer thread's pass over its CPU's list,
from the head to the end, at most CALLOUT_BATCH links in one masked
section. A section takes up the pass at the cursor (`cscan`, which a
cancel moves on if it unlinks the callout there, and which a set
never passes: it links at the head), examines callouts until one is
due, the batch is spent or the list ends, and leaves the cursor
where it stopped. A due callout is unlinked and disarmed under the
lock, its function and argument read there and the callout named in
this CPU's `crun`; the function is called after the release and the
unmask, and `crun` cleared after it. A callout not yet due lowers the
hint. When the pass is whole the hint is no later than any listed
deadline; if it has been reached meanwhile another pass is made,
else the pass returns. Preemption is off from before the release to
past the clearing (a second count, taken under the lock): the
function's wake makes its thread runnable at once, and were the timer
thread switched away from there, with `crun` still naming the
callout, the woken thread's own cancel would wait a slice for it on
this very CPU (found by the boot test's sleeper, 2026-11-15). The two
prims change no modelled word; that they keep the timer thread on its
CPU is callout_prims.h's to keep. -/
def runDue : Stmt := seqs [
  .assign "me" .cpu,
  .assign "st" (.lit 0),
  .assign "more" (.lit 1),
  .«while» (.eq (v "more") (.lit 1)) (seqs [
    lock "me",
    .ite (.eq (v "st") (.lit 0))
      (seqs [
        .load "cu" (headOf (v "me")),
        .store (minOf (v "me")) cNEVER,
        .assign "st" (.lit 1)])
      (.load "cu" (scanOf (v "me"))),
    .assign "due" (.lit 0),
    .assign "n" (.lit 0),
    .«while» (.and (.ne (v "cu") cNULL) (.and (.eq (v "due") (.lit 0)) (.lt (v "n") cBATCH))) (seqs [
      .load "rd" (dlOf (v "cu")),
      .load "now" (ticksOf (v "me")),
      .ite (.lt (v "now") (v "rd"))
        (seqs [
          .load "mn" (minOf (v "me")),
          .ite (.lt (v "rd") (v "mn")) (.store (minOf (v "me")) (v "rd")) .skip,
          .load "cu" (nextOf (v "cu")),
          .assign "n" (.add (v "n") (.lit 1))])
        (.assign "due" (.lit 1))]),
    .ite (.eq (v "due") (.lit 1)) (seqs [
      .assign "rc" (v "cu"),
      .load "pv" (prevOf (v "rc")),
      .load "nx" (nextOf (v "rc")),
      .store (scanOf (v "me")) (v "nx"),
      .ite (.eq (v "pv") cNULL) (.store (headOf (v "me")) (v "nx")) (.store (nextOf (v "pv")) (v "nx")),
      .ite (.ne (v "nx") cNULL) (.store (prevOf (v "nx")) (v "pv")) .skip,
      .store (armedOf (v "rc")) (.lit 0),
      .xchg "_" (runOf (v "me")) (v "rc"),
      .load "f" (fnOf (v "rc")),
      .load "ar" (argOf (v "rc")),
      .prim "preempt_disable"])
      (seqs [
        .store (scanOf (v "me")) (v "cu"),
        .ite (.eq (v "cu") cNULL) (seqs [
          .load "mn" (minOf (v "me")),
          .load "now" (ticksOf (v "me")),
          .ite (.lt (v "now") (v "mn")) (.assign "more" (.lit 0)) (.assign "st" (.lit 0))]) .skip]),
    unlock "me",
    .ite (.eq (v "due") (.lit 1)) (seqs [
      .prim "callout_fn",
      .xchg "_" (runOf (v "me")) cNULL,
      .prim "preempt_enable"]) .skip])]

/-- `callout_due()`: the stub's unlocked question, whether the hint
has been reached. The hint is read without the lock and may be stale
either way; the model reads any value for it, and no proof reads the
answer. -/
def due : Stmt := seqs [
  .call "hm = callout_peek_min()" (.choose "hm" (.lit 8)),
  .assign "r" (.lit 0),
  .load "now" (ticksOf .cpu),
  .ite (.lt (v "now") (v "hm")) .skip (.assign "r" (.lit 1))]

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
      .br .tt 172,   -- 0
      .choose "op" (.lit 5),   -- 1
      .br (.eq (.var "op") (.lit 0)) 6,   -- 2
      .load "t" (Ref.at "ticks" .cpu),   -- 3
      .store (Ref.at "ticks" .cpu) (.add (.var "t") (.lit 1)),   -- 4
      .jmp 171,   -- 5
      .br (.eq (.var "op") (.lit 1)) 14,   -- 6
      .choose "hm" (.lit 8),   -- 7
      .assign "r" (.lit 0),   -- 8
      .load "now" (Ref.at "ticks" .cpu),   -- 9
      .br (.lt (.var "now") (.var "hm")) 12,   -- 10
      .jmp 13,   -- 11
      .assign "r" (.lit 1),   -- 12
      .jmp 171,   -- 13
      .br (.eq (.var "op") (.lit 2)) 85,   -- 14
      .assign "me" .cpu,   -- 15
      .assign "st" (.lit 0),   -- 16
      .assign "more" (.lit 1),   -- 17
      .br (.eq (.var "more") (.lit 1)) 84,   -- 18
      .prim "intr_disable",   -- 19
      .prim "preempt_disable",   -- 20
      .fetchAdd "tk" (Ref.at "cl_next" (.var "me")) (.lit 1),   -- 21
      .load "sv" (Ref.at "cl_owner" (.var "me")),   -- 22
      .br (.ne (.var "sv") (.var "tk")) 27,   -- 23
      .prim "pause",   -- 24
      .load "sv" (Ref.at "cl_owner" (.var "me")),   -- 25
      .jmp 23,   -- 26
      .br (.eq (.var "st") (.lit 0)) 32,   -- 27
      .load "cu" (Ref.at "chead" (.var "me")),   -- 28
      .store (Ref.at "cmin" (.var "me")) (.sym "CALLOUT_NEVER" 18446744073709551615),   -- 29
      .assign "st" (.lit 1),   -- 30
      .jmp 33,   -- 31
      .load "cu" (Ref.at "cscan" (.var "me")),   -- 32
      .assign "due" (.lit 0),   -- 33
      .assign "n" (.lit 0),   -- 34
      .br (.and (.ne (.var "cu") (.sym "NULL" 0)) (.and (.eq (.var "due") (.lit 0)) (.lt (.var "n") (.sym "CALLOUT_BATCH" 16)))) 48,   -- 35
      .load "rd" (Ref.at "dl" (.var "cu")),   -- 36
      .load "now" (Ref.at "ticks" (.var "me")),   -- 37
      .br (.lt (.var "now") (.var "rd")) 46,   -- 38
      .load "mn" (Ref.at "cmin" (.var "me")),   -- 39
      .br (.lt (.var "rd") (.var "mn")) 43,   -- 40
      .store (Ref.at "cmin" (.var "me")) (.var "rd"),   -- 41
      .jmp 43,   -- 42
      .load "cu" (Ref.at "cnext" (.var "cu")),   -- 43
      .assign "n" (.add (.var "n") (.lit 1)),   -- 44
      .jmp 47,   -- 45
      .assign "due" (.lit 1),   -- 46
      .jmp 35,   -- 47
      .br (.eq (.var "due") (.lit 1)) 66,   -- 48
      .assign "rc" (.var "cu"),   -- 49
      .load "pv" (Ref.at "cprev" (.var "rc")),   -- 50
      .load "nx" (Ref.at "cnext" (.var "rc")),   -- 51
      .store (Ref.at "cscan" (.var "me")) (.var "nx"),   -- 52
      .br (.eq (.var "pv") (.sym "NULL" 0)) 56,   -- 53
      .store (Ref.at "chead" (.var "me")) (.var "nx"),   -- 54
      .jmp 57,   -- 55
      .store (Ref.at "cnext" (.var "pv")) (.var "nx"),   -- 56
      .br (.ne (.var "nx") (.sym "NULL" 0)) 60,   -- 57
      .store (Ref.at "cprev" (.var "nx")) (.var "pv"),   -- 58
      .jmp 60,   -- 59
      .store (Ref.at "armed" (.var "rc")) (.lit 0),   -- 60
      .xchg "_" (Ref.at "crun" (.var "me")) (.var "rc"),   -- 61
      .load "f" (Ref.at "cfn" (.var "rc")),   -- 62
      .load "ar" (Ref.at "carg" (.var "rc")),   -- 63
      .prim "preempt_disable",   -- 64
      .jmp 75,   -- 65
      .store (Ref.at "cscan" (.var "me")) (.var "cu"),   -- 66
      .br (.eq (.var "cu") (.sym "NULL" 0)) 75,   -- 67
      .load "mn" (Ref.at "cmin" (.var "me")),   -- 68
      .load "now" (Ref.at "ticks" (.var "me")),   -- 69
      .br (.lt (.var "now") (.var "mn")) 73,   -- 70
      .assign "more" (.lit 0),   -- 71
      .jmp 74,   -- 72
      .assign "st" (.lit 0),   -- 73
      .jmp 75,   -- 74
      .fetchAdd "_" (Ref.at "cl_owner" (.var "me")) (.lit 1),   -- 75
      .prim "preempt_enable",   -- 76
      .prim "intr_restore",   -- 77
      .br (.eq (.var "due") (.lit 1)) 83,   -- 78
      .prim "callout_fn",   -- 79
      .xchg "_" (Ref.at "crun" (.var "me")) (.sym "NULL" 0),   -- 80
      .prim "preempt_enable",   -- 81
      .jmp 83,   -- 82
      .jmp 18,   -- 83
      .jmp 171,   -- 84
      .choose "co" (.lit 4),   -- 85
      .assign "co" (.add (.var "co") (.lit 1)),   -- 86
      .br (.eq (.var "op") (.lit 3)) 128,   -- 87
      .cas "o" (Ref.at "cown" (.var "co")) (.lit 0) (.lit 2),   -- 88
      .br (.eq (.var "o") (.lit 0)) 127,   -- 89
      .choose "dt" (.lit 3),   -- 90
      .prim "intr_disable",   -- 91
      .assign "me" .cpu,   -- 92
      .prim "preempt_disable",   -- 93
      .fetchAdd "tk" (Ref.at "cl_next" (.var "me")) (.lit 1),   -- 94
      .load "sv" (Ref.at "cl_owner" (.var "me")),   -- 95
      .br (.ne (.var "sv") (.var "tk")) 100,   -- 96
      .prim "pause",   -- 97
      .load "sv" (Ref.at "cl_owner" (.var "me")),   -- 98
      .jmp 96,   -- 99
      .load "a" (Ref.at "armed" (.var "co")),   -- 100
      .br (.ne (.var "a") (.lit 0)) 104,   -- 101
      .prim "callout_bad_set",   -- 102
      .jmp 122,   -- 103
      .load "now" (Ref.at "ticks" (.var "me")),   -- 104
      .assign "d" (.add (.var "now") (.var "dt")),   -- 105
      .store (Ref.at "dl" (.var "co")) (.var "d"),   -- 106
      .store (Ref.at "cfn" (.var "co")) (.var "fn"),   -- 107
      .store (Ref.at "carg" (.var "co")) (.var "arg"),   -- 108
      .store (Ref.at "ccpu" (.var "co")) (.var "me"),   -- 109
      .load "mn" (Ref.at "cmin" (.var "me")),   -- 110
      .br (.lt (.var "d") (.var "mn")) 114,   -- 111
      .store (Ref.at "cmin" (.var "me")) (.var "d"),   -- 112
      .jmp 114,   -- 113
      .load "cu" (Ref.at "chead" (.var "me")),   -- 114
      .store (Ref.at "cnext" (.var "co")) (.var "cu"),   -- 115
      .store (Ref.at "cprev" (.var "co")) (.sym "NULL" 0),   -- 116
      .store (Ref.at "armed" (.var "co")) (.lit 1),   -- 117
      .br (.ne (.var "cu") (.sym "NULL" 0)) 121,   -- 118
      .store (Ref.at "cprev" (.var "cu")) (.var "co"),   -- 119
      .jmp 121,   -- 120
      .store (Ref.at "chead" (.var "me")) (.var "co"),   -- 121
      .fetchAdd "_" (Ref.at "cl_owner" (.var "me")) (.lit 1),   -- 122
      .prim "preempt_enable",   -- 123
      .prim "intr_restore",   -- 124
      .xchg "o" (Ref.at "cown" (.var "co")) (.lit 1),   -- 125
      .jmp 127,   -- 126
      .jmp 171,   -- 127
      .cas "o" (Ref.at "cown" (.var "co")) (.lit 1) (.lit 2),   -- 128
      .br (.eq (.var "o") (.lit 1)) 171,   -- 129
      .assign "removed" (.lit 0),   -- 130
      .load "cc" (Ref.at "ccpu" (.var "co")),   -- 131
      .assign "again" (.lit 1),   -- 132
      .br (.eq (.var "again") (.lit 1)) 169,   -- 133
      .assign "again" (.lit 0),   -- 134
      .prim "intr_disable",   -- 135
      .prim "preempt_disable",   -- 136
      .fetchAdd "tk" (Ref.at "cl_next" (.var "cc")) (.lit 1),   -- 137
      .load "sv" (Ref.at "cl_owner" (.var "cc")),   -- 138
      .br (.ne (.var "sv") (.var "tk")) 143,   -- 139
      .prim "pause",   -- 140
      .load "sv" (Ref.at "cl_owner" (.var "cc")),   -- 141
      .jmp 139,   -- 142
      .load "a" (Ref.at "armed" (.var "co")),   -- 143
      .br (.ne (.var "a") (.lit 0)) 161,   -- 144
      .load "pv" (Ref.at "cprev" (.var "co")),   -- 145
      .load "nx" (Ref.at "cnext" (.var "co")),   -- 146
      .load "sc" (Ref.at "cscan" (.var "cc")),   -- 147
      .br (.eq (.var "sc") (.var "co")) 151,   -- 148
      .store (Ref.at "cscan" (.var "cc")) (.var "nx"),   -- 149
      .jmp 151,   -- 150
      .br (.eq (.var "pv") (.sym "NULL" 0)) 154,   -- 151
      .store (Ref.at "chead" (.var "cc")) (.var "nx"),   -- 152
      .jmp 155,   -- 153
      .store (Ref.at "cnext" (.var "pv")) (.var "nx"),   -- 154
      .br (.ne (.var "nx") (.sym "NULL" 0)) 158,   -- 155
      .store (Ref.at "cprev" (.var "nx")) (.var "pv"),   -- 156
      .jmp 158,   -- 157
      .store (Ref.at "armed" (.var "co")) (.lit 0),   -- 158
      .assign "removed" (.lit 1),   -- 159
      .jmp 165,   -- 160
      .load "rn" (Ref.at "crun" (.var "cc")),   -- 161
      .br (.eq (.var "rn") (.var "co")) 165,   -- 162
      .assign "again" (.lit 1),   -- 163
      .jmp 165,   -- 164
      .fetchAdd "_" (Ref.at "cl_owner" (.var "cc")) (.lit 1),   -- 165
      .prim "preempt_enable",   -- 166
      .prim "intr_restore",   -- 167
      .jmp 133,   -- 168
      .xchg "o" (Ref.at "cown" (.var "co")) (.lit 0),   -- 169
      .jmp 171,   -- 170
      .jmp 0   -- 171
    ]

set_option maxRecDepth 100000 in
theorem prog_eq : prog = progL := by decide

end Time.Callout
