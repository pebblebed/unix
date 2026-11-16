-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang
import model.Sem
import model.Tactics

/-!
# vm/space_switch.lean

The address-space switch, the eviction's handler, the eviction and
the last put as programs: `space_switch`, `space_leave`
(XCALL_SPACE_LEAVE's handler), `space_evict` and `space_put`, emitted
as vm/space_switch.c by vm/space_switch_gen.lean since 2026-11-16
(PLAN.md, v7c2, step 4; until then they were trusted C in
arch/x86_64/hal/mmu.c, concurrency/xcall_handlers.c and vm/space.c,
and this module a model of them: v7c, step 2). The invariant is
vm/space_switch_inv.lean, the step theorem vm/space_switch_step.lean,
what follows vm/space_switch_thm.lean, the masked stretch's bound
vm/space_switch_masked.lean. vm/space_evict.lean is
the protocol's first model (v7b), four steps a switch and the
eviction's read and the handler each one; this is the same protocol
an instruction a step, and vm/space_evict_sim.py is its simulator.

## The words

`space[c]` is ccb.space and `cr3[c]` the root CPU `c` has loaded: 0
none (before the CPU's first switch), 1 the kernel space, 2 and up
user spaces. `cpus[S * STRIDE + c]` is bit `c` of `S->cpus`, a word
a bit: a locked OR or AND of one bit of the mask is an exchange of
one cell, exactly, and the cells of a column are CPU `c`'s own,
which no other CPU writes. `members[r * STRIDE + t]` is bit `t` of
the copy of the mask that initiator `r`'s eviction read, and
`owe[r * STRIDE + t]` the cross-call's state as its caller sees it
(below): the space `r`'s request names while target `t` owes it a
run, else 0. `own[X]` is the test's: the CPU, plus one, on which
space `X`'s thread is the current thread, 0 while that thread runs
nowhere. `gone[X]` is a ghost word, set once `X` is destroyed.

## The programs

`switchOn` is `space_switch(T)` with `me` this CPU: the mask of
interrupts, the read of ccb.space, the two joins (kernel_cpus, which
no proof here reads, is a primitive), the store of ccb.space, the
root load, the leave of the old space's mask unless there was none
or it is the target, the unmask. `leaveOn` is the handler: the read
of ccb.space and, if it is the request's space, the switch to the
kernel space. `evict` is `space_evict(S)`: the read of the mask and
the cross-call. `put` is `space_put(S)`: the count, and for the last
reference the eviction and the destroy.

Three things are written under the text of a call, the model inside
(HACKING.md, recipe 7; vm/space.lean does the same for its trusted
primitives).

* The mask's read, one acquire load in the C, is a loop of loads, a
  cell a step, into `members`, before any push. Every execution of
  the C is one of the model's (the loads adjacent), and the model
  has more: a bit may be read after another CPU has left.
* The cross-call, `xcall(XCALL_SPACE_LEAVE, S, members)`, is not
  concurrency/xcall2.lean's program again but what its theorems
  leave to a caller: a push to each member but this CPU (`owe` set),
  the handler here if this CPU is a member (xcall_run_self:
  preemption off, interrupts on), and a wait until no target owes.
  A target's stub runs the handler and then clears `owe`. That a
  handler runs only where a counted mailbox owes it, with the
  initiator's argument, and that the initiator returns only when
  none owes, are xcall2.lean's `run_owed`, `push_fresh` and
  `wait_covers`; joining the two programs is owed (PLAN.md, v7c).
  The waiting initiator's poll of its own mailbox (xcall_poll,
  masked) is not a statement here: it runs handlers on this CPU
  with interrupts masked, which to these words is the CPU's stub
  running while the thread level stands in the wait, whose pcs are
  unmasked; the same instructions on the same words.
* The count, `n = __atomic_fetch_sub(&S->refs, 1, ...)`, is a
  `choose`: no proof here reads the count. What the eviction needs
  of its caller is not a number but the callers' proviso, and the
  test states that as the thread's token (below).

## The test, and the two levels of a CPU

`n + n` agents run `test`, as concurrency/xcall_irq.lean's: agent
`c < n` is CPU `c`'s thread level and agent `n + c` its interrupt
level. A thread level, each round, does one of: `attach` (space
`X`'s thread comes to run here: `own[X]` from 0 to this CPU, by a
compare-and-swap, so a space's thread is on one CPU at a time),
`detach` (it leaves, the root still loaded: the lazy root), `enter`
(hal/user.c's uaccess_enter: the compare of ccb.space with the
thread's space and the switch; the return to ring 3 is the same
entered masked, a run of this one), `exit` (the thread's space
cleared, v7e, then `space_put`: `own` is never given back, so no
thread of the space runs again). An interrupt level's round is the
stub: pick a request, and if this CPU owes it, the handler and the
acknowledgement. One thread a space is the test's limit: a thread
that moves from CPU to CPU leaves its lazy root on each, which is
the eviction's whole work; a space's several threads are several
tokens and a count, owed.

The interrupt discipline (`Allowed`, in the invariant's module): an
interrupt level leaves pc 0 only while its thread level is outside
`masked`, the pcs from after a switch's `intr_off` to its
`intr_on`; a thread level steps only while its interrupt level is at
pc 0. The masking is a `prim` here and a set of pcs there; the two
agree (`masked_is`).

Assumptions beyond the model. Sequential consistency (the cells are
locked instructions; ccb.space is read by its own CPU alone; the
x86-TSO form is owed). One thread a space. `n ≤ STRIDE`. The C
compiler. No wrap.
-/

set_option warningAsError true

namespace VM.Switch
open Model

/-- The stride of a space's and a request's per-CPU words in the
model; the C has no such number (a bit of a mask; a member of a
set). Every CPU's index is below it. -/
def STRIDE : Nat := 4096

def v (x : String) : Expr := .var x
def slot (a b : Expr) : Expr := .add (.mul a (.sym "MAX_CPUS" STRIDE)) b
def maxCpus : Expr := .sym "MAX_CPUS" STRIDE
/-- The kernel space. -/
def KERNEL : Nat := 1
def cKERNEL : Expr := .sym "&kernel_space" KERNEL
def spaceOf (c : Expr) : Ref := Ref.at "space" c
def cr3Of (c : Expr) : Ref := Ref.at "cr3" c
def cellOf (S c : Expr) : Ref := Ref.at "cpus" (slot S c)
def memOf (r t : Expr) : Ref := Ref.at "members" (slot r t)
def oweOf (r t : Expr) : Ref := Ref.at "owe" (slot r t)
def ownOf (X : Expr) : Ref := Ref.at "own" X
def goneOf (X : Expr) : Ref := Ref.at "gone" X

def seqs : List Stmt → Stmt
  | [] => .skip
  | [a] => a
  | a :: r => .seq a (seqs r)

/-- `space_switch(T)`, `me` this CPU. -/
def switchOn : Stmt :=
  seqs [
    .prim "intr_off",
    .load "old" (spaceOf (v "me")),
    .prim "join_kernel",
    .call "__atomic_fetch_or(&T->cpus, bit, __ATOMIC_SEQ_CST)"
      (.xchg "_" (cellOf (v "T") (v "me")) (.lit 1)),
    .store (spaceOf (v "me")) (v "T"),
    .call "write_cr3(T->root)" (.store (cr3Of (v "me")) (v "T")),
    .ite (.and (.ne (v "old") (.lit 0)) (.ne (v "old") (v "T")))
      (.call "__atomic_fetch_and(&old->cpus, ~bit, __ATOMIC_SEQ_CST)"
        (.xchg "_" (cellOf (v "old") (v "me")) (.lit 0)))
      .skip,
    .prim "intr_on"]

/-- XCALL_SPACE_LEAVE's handler, `arg` the request's space: if this
CPU's ccb.space is that space, the switch to the kernel space. -/
def leaveOn : Stmt :=
  seqs [
    .load "cur" (spaceOf (v "me")),
    .ite (.eq (v "cur") (v "arg"))
      (.call "space_switch(&kernel_space)" (.seq (.assign "T" cKERNEL) switchOn))
      .skip]

/-- The mask's read, a cell a step, into the request's copy. -/
def readMask : Stmt :=
  seqs [
    .assign "t" (.lit 0),
    .«while» (.lt (v "t") maxCpus) (seqs [
      .load "x" (cellOf (v "S") (v "t")),
      .store (memOf (v "me") (v "t")) (v "x"),
      .assign "t" (.add (v "t") (.lit 1))])]

/-- The cross-call as its caller sees it: the pushes, this CPU's own
run of the handler, the wait. -/
def xcallOn : Stmt :=
  seqs [
    .assign "t" (.lit 0),
    .«while» (.lt (v "t") maxCpus) (seqs [
      .load "x" (memOf (v "me") (v "t")),
      .ite (.and (.ne (v "t") (v "me")) (.ne (v "x") (.lit 0)))
        (.store (oweOf (v "me") (v "t")) (v "S"))
        .skip,
      .assign "t" (.add (v "t") (.lit 1))]),
    .load "x" (memOf (v "me") (v "me")),
    .ite (.ne (v "x") (.lit 0))
      (.seq (.assign "arg" (v "S")) leaveOn)
      .skip,
    .assign "t" (.lit 0),
    .«while» (.lt (v "t") maxCpus) (seqs [
      .load "d" (oweOf (v "me") (v "t")),
      .«while» (.ne (v "d") (.lit 0)) (seqs [
        .prim "pause",
        .load "d" (oweOf (v "me") (v "t"))]),
      .assign "t" (.add (v "t") (.lit 1))])]

/-- `space_evict(S)`. -/
def evict : Stmt :=
  seqs [
    .call "members = __atomic_load_n(&S->cpus, __ATOMIC_ACQUIRE)" readMask,
    .call "xcall(XCALL_SPACE_LEAVE, (uint64_t)S, members)" xcallOn]

/-- `space_destroy(S)` as far as this module reads it: the check that
the mask is empty, a cell a step; the path of its panic is dead
(`check_dead`). The destroy itself is vm/space.lean's. -/
def destroyOn : Stmt :=
  seqs [
    .assign "t" (.lit 0),
    .«while» (.lt (v "t") maxCpus) (seqs [
      .load "x" (cellOf (v "S") (v "t")),
      .ite (.ne (v "x") (.lit 0)) (.prim "space_bad_set") .skip,
      .assign "t" (.add (v "t") (.lit 1))]),
    .ghost (.store (goneOf (v "S")) (.lit 1))]

/-- `space_put(S)`. -/
def put : Stmt :=
  seqs [
    .call "n = __atomic_fetch_sub(&S->refs, 1, __ATOMIC_ACQ_REL)" (.choose "n" (.lit 3)),
    .ite (.eq (v "n") (.lit 1))
      (seqs [.call "space_evict(S)" evict, .call "space_destroy(S)" destroyOn])
      .skip]

/-- hal/user.c's uaccess_enter: the compare and the switch to the
thread's space. -/
def enter : Stmt :=
  seqs [
    .load "cur" (spaceOf (v "me")),
    .ite (.ne (v "cur") (v "att"))
      (.call "space_switch(t->space)" (.seq (.assign "T" (v "att")) switchOn))
      .skip]

/-- A thread level's round. -/
def thrRound : Stmt :=
  seqs [
    .assign "me" .cpu,
    .choose "op" (.lit 4),
    .ite (.eq (v "op") (.lit 0))
      (.ite (.eq (v "att") (.lit 0))
        (seqs [
          .choose "X" (.lit STRIDE),
          .assign "X" (.add (v "X") (.lit 2)),
          .cas "o" (ownOf (v "X")) (.lit 0) (.add (v "me") (.lit 1)),
          .ite (.eq (v "o") (.lit 0)) (.assign "att" (v "X")) .skip])
        .skip)
    (.ite (.eq (v "op") (.lit 1))
      (.ite (.ne (v "att") (.lit 0))
        (seqs [
          .assign "h" (v "att"),
          .assign "att" (.lit 0),
          .store (ownOf (v "h")) (.lit 0)])
        .skip)
    (.ite (.eq (v "op") (.lit 2))
      (.ite (.ne (v "att") (.lit 0)) enter .skip)
      (.ite (.ne (v "att") (.lit 0))
        (seqs [
          .assign "S" (v "att"),
          .assign "att" (.lit 0),
          .call "space_put(S)" put])
        .skip)))]

/-- An interrupt level's round: the stub, one request. -/
def stubRound : Stmt :=
  seqs [
    .choose "me" (.lit STRIDE),
    .choose "q" (.lit STRIDE),
    .load "arg" (oweOf (v "q") (v "me")),
    .ite (.ne (v "arg") (.lit 0))
      (seqs [leaveOn, .store (oweOf (v "q") (v "me")) (.lit 0)])
      .skip]

/-- What every agent runs. -/
def test : Stmt :=
  .«while» .tt
    (.seq (.choose "do" (.lit 2))
      (.ite (.eq (v "do") (.lit 0)) thrRound stubRound))

def prog : List Instr := compile test 0

set_option maxRecDepth 8000 in
/-- The flat form (119 instructions), so pcs can be named. -/
theorem prog_eq : prog =
    [
      .br .tt 119,   -- 0
      .choose "do" (.lit 2),   -- 1
      .br (.eq (.var "do") (.lit 0)) 98,   -- 2
      .assign "me" .cpu,   -- 3
      .choose "op" (.lit 4),   -- 4
      .br (.eq (.var "op") (.lit 0)) 15,   -- 5
      .br (.eq (.var "att") (.lit 0)) 14,   -- 6
      .choose "X" (.lit 4096),   -- 7
      .assign "X" (.add (.var "X") (.lit 2)),   -- 8
      .cas "o" (Ref.at "own" (.var "X")) (.lit 0) (.add (.var "me") (.lit 1)),   -- 9
      .br (.eq (.var "o") (.lit 0)) 13,   -- 10
      .assign "att" (.var "X"),   -- 11
      .jmp 13,   -- 12
      .jmp 14,   -- 13
      .jmp 97,   -- 14
      .br (.eq (.var "op") (.lit 1)) 22,   -- 15
      .br (.ne (.var "att") (.lit 0)) 21,   -- 16
      .assign "h" (.var "att"),   -- 17
      .assign "att" (.lit 0),   -- 18
      .store (Ref.at "own" (.var "h")) (.lit 0),   -- 19
      .jmp 21,   -- 20
      .jmp 97,   -- 21
      .br (.eq (.var "op") (.lit 2)) 40,   -- 22
      .br (.ne (.var "att") (.lit 0)) 39,   -- 23
      .load "cur" (Ref.at "space" (.var "me")),   -- 24
      .br (.ne (.var "cur") (.var "att")) 38,   -- 25
      .assign "T" (.var "att"),   -- 26
      .prim "intr_off",   -- 27
      .load "old" (Ref.at "space" (.var "me")),   -- 28
      .prim "join_kernel",   -- 29
      .xchg "_" (Ref.at "cpus" (.add (.mul (.var "T") (.sym "MAX_CPUS" 4096)) (.var "me"))) (.lit 1),   -- 30
      .store (Ref.at "space" (.var "me")) (.var "T"),   -- 31
      .store (Ref.at "cr3" (.var "me")) (.var "T"),   -- 32
      .br (.and (.ne (.var "old") (.lit 0)) (.ne (.var "old") (.var "T"))) 36,   -- 33
      .xchg "_" (Ref.at "cpus" (.add (.mul (.var "old") (.sym "MAX_CPUS" 4096)) (.var "me"))) (.lit 0),   -- 34
      .jmp 36,   -- 35
      .prim "intr_on",   -- 36
      .jmp 38,   -- 37
      .jmp 39,   -- 38
      .jmp 97,   -- 39
      .br (.ne (.var "att") (.lit 0)) 97,   -- 40
      .assign "S" (.var "att"),   -- 41
      .assign "att" (.lit 0),   -- 42
      .choose "n" (.lit 3),   -- 43
      .br (.eq (.var "n") (.lit 1)) 96,   -- 44
      .assign "t" (.lit 0),   -- 45
      .br (.lt (.var "t") (.sym "MAX_CPUS" 4096)) 51,   -- 46
      .load "x" (Ref.at "cpus" (.add (.mul (.var "S") (.sym "MAX_CPUS" 4096)) (.var "t"))),   -- 47
      .store (Ref.at "members" (.add (.mul (.var "me") (.sym "MAX_CPUS" 4096)) (.var "t"))) (.var "x"),   -- 48
      .assign "t" (.add (.var "t") (.lit 1)),   -- 49
      .jmp 46,   -- 50
      .assign "t" (.lit 0),   -- 51
      .br (.lt (.var "t") (.sym "MAX_CPUS" 4096)) 59,   -- 52
      .load "x" (Ref.at "members" (.add (.mul (.var "me") (.sym "MAX_CPUS" 4096)) (.var "t"))),   -- 53
      .br (.and (.ne (.var "t") (.var "me")) (.ne (.var "x") (.lit 0))) 57,   -- 54
      .store (Ref.at "owe" (.add (.mul (.var "me") (.sym "MAX_CPUS" 4096)) (.var "t"))) (.var "S"),   -- 55
      .jmp 57,   -- 56
      .assign "t" (.add (.var "t") (.lit 1)),   -- 57
      .jmp 52,   -- 58
      .load "x" (Ref.at "members" (.add (.mul (.var "me") (.sym "MAX_CPUS" 4096)) (.var "me"))),   -- 59
      .br (.ne (.var "x") (.lit 0)) 77,   -- 60
      .assign "arg" (.var "S"),   -- 61
      .load "cur" (Ref.at "space" (.var "me")),   -- 62
      .br (.eq (.var "cur") (.var "arg")) 76,   -- 63
      .assign "T" (.sym "&kernel_space" 1),   -- 64
      .prim "intr_off",   -- 65
      .load "old" (Ref.at "space" (.var "me")),   -- 66
      .prim "join_kernel",   -- 67
      .xchg "_" (Ref.at "cpus" (.add (.mul (.var "T") (.sym "MAX_CPUS" 4096)) (.var "me"))) (.lit 1),   -- 68
      .store (Ref.at "space" (.var "me")) (.var "T"),   -- 69
      .store (Ref.at "cr3" (.var "me")) (.var "T"),   -- 70
      .br (.and (.ne (.var "old") (.lit 0)) (.ne (.var "old") (.var "T"))) 74,   -- 71
      .xchg "_" (Ref.at "cpus" (.add (.mul (.var "old") (.sym "MAX_CPUS" 4096)) (.var "me"))) (.lit 0),   -- 72
      .jmp 74,   -- 73
      .prim "intr_on",   -- 74
      .jmp 76,   -- 75
      .jmp 77,   -- 76
      .assign "t" (.lit 0),   -- 77
      .br (.lt (.var "t") (.sym "MAX_CPUS" 4096)) 86,   -- 78
      .load "d" (Ref.at "owe" (.add (.mul (.var "me") (.sym "MAX_CPUS" 4096)) (.var "t"))),   -- 79
      .br (.ne (.var "d") (.lit 0)) 84,   -- 80
      .prim "pause",   -- 81
      .load "d" (Ref.at "owe" (.add (.mul (.var "me") (.sym "MAX_CPUS" 4096)) (.var "t"))),   -- 82
      .jmp 80,   -- 83
      .assign "t" (.add (.var "t") (.lit 1)),   -- 84
      .jmp 78,   -- 85
      .assign "t" (.lit 0),   -- 86
      .br (.lt (.var "t") (.sym "MAX_CPUS" 4096)) 94,   -- 87
      .load "x" (Ref.at "cpus" (.add (.mul (.var "S") (.sym "MAX_CPUS" 4096)) (.var "t"))),   -- 88
      .br (.ne (.var "x") (.lit 0)) 92,   -- 89
      .prim "space_bad_set",   -- 90
      .jmp 92,   -- 91
      .assign "t" (.add (.var "t") (.lit 1)),   -- 92
      .jmp 87,   -- 93
      .store (Ref.at "gone" (.var "S")) (.lit 1),   -- 94
      .jmp 96,   -- 95
      .jmp 97,   -- 96
      .jmp 118,   -- 97
      .choose "me" (.lit 4096),   -- 98
      .choose "q" (.lit 4096),   -- 99
      .load "arg" (Ref.at "owe" (.add (.mul (.var "q") (.sym "MAX_CPUS" 4096)) (.var "me"))),   -- 100
      .br (.ne (.var "arg") (.lit 0)) 118,   -- 101
      .load "cur" (Ref.at "space" (.var "me")),   -- 102
      .br (.eq (.var "cur") (.var "arg")) 116,   -- 103
      .assign "T" (.sym "&kernel_space" 1),   -- 104
      .prim "intr_off",   -- 105
      .load "old" (Ref.at "space" (.var "me")),   -- 106
      .prim "join_kernel",   -- 107
      .xchg "_" (Ref.at "cpus" (.add (.mul (.var "T") (.sym "MAX_CPUS" 4096)) (.var "me"))) (.lit 1),   -- 108
      .store (Ref.at "space" (.var "me")) (.var "T"),   -- 109
      .store (Ref.at "cr3" (.var "me")) (.var "T"),   -- 110
      .br (.and (.ne (.var "old") (.lit 0)) (.ne (.var "old") (.var "T"))) 114,   -- 111
      .xchg "_" (Ref.at "cpus" (.add (.mul (.var "old") (.sym "MAX_CPUS" 4096)) (.var "me"))) (.lit 0),   -- 112
      .jmp 114,   -- 113
      .prim "intr_on",   -- 114
      .jmp 116,   -- 115
      .store (Ref.at "owe" (.add (.mul (.var "q") (.sym "MAX_CPUS" 4096)) (.var "me"))) (.lit 0),   -- 116
      .jmp 118,   -- 117
      .jmp 0   -- 118
    ] := by
  decide

end VM.Switch
