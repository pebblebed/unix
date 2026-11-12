-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang
import model.Sem
import model.Chain
import model.TSO
import model.Tactics
import concurrency.corelock

/-!
# concurrency/turnstile2.lean

The turnstile with its queue by priority level (PLAN.md, "Lending",
(c): descending effective priority, first in first out within a
level, a sleeper whose level changes going to the back of its new
level). A second family beside concurrency/turnstile.lean, which
stays the kernel's until this one is proved and emitted.

A CHECKPOINT (HACKING.md): this file states the program and its
listing (`prog_eq`) and nothing else. No invariant, no theorem about
the queue, no C. concurrency/turnstile2_sim.py runs the same program
on random schedules and checks the structure the invariant will
state; that is evidence, not proof. Owed: the invariant and step
theorem (turnstile2_step), the order (turnstile2_fifo), the x86-TSO
form (turnstile2_tso), the printer.

What differs from turnstile.lean's program:

* Per turnstile and level a head and a tail (`head[ts * NPRIO + p]`,
  `tail[...]`); per thread `tnext`, a back link `tprev`, and `tpri`,
  the level it is queued at.
* `turnstile_block(l, b)` first writes `on[self] = l`, by an atomic
  exchange; then reads the level `p` to sleep at, the caller's
  effective priority (`lend_epri`, concurrency/lend.lean: here a
  choice); then appends the caller at the tail of level `p`. The
  order is the walk's (concurrency/lend_walk.lean): a blocker says
  where it sleeps before it reads what it is lent, and a lender adds
  to an owner's counts before it reads where the owner sleeps, so
  one of the two sees the other.
* `turnstile_wakeone(l)` takes the head of the lowest-numbered level
  that has one (`best`, a scan of at most NPRIO heads; a lower number
  is a higher priority), unlinks it, counts down. "Last waiter" is
  the count reaching 0. Otherwise, if the woken thread is the one
  whose turnstile the lock is using (in turnstile.lean always the
  head; here a later arrival at a better level is woken first and
  leaves with its own), it leaves with the turnstile of the best
  waiter left (a second scan), whose own becomes the lock's.
  turnstile2_sim.py found the unconditional swap losing a turnstile.
* `turnstile_change_pri(l, t, p)`, new: thread `t`, asleep on `l`,
  is unlinked from its level and appended at the back of level `p`;
  nothing if it is there already.
* `on[t]`, a word per thread (in the C a field of the thread, the
  lock it is blocked on): the lock thread `t` sleeps on, 0 none.
  Written by exchange, at the start of the block and in the wake
  after the unlink, both under the chain lock; read under it by the
  test, to call `turnstile_change_pri` only for a thread asleep on
  the lock whose chain it holds, which is the caller's obligation,
  and by the walk, which also reads it with no lock to learn which
  chain to take. Between the block's exchange and its link the word
  names the lock and the thread is on no list yet; the chain lock is
  held throughout, so no mover sees that.
  The exchange is made with the lock's chain lock already held, and
  the walk rests on that: a walker that takes the chain after reading
  `on[t] = l` with no lock finds, at its second read under the chain,
  `t` linked on `l` or `on[t]` changed. Were the exchange moved to
  before the chain's acquire, a walker could hold the chain, read
  `on[t] = l` and find `t` on no list.

All three run under the lock's chain lock, held by the caller. The
scans index `head` at `q` without a bound test: that `q < NPRIO`
whenever a scan loads is an obligation of the invariant (the count
is positive, so some level below NPRIO has a head).
-/

set_option warningAsError true

namespace Concurrency.Turnstile2
open Model

def BLOCKED  : Nat := 0
def RUNNING  : Nat := 1
def WAKING   : Nat := 3
def NTHREADS : Nat := 4
def NT1 : Nat := NTHREADS + 1
def NLOCKS : Nat := 2
def NCHAIN : Nat := 2
def NPRIO : Nat := 4

def cNONE : Expr := .sym "THREAD_NONE" 0
def cTSNONE : Expr := .sym "TURNSTILE_NONE" 0

/-- The word of turnstile `ts` at level `p`. -/
def idx (ts p : Expr) : Expr := .add (.mul ts (.lit NPRIO)) p

def stateOf (t : Expr) : Ref := Ref.at "state" t
def tsOf (t : Expr) : Ref := Ref.at "ts" t
def tnextOf (t : Expr) : Ref := Ref.at "tnext" t
def tprevOf (t : Expr) : Ref := Ref.at "tprev" t
def tpriOf (t : Expr) : Ref := Ref.at "tpri" t
def ltsOf (l : Expr) : Ref := Ref.at "lts" l
def sobjOf (ts : Expr) : Ref := Ref.at "sobj" ts
def headAt (ts p : Expr) : Ref := Ref.at "head" (idx ts p)
def tailAt (ts p : Expr) : Ref := Ref.at "tail" (idx ts p)
def cntOf (ts : Expr) : Ref := Ref.at "cnt" ts
def onOf (t : Expr) : Ref := Ref.at "on" t
def curOf (c : Expr) : Ref := Ref.at "current" c
def blkOf (c : Expr) : Ref := Ref.at "blk" c
def lkNext (b : Expr) : Ref := Ref.at "lk_next" b
def lkOwner (b : Expr) : Ref := Ref.at "lk_owner" b

def chainAcquire : Stmt :=
  Concurrency.CoreLock.acquire (lkNext (.var "b")) (lkOwner (.var "b")) "tk" "sv"
def chainRelease : Stmt := Concurrency.CoreLock.release (lkOwner (.var "b"))

def schedBlock : Stmt :=
  .seq (.xchg "_" (stateOf (.var "self")) (.lit BLOCKED))
  (.seq (.fetchAdd "_" (lkOwner (.var "b")) (.lit 1))
  (.seq (.load "st2" (stateOf (.var "self")))
  (.seq (.«while» (.eq (.var "st2") (.lit BLOCKED))
          (.seq (.prim "pause") (.load "st2" (stateOf (.var "self")))))
        (.xchg "_" (stateOf (.var "self")) (.lit RUNNING)))))

def schedWake : Stmt := .cas "wo" (stateOf (.var "t")) (.lit BLOCKED) (.lit WAKING)

def seqs : List Stmt → Stmt
  | [] => .skip
  | [s] => s
  | s :: r => .seq s (seqs r)

/-- Append thread `x` at the tail of level `p` of `ts`. -/
def append (x : String) : Stmt := seqs [
  .store (tnextOf (.var x)) cNONE,
  .load "tl" (tailAt (.var "ts") (.var "p")),
  .store (tprevOf (.var x)) (.var "tl"),
  .ite (.eq (.var "tl") cNONE)
    (.store (headAt (.var "ts") (.var "p")) (.var x))
    (.store (tnextOf (.var "tl")) (.var x)),
  .store (tailAt (.var "ts") (.var "p")) (.var x),
  .store (tpriOf (.var x)) (.var "p")]

/-- Unlink thread `t` from its level `q` of `ts`. -/
def unlink : Stmt := seqs [
  .load "n" (tnextOf (.var "t")),
  .load "pv" (tprevOf (.var "t")),
  .ite (.eq (.var "pv") cNONE)
    (.store (headAt (.var "ts") (.var "q")) (.var "n"))
    (.store (tnextOf (.var "pv")) (.var "n")),
  .ite (.eq (.var "n") cNONE)
    (.store (tailAt (.var "ts") (.var "q")) (.var "pv"))
    (.store (tprevOf (.var "n")) (.var "pv"))]

/-- The head of the best level that has one, from level `q` up. -/
def best : Stmt := seqs [
  .load "t" (headAt (.var "ts") (.var "q")),
  .«while» (.eq (.var "t") cNONE)
    (seqs [.assign "q" (.add (.var "q") (.lit 1)),
           .load "t" (headAt (.var "ts") (.var "q"))])]

/-- `turnstile_block(l, b)`. -/
def block : Stmt := .block (seqs [
  .load "self" (curOf .cpu),
  .xchg "_" (onOf (.var "self")) (.var "l"),
  .call "p = lend_epri(self, base)" (.choose "p" (.lit NPRIO)),
  .load "ts" (ltsOf (.var "l")),
  .ite (.eq (.var "ts") cTSNONE)
    (seqs [.load "ts" (tsOf (.var "self")),
           .store (ltsOf (.var "l")) (.var "ts"),
           .store (sobjOf (.var "ts")) (.var "l")])
    .skip,
  append "self",
  .load "c" (cntOf (.var "ts")),
  .store (cntOf (.var "ts")) (.add (.var "c") (.lit 1)),
  .prim "turnstile_count",
  .store (blkOf .cpu) (.var "b"),
  .call "sched_block()" schedBlock])

/-- `more = turnstile_wakeone(l)`. -/
def wakeone : Stmt := .block (seqs [
  .load "ts" (ltsOf (.var "l")),
  .ite (.eq (.var "ts") cTSNONE) (.seq (.assign "more" (.lit 0)) .ret) .skip,
  .assign "q" (.lit 0),
  best,
  unlink,
  .xchg "_" (onOf (.var "t")) (.lit 0),
  .load "c" (cntOf (.var "ts")),
  .store (cntOf (.var "ts")) (.sub (.var "c") (.lit 1)),
  .ite (.eq (.var "c") (.lit 1))
    (seqs [.store (ltsOf (.var "l")) cTSNONE,
           .store (sobjOf (.var "ts")) (.sym "NULL" 0),
           .assign "more" (.lit 0)])
    (seqs [.load "m" (tsOf (.var "t")),
           .ite (.eq (.var "m") (.var "ts"))
             (seqs [.assign "w" (.var "t"),
                    best,
                    .load "m" (tsOf (.var "t")),
                    .store (tsOf (.var "w")) (.var "m"),
                    .store (tsOf (.var "t")) (.var "ts"),
                    .assign "t" (.var "w")])
             .skip,
           .assign "more" (.lit 1)]),
  .call "sched_wake(t)" schedWake])

/-- `turnstile_change_pri(l, t, p)`: thread `t`, asleep on `l`, moves
to the back of level `p`. -/
def changePri : Stmt := .block (seqs [
  .load "ts" (ltsOf (.var "l")),
  .load "q" (tpriOf (.var "t")),
  .ite (.eq (.var "q") (.var "p")) .ret .skip,
  unlink,
  append "t"])

def initCpu : Stmt :=
  .seq (.xchg "_" (curOf .cpu) (.add .cpu (.lit 1)))
  (.seq (.xchg "_" (stateOf (.add .cpu (.lit 1))) (.lit RUNNING))
        (.xchg "_" (tsOf (.add .cpu (.lit 1))) (.add .cpu (.lit 1))))

def test : Stmt :=
  .seq initCpu
    (.«while» .tt
      (seqs [.choose "l" (.lit NLOCKS),
             .assign "l" (.add (.var "l") (.lit 1)),
             .assign "b" (.add (.mod (.var "l") (.lit NCHAIN)) (.lit 1)),
             chainAcquire,
             .choose "op" (.lit 3),
             .ite (.eq (.var "op") (.lit 0))
               block
               (.seq (.ite (.eq (.var "op") (.lit 1))
                       wakeone
                       (seqs [.choose "p" (.lit NPRIO),
                              .choose "t" (.lit NT1),
                              .load "m" (onOf (.var "t")),
                              .ite (.eq (.var "m") (.var "l")) changePri .skip]))
                     chainRelease)]))

def prog : List Instr := compile test 0

set_option maxRecDepth 20000 in
theorem prog_length : prog.length = 125 := by decide

set_option maxRecDepth 20000 in
theorem prog_eq : prog =
    [
      .xchg "_" (Ref.at "current" .cpu) (.add .cpu (.lit 1)),   -- 0
      .xchg "_" (Ref.at "state" (.add .cpu (.lit 1))) (.lit 1),   -- 1
      .xchg "_" (Ref.at "ts" (.add .cpu (.lit 1))) (.add .cpu (.lit 1)),   -- 2
      .br .tt 125,   -- 3
      .choose "l" (.lit 2),   -- 4
      .assign "l" (.add (.var "l") (.lit 1)),   -- 5
      .assign "b" (.add (.mod (.var "l") (.lit 2)) (.lit 1)),   -- 6
      .prim "preempt_disable",   -- 7
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 8
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 9
      .br (.ne (.var "sv") (.var "tk")) 14,   -- 10
      .prim "pause",   -- 11
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 12
      .jmp 10,   -- 13
      .choose "op" (.lit 3),   -- 14
      .br (.eq (.var "op") (.lit 0)) 47,   -- 15
      .load "self" (Ref.at "current" .cpu),   -- 16
      .xchg "_" (Ref.at "on" (.var "self")) (.var "l"),   -- 17
      .choose "p" (.lit 4),   -- 18
      .load "ts" (Ref.at "lts" (.var "l")),   -- 19
      .br (.eq (.var "ts") (.sym "TURNSTILE_NONE" 0)) 25,   -- 20
      .load "ts" (Ref.at "ts" (.var "self")),   -- 21
      .store (Ref.at "lts" (.var "l")) (.var "ts"),   -- 22
      .store (Ref.at "sobj" (.var "ts")) (.var "l"),   -- 23
      .jmp 25,   -- 24
      .store (Ref.at "tnext" (.var "self")) (.sym "THREAD_NONE" 0),   -- 25
      .load "tl" (Ref.at "tail" (.add (.mul (.var "ts") (.lit 4)) (.var "p"))),   -- 26
      .store (Ref.at "tprev" (.var "self")) (.var "tl"),   -- 27
      .br (.eq (.var "tl") (.sym "THREAD_NONE" 0)) 31,   -- 28
      .store (Ref.at "head" (.add (.mul (.var "ts") (.lit 4)) (.var "p"))) (.var "self"),   -- 29
      .jmp 32,   -- 30
      .store (Ref.at "tnext" (.var "tl")) (.var "self"),   -- 31
      .store (Ref.at "tail" (.add (.mul (.var "ts") (.lit 4)) (.var "p"))) (.var "self"),   -- 32
      .store (Ref.at "tpri" (.var "self")) (.var "p"),   -- 33
      .load "c" (Ref.at "cnt" (.var "ts")),   -- 34
      .store (Ref.at "cnt" (.var "ts")) (.add (.var "c") (.lit 1)),   -- 35
      .prim "turnstile_count",   -- 36
      .store (Ref.at "blk" .cpu) (.var "b"),   -- 37
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 38
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 39
      .load "st2" (Ref.at "state" (.var "self")),   -- 40
      .br (.eq (.var "st2") (.lit 0)) 45,   -- 41
      .prim "pause",   -- 42
      .load "st2" (Ref.at "state" (.var "self")),   -- 43
      .jmp 41,   -- 44
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 45
      .jmp 124,   -- 46
      .br (.eq (.var "op") (.lit 1)) 93,   -- 47
      .load "ts" (Ref.at "lts" (.var "l")),   -- 48
      .br (.eq (.var "ts") (.sym "TURNSTILE_NONE" 0)) 53,   -- 49
      .assign "more" (.lit 0),   -- 50
      .jmp 92,   -- 51
      .jmp 53,   -- 52
      .assign "q" (.lit 0),   -- 53
      .load "t" (Ref.at "head" (.add (.mul (.var "ts") (.lit 4)) (.var "q"))),   -- 54
      .br (.eq (.var "t") (.sym "THREAD_NONE" 0)) 59,   -- 55
      .assign "q" (.add (.var "q") (.lit 1)),   -- 56
      .load "t" (Ref.at "head" (.add (.mul (.var "ts") (.lit 4)) (.var "q"))),   -- 57
      .jmp 55,   -- 58
      .load "n" (Ref.at "tnext" (.var "t")),   -- 59
      .load "pv" (Ref.at "tprev" (.var "t")),   -- 60
      .br (.eq (.var "pv") (.sym "THREAD_NONE" 0)) 64,   -- 61
      .store (Ref.at "head" (.add (.mul (.var "ts") (.lit 4)) (.var "q"))) (.var "n"),   -- 62
      .jmp 65,   -- 63
      .store (Ref.at "tnext" (.var "pv")) (.var "n"),   -- 64
      .br (.eq (.var "n") (.sym "THREAD_NONE" 0)) 68,   -- 65
      .store (Ref.at "tail" (.add (.mul (.var "ts") (.lit 4)) (.var "q"))) (.var "pv"),   -- 66
      .jmp 69,   -- 67
      .store (Ref.at "tprev" (.var "n")) (.var "pv"),   -- 68
      .xchg "_" (Ref.at "on" (.var "t")) (.lit 0),   -- 69
      .load "c" (Ref.at "cnt" (.var "ts")),   -- 70
      .store (Ref.at "cnt" (.var "ts")) (.sub (.var "c") (.lit 1)),   -- 71
      .br (.eq (.var "c") (.lit 1)) 77,   -- 72
      .store (Ref.at "lts" (.var "l")) (.sym "TURNSTILE_NONE" 0),   -- 73
      .store (Ref.at "sobj" (.var "ts")) (.sym "NULL" 0),   -- 74
      .assign "more" (.lit 0),   -- 75
      .jmp 91,   -- 76
      .load "m" (Ref.at "ts" (.var "t")),   -- 77
      .br (.eq (.var "m") (.var "ts")) 90,   -- 78
      .assign "w" (.var "t"),   -- 79
      .load "t" (Ref.at "head" (.add (.mul (.var "ts") (.lit 4)) (.var "q"))),   -- 80
      .br (.eq (.var "t") (.sym "THREAD_NONE" 0)) 85,   -- 81
      .assign "q" (.add (.var "q") (.lit 1)),   -- 82
      .load "t" (Ref.at "head" (.add (.mul (.var "ts") (.lit 4)) (.var "q"))),   -- 83
      .jmp 81,   -- 84
      .load "m" (Ref.at "ts" (.var "t")),   -- 85
      .store (Ref.at "ts" (.var "w")) (.var "m"),   -- 86
      .store (Ref.at "ts" (.var "t")) (.var "ts"),   -- 87
      .assign "t" (.var "w"),   -- 88
      .jmp 90,   -- 89
      .assign "more" (.lit 1),   -- 90
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 91
      .jmp 122,   -- 92
      .choose "p" (.lit 4),   -- 93
      .choose "t" (.lit 5),   -- 94
      .load "m" (Ref.at "on" (.var "t")),   -- 95
      .br (.eq (.var "m") (.var "l")) 122,   -- 96
      .load "ts" (Ref.at "lts" (.var "l")),   -- 97
      .load "q" (Ref.at "tpri" (.var "t")),   -- 98
      .br (.eq (.var "q") (.var "p")) 102,   -- 99
      .jmp 121,   -- 100
      .jmp 102,   -- 101
      .load "n" (Ref.at "tnext" (.var "t")),   -- 102
      .load "pv" (Ref.at "tprev" (.var "t")),   -- 103
      .br (.eq (.var "pv") (.sym "THREAD_NONE" 0)) 107,   -- 104
      .store (Ref.at "head" (.add (.mul (.var "ts") (.lit 4)) (.var "q"))) (.var "n"),   -- 105
      .jmp 108,   -- 106
      .store (Ref.at "tnext" (.var "pv")) (.var "n"),   -- 107
      .br (.eq (.var "n") (.sym "THREAD_NONE" 0)) 111,   -- 108
      .store (Ref.at "tail" (.add (.mul (.var "ts") (.lit 4)) (.var "q"))) (.var "pv"),   -- 109
      .jmp 112,   -- 110
      .store (Ref.at "tprev" (.var "n")) (.var "pv"),   -- 111
      .store (Ref.at "tnext" (.var "t")) (.sym "THREAD_NONE" 0),   -- 112
      .load "tl" (Ref.at "tail" (.add (.mul (.var "ts") (.lit 4)) (.var "p"))),   -- 113
      .store (Ref.at "tprev" (.var "t")) (.var "tl"),   -- 114
      .br (.eq (.var "tl") (.sym "THREAD_NONE" 0)) 118,   -- 115
      .store (Ref.at "head" (.add (.mul (.var "ts") (.lit 4)) (.var "p"))) (.var "t"),   -- 116
      .jmp 119,   -- 117
      .store (Ref.at "tnext" (.var "tl")) (.var "t"),   -- 118
      .store (Ref.at "tail" (.add (.mul (.var "ts") (.lit 4)) (.var "p"))) (.var "t"),   -- 119
      .store (Ref.at "tpri" (.var "t")) (.var "p"),   -- 120
      .jmp 122,   -- 121
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 122
      .prim "preempt_enable",   -- 123
      .jmp 3   -- 124
    ] := by
  decide

end Concurrency.Turnstile2
