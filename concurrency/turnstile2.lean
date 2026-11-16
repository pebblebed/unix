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

A CHECKPOINT (HACKING.md): this file states the program, its
listing (`prog_eq`) and the table of its pcs against the listing
before T.2b, and nothing else. No invariant, no theorem about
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
  exchange; then gives back what the lock's turnstile lends it
  (`lend_return`, concurrency/lend.lean's `giveBack`, as
  concurrency/lend_walk2.lean calls it: with the release that wakes
  one, a thread woken and beaten to the lock again is no longer the
  one to lend to); then reads the level `p` to sleep at, the caller's
  effective priority (`lend_epri`); then appends the caller at the
  tail of level `p`. Lending's words are not modelled here, so
  `lend_return` is a primitive with no effect on modelled state and
  `lend_epri` a choice. The order is the walk's
  (concurrency/lend_walk2.lean): a blocker says where it sleeps
  before it reads what it is lent, and a lender adds to an owner's
  counts before it reads where the owner sleeps, so one of the two
  sees the other.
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

All three run under the lock's chain lock, held by the caller.

The test's sizes: three locks, four chains, sixteen threads. They
were two, two and four until 2026-11-16 (PLAN.md, "G8b"), and eight
threads until G8k, and no proof reads them but the two choices'
bounds. They are what concurrency/lendlock_view.lean needs to read
concurrency/lendlock.lean's queue as a run of this program: that
listing has three locks, each its own chain (four chains here make
a lock's chain `l + 1`, its own), and each of its CPUs is two agents
of this program, so the kernel's MAX_CPUS = 8 CPUs (scheduler/ccb.h)
are sixteen threads here.

## The table of pcs, before and after the return (PLAN.md, T.2b)

The return is pc 18, one instruction; every pc from 18 up before it
is one more now, its jump targets with it (`old2new`, `fresh`). The
step files were renumbered by that table: an old range from 18 keeps
18 as its lower bound, since the return's pc is after the exchange
and the state there is the state the choice of `p` sees.

    before      now         what
    0 .. 17     same        the prologue, the chain lock, the exchange
    18 .. 124   + 1         from the choice of `p` to the loop's end
                18          `lend_return(l, self)` (new) The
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
def NTHREADS : Nat := 16
def NT1 : Nat := NTHREADS + 1
def NLOCKS : Nat := 3
def NCHAIN : Nat := 4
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
  .call "lend_return(l, self)" (.prim "lend_return"),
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
theorem prog_length : prog.length = 126 := by decide

set_option maxRecDepth 20000 in
theorem prog_eq : prog =
    [
      .xchg "_" (Ref.at "current" .cpu) (.add .cpu (.lit 1)),   -- 0
      .xchg "_" (Ref.at "state" (.add .cpu (.lit 1))) (.lit 1),   -- 1
      .xchg "_" (Ref.at "ts" (.add .cpu (.lit 1))) (.add .cpu (.lit 1)),   -- 2
      .br .tt 126,   -- 3
      .choose "l" (.lit 3),   -- 4
      .assign "l" (.add (.var "l") (.lit 1)),   -- 5
      .assign "b" (.add (.mod (.var "l") (.lit 4)) (.lit 1)),   -- 6
      .prim "preempt_disable",   -- 7
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 8
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 9
      .br (.ne (.var "sv") (.var "tk")) 14,   -- 10
      .prim "pause",   -- 11
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 12
      .jmp 10,   -- 13
      .choose "op" (.lit 3),   -- 14
      .br (.eq (.var "op") (.lit 0)) 48,   -- 15
      .load "self" (Ref.at "current" .cpu),   -- 16
      .xchg "_" (Ref.at "on" (.var "self")) (.var "l"),   -- 17
      .prim "lend_return",   -- 18
      .choose "p" (.lit 4),   -- 19
      .load "ts" (Ref.at "lts" (.var "l")),   -- 20
      .br (.eq (.var "ts") (.sym "TURNSTILE_NONE" 0)) 26,   -- 21
      .load "ts" (Ref.at "ts" (.var "self")),   -- 22
      .store (Ref.at "lts" (.var "l")) (.var "ts"),   -- 23
      .store (Ref.at "sobj" (.var "ts")) (.var "l"),   -- 24
      .jmp 26,   -- 25
      .store (Ref.at "tnext" (.var "self")) (.sym "THREAD_NONE" 0),   -- 26
      .load "tl" (Ref.at "tail" (.add (.mul (.var "ts") (.lit 4)) (.var "p"))),   -- 27
      .store (Ref.at "tprev" (.var "self")) (.var "tl"),   -- 28
      .br (.eq (.var "tl") (.sym "THREAD_NONE" 0)) 32,   -- 29
      .store (Ref.at "head" (.add (.mul (.var "ts") (.lit 4)) (.var "p"))) (.var "self"),   -- 30
      .jmp 33,   -- 31
      .store (Ref.at "tnext" (.var "tl")) (.var "self"),   -- 32
      .store (Ref.at "tail" (.add (.mul (.var "ts") (.lit 4)) (.var "p"))) (.var "self"),   -- 33
      .store (Ref.at "tpri" (.var "self")) (.var "p"),   -- 34
      .load "c" (Ref.at "cnt" (.var "ts")),   -- 35
      .store (Ref.at "cnt" (.var "ts")) (.add (.var "c") (.lit 1)),   -- 36
      .prim "turnstile_count",   -- 37
      .store (Ref.at "blk" .cpu) (.var "b"),   -- 38
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 39
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 40
      .load "st2" (Ref.at "state" (.var "self")),   -- 41
      .br (.eq (.var "st2") (.lit 0)) 46,   -- 42
      .prim "pause",   -- 43
      .load "st2" (Ref.at "state" (.var "self")),   -- 44
      .jmp 42,   -- 45
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 46
      .jmp 125,   -- 47
      .br (.eq (.var "op") (.lit 1)) 94,   -- 48
      .load "ts" (Ref.at "lts" (.var "l")),   -- 49
      .br (.eq (.var "ts") (.sym "TURNSTILE_NONE" 0)) 54,   -- 50
      .assign "more" (.lit 0),   -- 51
      .jmp 93,   -- 52
      .jmp 54,   -- 53
      .assign "q" (.lit 0),   -- 54
      .load "t" (Ref.at "head" (.add (.mul (.var "ts") (.lit 4)) (.var "q"))),   -- 55
      .br (.eq (.var "t") (.sym "THREAD_NONE" 0)) 60,   -- 56
      .assign "q" (.add (.var "q") (.lit 1)),   -- 57
      .load "t" (Ref.at "head" (.add (.mul (.var "ts") (.lit 4)) (.var "q"))),   -- 58
      .jmp 56,   -- 59
      .load "n" (Ref.at "tnext" (.var "t")),   -- 60
      .load "pv" (Ref.at "tprev" (.var "t")),   -- 61
      .br (.eq (.var "pv") (.sym "THREAD_NONE" 0)) 65,   -- 62
      .store (Ref.at "head" (.add (.mul (.var "ts") (.lit 4)) (.var "q"))) (.var "n"),   -- 63
      .jmp 66,   -- 64
      .store (Ref.at "tnext" (.var "pv")) (.var "n"),   -- 65
      .br (.eq (.var "n") (.sym "THREAD_NONE" 0)) 69,   -- 66
      .store (Ref.at "tail" (.add (.mul (.var "ts") (.lit 4)) (.var "q"))) (.var "pv"),   -- 67
      .jmp 70,   -- 68
      .store (Ref.at "tprev" (.var "n")) (.var "pv"),   -- 69
      .xchg "_" (Ref.at "on" (.var "t")) (.lit 0),   -- 70
      .load "c" (Ref.at "cnt" (.var "ts")),   -- 71
      .store (Ref.at "cnt" (.var "ts")) (.sub (.var "c") (.lit 1)),   -- 72
      .br (.eq (.var "c") (.lit 1)) 78,   -- 73
      .store (Ref.at "lts" (.var "l")) (.sym "TURNSTILE_NONE" 0),   -- 74
      .store (Ref.at "sobj" (.var "ts")) (.sym "NULL" 0),   -- 75
      .assign "more" (.lit 0),   -- 76
      .jmp 92,   -- 77
      .load "m" (Ref.at "ts" (.var "t")),   -- 78
      .br (.eq (.var "m") (.var "ts")) 91,   -- 79
      .assign "w" (.var "t"),   -- 80
      .load "t" (Ref.at "head" (.add (.mul (.var "ts") (.lit 4)) (.var "q"))),   -- 81
      .br (.eq (.var "t") (.sym "THREAD_NONE" 0)) 86,   -- 82
      .assign "q" (.add (.var "q") (.lit 1)),   -- 83
      .load "t" (Ref.at "head" (.add (.mul (.var "ts") (.lit 4)) (.var "q"))),   -- 84
      .jmp 82,   -- 85
      .load "m" (Ref.at "ts" (.var "t")),   -- 86
      .store (Ref.at "ts" (.var "w")) (.var "m"),   -- 87
      .store (Ref.at "ts" (.var "t")) (.var "ts"),   -- 88
      .assign "t" (.var "w"),   -- 89
      .jmp 91,   -- 90
      .assign "more" (.lit 1),   -- 91
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 92
      .jmp 123,   -- 93
      .choose "p" (.lit 4),   -- 94
      .choose "t" (.lit 17),   -- 95
      .load "m" (Ref.at "on" (.var "t")),   -- 96
      .br (.eq (.var "m") (.var "l")) 123,   -- 97
      .load "ts" (Ref.at "lts" (.var "l")),   -- 98
      .load "q" (Ref.at "tpri" (.var "t")),   -- 99
      .br (.eq (.var "q") (.var "p")) 103,   -- 100
      .jmp 122,   -- 101
      .jmp 103,   -- 102
      .load "n" (Ref.at "tnext" (.var "t")),   -- 103
      .load "pv" (Ref.at "tprev" (.var "t")),   -- 104
      .br (.eq (.var "pv") (.sym "THREAD_NONE" 0)) 108,   -- 105
      .store (Ref.at "head" (.add (.mul (.var "ts") (.lit 4)) (.var "q"))) (.var "n"),   -- 106
      .jmp 109,   -- 107
      .store (Ref.at "tnext" (.var "pv")) (.var "n"),   -- 108
      .br (.eq (.var "n") (.sym "THREAD_NONE" 0)) 112,   -- 109
      .store (Ref.at "tail" (.add (.mul (.var "ts") (.lit 4)) (.var "q"))) (.var "pv"),   -- 110
      .jmp 113,   -- 111
      .store (Ref.at "tprev" (.var "n")) (.var "pv"),   -- 112
      .store (Ref.at "tnext" (.var "t")) (.sym "THREAD_NONE" 0),   -- 113
      .load "tl" (Ref.at "tail" (.add (.mul (.var "ts") (.lit 4)) (.var "p"))),   -- 114
      .store (Ref.at "tprev" (.var "t")) (.var "tl"),   -- 115
      .br (.eq (.var "tl") (.sym "THREAD_NONE" 0)) 119,   -- 116
      .store (Ref.at "head" (.add (.mul (.var "ts") (.lit 4)) (.var "p"))) (.var "t"),   -- 117
      .jmp 120,   -- 118
      .store (Ref.at "tnext" (.var "tl")) (.var "t"),   -- 119
      .store (Ref.at "tail" (.add (.mul (.var "ts") (.lit 4)) (.var "p"))) (.var "t"),   -- 120
      .store (Ref.at "tpri" (.var "t")) (.var "p"),   -- 121
      .jmp 123,   -- 122
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 123
      .prim "preempt_enable",   -- 124
      .jmp 3   -- 125
    ] := by
  decide

/-! ## The table of pcs -/

/-- The pcs of the program before T.2b before which this one has an
instruction more. -/
def grown : List Nat := [18]

/-- Where the program's pc `p` before T.2b is now. -/
def old2new (p : Nat) : Nat := p + (grown.filter (· ≤ p)).length

/-- The instruction this program has and the one before had not: the
blocker's `lend_return`. -/
def fresh : List Nat := [18]

theorem fresh_is_return : prog[18]? = some (.prim "lend_return") := by
  rw [prog_eq]; rfl

/-- A pc is `old2new` of one before, or new, and not both. -/
theorem fresh_is : ∀ p, p < 126 → (p ∈ fresh ↔ ∀ o, o < 125 → old2new o ≠ p) := by
  decide +kernel

/-- The map keeps order, so a range of the old pcs is a range here. -/
theorem old2new_mono : ∀ p, p < 124 → old2new p < old2new (p + 1) := by decide +kernel

end Concurrency.Turnstile2
