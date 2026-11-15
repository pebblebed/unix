-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang
import model.Sem
import model.TSO
import model.Tactics
import concurrency.corelock
import concurrency.lend

/-!
# concurrency/lend_walk2.lean

Lending's walk with the release that wakes one and the enrolment
count. The release is CONFIRMED by the owner, 2026-11-12, and the
count DECIDED, 2026-11-15 (PLAN.md, "Lending").

The walk counts enrolments (DECIDED by the owner, 2026-11-15,
"Enrollment count it is"; PLAN.md, B1's w9 to w12). A walker lets go of one
lock's chain before it holds the next (136 to 144), and when it
holds it re-reads only that the thread `o` it lent to is still
enrolled on the same lock; `o` may have left and enrolled again
meanwhile, and the walker then raised it on a loan that no longer
stood (lend_walk2_sim.py, `noepoch`: seed 2125, step 32162). So a
word per thread, `ep[t]`, counts t's enrolments; the walker reads
`ep[o]` before the gap and again after it, and goes on to raise `o`
only if the count is as it was. No third chain lock.

This file states two listings. `prog0` is the statement compiled,
the walk without the count (`prog0_eq`). `prog` is the walk
(`prog_eq`): `prog0` with three instructions made jumps to nine
appended at 259 to 267 (`withCount`), so that no pc of `prog0` moves
and the family's per-pc proofs, which are of `prog0`, carry
(lend_walk2_view.lean). What `prog` is not is a compiled statement:
the count's instructions belong after 33, before 133 and after 150,
and a statement with them there moves every later pc. Whoever emits
C that carries the walk (PLAN.md, "G8") writes that statement; its
listing is this one up to where the nine instructions stand.

How the count is written, and why that is right:

    259  `en = fetch_add(ep[self], 1)`, right after `on[self] = l`
         at 33 and under l's chain. A fetch-and-add, not a load and
         a store: the program still has no plain store
         (`prog_storeFree`), so its x86-TSO runs are its SC runs and
         nothing of the count is ever in a store buffer. Its place
         is what the walker needs: under the chain of the lock `o`
         sleeps on, with `on[o]` naming that lock, `o` is past its
         259, so `ep[o]` does not change while the walker compares.
         `en` takes the old value and is never read (the simulator's
         variant wrote it to `_`; a local of its own lets
         lend_walk2_view.lean drop it with the count's other state).
    262  `e0 = ep[o]`, on both ways to the read of `on[o]` at 133.
    264  `e1 = ep[o]`, after the re-read of `on[o]` at 150; 265
         ends the walk at 152 if `e1` is not `e0`; 266 is 151's own
         branch.

One instruction of `prog0` reads differently in `prog` without
having been changed: the test of the test's `while (true)` at 4 has
the end of `prog0`, 259, as the target it never takes, and 259 is
now the first appended pc.

Both listings have no plain store (`prog0_storeFree`,
`prog_storeFree`). The invariant is lend_walk2_inv.lean's, proved of
`prog0` in lend_walk2_step.lean to lend_walk2_hop.lean (namespace
`Base`). concurrency/lend_walk2_sim.py runs `prog` on random
schedules, and `prog0` with `noepoch`.

What differs from lend_walk.lean, each forced, the last three found
or confirmed by the simulator:

    release     clear the owner word; then under the chain lock:
                lend_return(ts, self), which gives back only this
                thread's own loan; pop the best sleeper; if sleepers
                remain, lend_inherit to the popped thread at the
                best level left, and a refusal is accepted (the
                turnstile lends to a thread that took the lock
                meanwhile, or to one popped before); wake it.
    take        a loop: the woken thread tries the lock again. With
                wake-one it must, or the sleepers left are never
                woken. A thread popped is in transit until it owns
                the lock or is enrolled on it again.
    block       after it enrols and before it reads its effective
                priority, the blocker gives back what the turnstile
                lends it: lend_return(ts, self). A thread in transit
                that lost the lock again is no longer the one to
                lend to. Without it the walk can read its own thread
                as the inheritor and ask for the chain lock it
                holds (the simulator's lock-order check fails).
    walk        at a lock with no owner, the walk lends to the
                thread the turnstile lends to, if any: the thread in
                transit. A sleeper raised by a walk while its lock
                is free is otherwise left above what the turnstile
                lends, and stays so when the thread in transit takes
                the lock (the simulator found it).
    walk        the walk lowers the level it carries to the best
                waiting level of each lock it stands at before it
                lends (`p = turnstile_best(x, p)`), and carries that
                on. After a refusal and lend_waive it is the only
                lender, and sleepers left by a wake-one release have
                not walked for this owner. (Not found by the
                simulator: without it the runs pass. The owner is
                then lent below a sleeper only until the thread in
                transit, the best of them, blocks and walks.)

The turnstile's queue is still the `on` and `tpri` words alone:
`turnstile_best` and `turnstile_pop` are scans of the threads here
and turnstile2.lean's queue by level in the kernel. lend_inherit,
lend_waive, lend_return and lend_epri are lend.lean's bodies.
-/

set_option warningAsError true

namespace Concurrency.LendWalk2
open Model

def BLOCKED  : Nat := 0
def RUNNING  : Nat := 1
def WAKING   : Nat := 3
/-- Threads are 1..NTHREADS, one per CPU. -/
def NTHREADS : Nat := 4
def NT1 : Nat := NTHREADS + 1
/-- Locks are 1..NLOCKS, in rank order: a thread takes only a lock
above every lock it holds. Lock `l`'s chain is chain `l` and its
turnstile is turnstile `l`. -/
def NLOCKS : Nat := 3
def NPRIO : Nat := Concurrency.Lend.NPRIO

def cNONE : Expr := .sym "THREAD_NONE" 0

def ownerOf (l : Expr) : Ref := Ref.at "owner" l
def belowOf (l : Expr) : Ref := Ref.at "below" l
def onOf (t : Expr) : Ref := Ref.at "on" t
def tpriOf (t : Expr) : Ref := Ref.at "tpri" t
def baseOf (t : Expr) : Ref := Ref.at "base" t
def stateOf (t : Expr) : Ref := Ref.at "state" t
def lkNext (c : Expr) : Ref := Ref.at "lk_next" c
def lkOwner (c : Expr) : Ref := Ref.at "lk_owner" c

def seqs : List Stmt → Stmt
  | [] => .skip
  | [s] => s
  | s :: r => .seq s (seqs r)

/-- Chain `ch`'s lock, concurrency/corelock.lean inlined. -/
def chainAcquire : Stmt :=
  .call "corelock_acquire(SQ_LOCK(ch))"
    (Concurrency.CoreLock.acquire (lkNext (.var "ch")) (lkOwner (.var "ch")) "tk" "sv")
def chainRelease : Stmt :=
  .call "corelock_release(SQ_LOCK(ch))" (Concurrency.CoreLock.release (lkOwner (.var "ch")))

/-- `p = min(p, the best waiting level of lock lk)`: the sleepers of
`lk` are the threads whose `on` word names it. Chain lock of `lk`
held. Stands for turnstile2's best non-empty level. -/
def bestOf (lk : String) : Stmt := .call s!"p = turnstile_best({lk}, p)" (seqs [
  .assign "w" (.lit 1),
  .«while» (.lt (.var "w") (.lit NT1)) (seqs [
    .load "m" (onOf (.var "w")),
    .ite (.eq (.var "m") (.var lk))
      (seqs [.load "q" (tpriOf (.var "w")),
             .ite (.lt (.var "q") (.var "p")) (.assign "p" (.var "q")) .skip])
      .skip,
    .assign "w" (.add (.var "w") (.lit 1))])])

def dropHop : Stmt :=
  .ite (.ne (.var "x") (.var "l")) (.seq (.assign "ch" (.var "x")) chainRelease) .skip

def walk : Stmt := .block (seqs [
  .assign "x" (.var "l"),
  .«while» .tt (seqs [
    .load "o" (ownerOf (.var "x")),
    .ite (.eq (.var "o") cNONE) (.load "o" (Ref.at "inh" (.var "x"))) .skip,
    .ite (.eq (.var "o") cNONE) (.seq dropHop .ret) .skip,
    bestOf "x",
    .assign "ts" (.var "x"),
    .assign "t" (.var "o"),
    .call "ok = lend_inherit(ts, t, p)" Concurrency.Lend.inherit,
    .ite (.eq (.var "ok") (.lit 0))
      (seqs [.call "lend_waive(ts)" Concurrency.Lend.waive,
             .assign "t" (.var "o"),
             .call "ok = lend_inherit(ts, t, p)" Concurrency.Lend.inherit])
      .skip,
    .load "l2" (onOf (.var "o")),
    dropHop,
    .ite (.eq (.var "l2") (.lit 0)) .ret .skip,
    .assign "ch" (.var "l2"),
    chainAcquire,
    .load "m" (onOf (.var "o")),
    .ite (.ne (.var "m") (.var "l2")) (.seq chainRelease .ret) .skip,
    .load "q" (tpriOf (.var "o")),
    .ite (.lt (.var "p") (.var "q")) .skip (.seq chainRelease .ret),
    .call "turnstile_change_pri(l2, o, p)" (.xchg "_" (tpriOf (.var "o")) (.var "p")),
    .assign "x" (.var "l2")])])

def blockOn : Stmt := seqs [
  .xchg "_" (onOf (.var "self")) (.var "l"),
  .assign "ts" (.var "l"),
  .assign "t" (.var "self"),
  .call "lend_return(ts, t)" Concurrency.Lend.giveBack,
  .load "b" (baseOf (.var "self")),
  .call "r = lend_epri(t, b)" Concurrency.Lend.scan,
  .assign "p" (.var "r"),
  .xchg "_" (tpriOf (.var "self")) (.var "p"),
  walk,
  .xchg "_" (stateOf (.var "self")) (.lit BLOCKED),
  .assign "ch" (.var "l"),
  chainRelease,
  .load "st" (stateOf (.var "self")),
  .«while» (.eq (.var "st") (.lit BLOCKED))
    (.seq (.prim "pause") (.load "st" (stateOf (.var "self")))),
  .xchg "_" (onOf (.var "self")) (.lit 0),
  .xchg "_" (stateOf (.var "self")) (.lit RUNNING)]

def push : Stmt :=
  .seq (.xchg "_" (belowOf (.var "l")) (.var "top")) (.assign "top" (.var "l"))

/-- Take lock `l`, above every lock held: try, and block and try
again until it is taken. -/
def take : Stmt := .block (.«while» .tt (seqs [
  .cas "old" (ownerOf (.var "l")) cNONE (.var "self"),
  .ite (.eq (.var "old") cNONE) (.seq push .ret) .skip,
  .assign "ch" (.var "l"),
  chainAcquire,
  .cas "old" (ownerOf (.var "l")) cNONE (.var "self"),
  .ite (.eq (.var "old") cNONE) (seqs [chainRelease, push, .ret]) .skip,
  blockOn]))

/-- Release the top lock: clear the owner; then, under the chain
lock, give back what its turnstile lends this thread, pop the best
sleeper, lend it the best level left if sleepers remain (a refusal
is accepted: the turnstile lends to a thread that took the lock
meanwhile, or to one popped before), and wake it. -/
def release : Stmt := seqs [
  .assign "l" (.var "top"),
  .load "nb" (belowOf (.var "l")),
  .xchg "_" (ownerOf (.var "l")) cNONE,
  .assign "ch" (.var "l"),
  chainAcquire,
  .assign "ts" (.var "l"),
  .assign "t" (.var "self"),
  .call "lend_return(ts, t)" Concurrency.Lend.giveBack,
  .call "wk = turnstile_pop(l)" (seqs [
    .assign "wk" (.lit 0),
    .assign "bq" (.lit NPRIO),
    .assign "w" (.lit 1),
    .«while» (.lt (.var "w") (.lit NT1)) (seqs [
      .load "m" (onOf (.var "w")),
      .ite (.eq (.var "m") (.var "l"))
        (seqs [.load "q" (tpriOf (.var "w")),
               .ite (.lt (.var "q") (.var "bq"))
                 (.seq (.assign "bq" (.var "q")) (.assign "wk" (.var "w"))) .skip])
        .skip,
      .assign "w" (.add (.var "w") (.lit 1))]),
    .ite (.ne (.var "wk") (.lit 0)) (.xchg "_" (onOf (.var "wk")) (.lit 0)) .skip]),
  .ite (.ne (.var "wk") (.lit 0)) (seqs [
    .assign "p" (.lit NPRIO),
    bestOf "l",
    .ite (.lt (.var "p") (.lit NPRIO))
      (seqs [.assign "t" (.var "wk"),
             .call "ok = lend_inherit(ts, t, p)" Concurrency.Lend.inherit]) .skip,
    .cas "wo" (stateOf (.var "wk")) (.lit BLOCKED) (.lit WAKING)]) .skip,
  chainRelease,
  .assign "top" (.var "nb")]

def test : Stmt :=
  seqs [
    .assign "self" (.add .cpu (.lit 1)),
    .choose "p" (.lit NPRIO),
    .xchg "_" (baseOf (.var "self")) (.var "p"),
    .xchg "_" (stateOf (.var "self")) (.lit RUNNING),
    .«while» .tt (seqs [
      .choose "op" (.lit 2),
      .ite (.eq (.var "op") (.lit 0))
        (seqs [.choose "l" (.lit NLOCKS),
               .assign "l" (.add (.var "l") (.lit 1)),
               .ite (.lt (.var "top") (.var "l")) take .skip])
        (.ite (.eq (.var "top") (.lit 0)) .skip release)])]

/-- The walk without the count: the statement compiled. Its listing
is `prog0_eq`; the family's per-pc proofs (lend_walk2_inv.lean to
lend_walk2_hop.lean, namespace `Base`) are of this text, and
lend_walk2_view.lean carries them to `prog`. -/
def prog0 : List Instr := compile test 0

set_option maxRecDepth 20000 in
theorem prog0_length : prog0.length = 259 := by decide

set_option maxRecDepth 20000 in
theorem prog0_eq : prog0 =
    [
      .assign "self" (.add .cpu (.lit 1)),   -- 0
      .choose "p" (.lit 4),   -- 1
      .xchg "_" (Ref.at "base" (.var "self")) (.var "p"),   -- 2
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 3
      .br .tt 259,   -- 4
      .choose "op" (.lit 2),   -- 5
      .br (.eq (.var "op") (.lit 0)) 179,   -- 6
      .choose "l" (.lit 3),   -- 7
      .assign "l" (.add (.var "l") (.lit 1)),   -- 8
      .br (.lt (.var "top") (.var "l")) 178,   -- 9
      .br .tt 177,   -- 10
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 11
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 17,   -- 12
      .xchg "_" (Ref.at "below" (.var "l")) (.var "top"),   -- 13
      .assign "top" (.var "l"),   -- 14
      .jmp 177,   -- 15
      .jmp 17,   -- 16
      .assign "ch" (.var "l"),   -- 17
      .prim "preempt_disable",   -- 18
      .fetchAdd "tk" (Ref.at "lk_next" (.var "ch")) (.lit 1),   -- 19
      .load "sv" (Ref.at "lk_owner" (.var "ch")),   -- 20
      .br (.ne (.var "sv") (.var "tk")) 25,   -- 21
      .prim "pause",   -- 22
      .load "sv" (Ref.at "lk_owner" (.var "ch")),   -- 23
      .jmp 21,   -- 24
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 25
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 33,   -- 26
      .fetchAdd "_" (Ref.at "lk_owner" (.var "ch")) (.lit 1),   -- 27
      .prim "preempt_enable",   -- 28
      .xchg "_" (Ref.at "below" (.var "l")) (.var "top"),   -- 29
      .assign "top" (.var "l"),   -- 30
      .jmp 177,   -- 31
      .jmp 33,   -- 32
      .xchg "_" (Ref.at "on" (.var "self")) (.var "l"),   -- 33
      .assign "ts" (.var "l"),   -- 34
      .assign "t" (.var "self"),   -- 35
      .load "i" (Ref.at "inh" (.var "ts")),   -- 36
      .br (.ne (.var "i") (.var "t")) 40,   -- 37
      .jmp 44,   -- 38
      .jmp 40,   -- 39
      .load "e" (Ref.at "tepri" (.var "ts")),   -- 40
      .xchg "_" (Ref.at "inh" (.var "ts")) (.sym "THREAD_NONE" 0),   -- 41
      .fetchAdd "_" (Ref.at "back" (.add (.mul (.var "t") (.lit 4)) (.var "e"))) (.lit 1),   -- 42
      .prim "lend_changed",   -- 43
      .load "b" (Ref.at "base" (.var "self")),   -- 44
      .assign "q" (.lit 0),   -- 45
      .br (.lt (.var "q") (.var "b")) 55,   -- 46
      .load "bk" (Ref.at "back" (.add (.mul (.var "t") (.lit 4)) (.var "q"))),   -- 47
      .load "ln" (Ref.at "lent" (.add (.mul (.var "t") (.lit 4)) (.var "q"))),   -- 48
      .br (.ne (.var "bk") (.var "ln")) 53,   -- 49
      .assign "r" (.var "q"),   -- 50
      .jmp 56,   -- 51
      .jmp 53,   -- 52
      .assign "q" (.add (.var "q") (.lit 1)),   -- 53
      .jmp 46,   -- 54
      .assign "r" (.var "b"),   -- 55
      .assign "p" (.var "r"),   -- 56
      .xchg "_" (Ref.at "tpri" (.var "self")) (.var "p"),   -- 57
      .assign "x" (.var "l"),   -- 58
      .br .tt 165,   -- 59
      .load "o" (Ref.at "owner" (.var "x")),   -- 60
      .br (.eq (.var "o") (.sym "THREAD_NONE" 0)) 64,   -- 61
      .load "o" (Ref.at "inh" (.var "x")),   -- 62
      .jmp 64,   -- 63
      .br (.eq (.var "o") (.sym "THREAD_NONE" 0)) 72,   -- 64
      .br (.ne (.var "x") (.var "l")) 70,   -- 65
      .assign "ch" (.var "x"),   -- 66
      .fetchAdd "_" (Ref.at "lk_owner" (.var "ch")) (.lit 1),   -- 67
      .prim "preempt_enable",   -- 68
      .jmp 70,   -- 69
      .jmp 165,   -- 70
      .jmp 72,   -- 71
      .assign "w" (.lit 1),   -- 72
      .br (.lt (.var "w") (.lit 5)) 83,   -- 73
      .load "m" (Ref.at "on" (.var "w")),   -- 74
      .br (.eq (.var "m") (.var "x")) 81,   -- 75
      .load "q" (Ref.at "tpri" (.var "w")),   -- 76
      .br (.lt (.var "q") (.var "p")) 80,   -- 77
      .assign "p" (.var "q"),   -- 78
      .jmp 80,   -- 79
      .jmp 81,   -- 80
      .assign "w" (.add (.var "w") (.lit 1)),   -- 81
      .jmp 73,   -- 82
      .assign "ts" (.var "x"),   -- 83
      .assign "t" (.var "o"),   -- 84
      .load "i" (Ref.at "inh" (.var "ts")),   -- 85
      .br (.and (.ne (.var "i") (.sym "THREAD_NONE" 0)) (.ne (.var "i") (.var "t"))) 90,   -- 86
      .assign "ok" (.lit 0),   -- 87
      .jmp 103,   -- 88
      .jmp 90,   -- 89
      .br (.eq (.var "i") (.sym "THREAD_NONE" 0)) 95,   -- 90
      .fetchAdd "_" (Ref.at "lent" (.add (.mul (.var "t") (.lit 4)) (.var "p"))) (.lit 1),   -- 91
      .xchg "_" (Ref.at "tepri" (.var "ts")) (.var "p"),   -- 92
      .xchg "_" (Ref.at "inh" (.var "ts")) (.var "t"),   -- 93
      .jmp 101,   -- 94
      .load "e" (Ref.at "tepri" (.var "ts")),   -- 95
      .br (.lt (.var "p") (.var "e")) 101,   -- 96
      .fetchAdd "_" (Ref.at "lent" (.add (.mul (.var "t") (.lit 4)) (.var "p"))) (.lit 1),   -- 97
      .xchg "_" (Ref.at "tepri" (.var "ts")) (.var "p"),   -- 98
      .fetchAdd "_" (Ref.at "back" (.add (.mul (.var "t") (.lit 4)) (.var "e"))) (.lit 1),   -- 99
      .jmp 101,   -- 100
      .prim "lend_changed",   -- 101
      .assign "ok" (.lit 1),   -- 102
      .br (.eq (.var "ok") (.lit 0)) 133,   -- 103
      .load "i" (Ref.at "inh" (.var "ts")),   -- 104
      .br (.eq (.var "i") (.sym "THREAD_NONE" 0)) 108,   -- 105
      .jmp 113,   -- 106
      .jmp 108,   -- 107
      .load "e" (Ref.at "tepri" (.var "ts")),   -- 108
      .xchg "_" (Ref.at "inh" (.var "ts")) (.sym "THREAD_NONE" 0),   -- 109
      .fetchAdd "_" (Ref.at "back" (.add (.mul (.var "i") (.lit 4)) (.var "e"))) (.lit 1),   -- 110
      .assign "t" (.var "i"),   -- 111
      .prim "lend_changed",   -- 112
      .assign "t" (.var "o"),   -- 113
      .load "i" (Ref.at "inh" (.var "ts")),   -- 114
      .br (.and (.ne (.var "i") (.sym "THREAD_NONE" 0)) (.ne (.var "i") (.var "t"))) 119,   -- 115
      .assign "ok" (.lit 0),   -- 116
      .jmp 132,   -- 117
      .jmp 119,   -- 118
      .br (.eq (.var "i") (.sym "THREAD_NONE" 0)) 124,   -- 119
      .fetchAdd "_" (Ref.at "lent" (.add (.mul (.var "t") (.lit 4)) (.var "p"))) (.lit 1),   -- 120
      .xchg "_" (Ref.at "tepri" (.var "ts")) (.var "p"),   -- 121
      .xchg "_" (Ref.at "inh" (.var "ts")) (.var "t"),   -- 122
      .jmp 130,   -- 123
      .load "e" (Ref.at "tepri" (.var "ts")),   -- 124
      .br (.lt (.var "p") (.var "e")) 130,   -- 125
      .fetchAdd "_" (Ref.at "lent" (.add (.mul (.var "t") (.lit 4)) (.var "p"))) (.lit 1),   -- 126
      .xchg "_" (Ref.at "tepri" (.var "ts")) (.var "p"),   -- 127
      .fetchAdd "_" (Ref.at "back" (.add (.mul (.var "t") (.lit 4)) (.var "e"))) (.lit 1),   -- 128
      .jmp 130,   -- 129
      .prim "lend_changed",   -- 130
      .assign "ok" (.lit 1),   -- 131
      .jmp 133,   -- 132
      .load "l2" (Ref.at "on" (.var "o")),   -- 133
      .br (.ne (.var "x") (.var "l")) 139,   -- 134
      .assign "ch" (.var "x"),   -- 135
      .fetchAdd "_" (Ref.at "lk_owner" (.var "ch")) (.lit 1),   -- 136
      .prim "preempt_enable",   -- 137
      .jmp 139,   -- 138
      .br (.eq (.var "l2") (.lit 0)) 142,   -- 139
      .jmp 165,   -- 140
      .jmp 142,   -- 141
      .assign "ch" (.var "l2"),   -- 142
      .prim "preempt_disable",   -- 143
      .fetchAdd "tk" (Ref.at "lk_next" (.var "ch")) (.lit 1),   -- 144
      .load "sv" (Ref.at "lk_owner" (.var "ch")),   -- 145
      .br (.ne (.var "sv") (.var "tk")) 150,   -- 146
      .prim "pause",   -- 147
      .load "sv" (Ref.at "lk_owner" (.var "ch")),   -- 148
      .jmp 146,   -- 149
      .load "m" (Ref.at "on" (.var "o")),   -- 150
      .br (.ne (.var "m") (.var "l2")) 156,   -- 151
      .fetchAdd "_" (Ref.at "lk_owner" (.var "ch")) (.lit 1),   -- 152
      .prim "preempt_enable",   -- 153
      .jmp 165,   -- 154
      .jmp 156,   -- 155
      .load "q" (Ref.at "tpri" (.var "o")),   -- 156
      .br (.lt (.var "p") (.var "q")) 159,   -- 157
      .jmp 162,   -- 158
      .fetchAdd "_" (Ref.at "lk_owner" (.var "ch")) (.lit 1),   -- 159
      .prim "preempt_enable",   -- 160
      .jmp 165,   -- 161
      .xchg "_" (Ref.at "tpri" (.var "o")) (.var "p"),   -- 162
      .assign "x" (.var "l2"),   -- 163
      .jmp 59,   -- 164
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 165
      .assign "ch" (.var "l"),   -- 166
      .fetchAdd "_" (Ref.at "lk_owner" (.var "ch")) (.lit 1),   -- 167
      .prim "preempt_enable",   -- 168
      .load "st" (Ref.at "state" (.var "self")),   -- 169
      .br (.eq (.var "st") (.lit 0)) 174,   -- 170
      .prim "pause",   -- 171
      .load "st" (Ref.at "state" (.var "self")),   -- 172
      .jmp 170,   -- 173
      .xchg "_" (Ref.at "on" (.var "self")) (.lit 0),   -- 174
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 175
      .jmp 10,   -- 176
      .jmp 178,   -- 177
      .jmp 258,   -- 178
      .br (.eq (.var "top") (.lit 0)) 181,   -- 179
      .jmp 258,   -- 180
      .assign "l" (.var "top"),   -- 181
      .load "nb" (Ref.at "below" (.var "l")),   -- 182
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 183
      .assign "ch" (.var "l"),   -- 184
      .prim "preempt_disable",   -- 185
      .fetchAdd "tk" (Ref.at "lk_next" (.var "ch")) (.lit 1),   -- 186
      .load "sv" (Ref.at "lk_owner" (.var "ch")),   -- 187
      .br (.ne (.var "sv") (.var "tk")) 192,   -- 188
      .prim "pause",   -- 189
      .load "sv" (Ref.at "lk_owner" (.var "ch")),   -- 190
      .jmp 188,   -- 191
      .assign "ts" (.var "l"),   -- 192
      .assign "t" (.var "self"),   -- 193
      .load "i" (Ref.at "inh" (.var "ts")),   -- 194
      .br (.ne (.var "i") (.var "t")) 198,   -- 195
      .jmp 202,   -- 196
      .jmp 198,   -- 197
      .load "e" (Ref.at "tepri" (.var "ts")),   -- 198
      .xchg "_" (Ref.at "inh" (.var "ts")) (.sym "THREAD_NONE" 0),   -- 199
      .fetchAdd "_" (Ref.at "back" (.add (.mul (.var "t") (.lit 4)) (.var "e"))) (.lit 1),   -- 200
      .prim "lend_changed",   -- 201
      .assign "wk" (.lit 0),   -- 202
      .assign "bq" (.lit 4),   -- 203
      .assign "w" (.lit 1),   -- 204
      .br (.lt (.var "w") (.lit 5)) 216,   -- 205
      .load "m" (Ref.at "on" (.var "w")),   -- 206
      .br (.eq (.var "m") (.var "l")) 214,   -- 207
      .load "q" (Ref.at "tpri" (.var "w")),   -- 208
      .br (.lt (.var "q") (.var "bq")) 213,   -- 209
      .assign "bq" (.var "q"),   -- 210
      .assign "wk" (.var "w"),   -- 211
      .jmp 213,   -- 212
      .jmp 214,   -- 213
      .assign "w" (.add (.var "w") (.lit 1)),   -- 214
      .jmp 205,   -- 215
      .br (.ne (.var "wk") (.lit 0)) 219,   -- 216
      .xchg "_" (Ref.at "on" (.var "wk")) (.lit 0),   -- 217
      .jmp 219,   -- 218
      .br (.ne (.var "wk") (.lit 0)) 255,   -- 219
      .assign "p" (.lit 4),   -- 220
      .assign "w" (.lit 1),   -- 221
      .br (.lt (.var "w") (.lit 5)) 232,   -- 222
      .load "m" (Ref.at "on" (.var "w")),   -- 223
      .br (.eq (.var "m") (.var "l")) 230,   -- 224
      .load "q" (Ref.at "tpri" (.var "w")),   -- 225
      .br (.lt (.var "q") (.var "p")) 229,   -- 226
      .assign "p" (.var "q"),   -- 227
      .jmp 229,   -- 228
      .jmp 230,   -- 229
      .assign "w" (.add (.var "w") (.lit 1)),   -- 230
      .jmp 222,   -- 231
      .br (.lt (.var "p") (.lit 4)) 253,   -- 232
      .assign "t" (.var "wk"),   -- 233
      .load "i" (Ref.at "inh" (.var "ts")),   -- 234
      .br (.and (.ne (.var "i") (.sym "THREAD_NONE" 0)) (.ne (.var "i") (.var "t"))) 239,   -- 235
      .assign "ok" (.lit 0),   -- 236
      .jmp 252,   -- 237
      .jmp 239,   -- 238
      .br (.eq (.var "i") (.sym "THREAD_NONE" 0)) 244,   -- 239
      .fetchAdd "_" (Ref.at "lent" (.add (.mul (.var "t") (.lit 4)) (.var "p"))) (.lit 1),   -- 240
      .xchg "_" (Ref.at "tepri" (.var "ts")) (.var "p"),   -- 241
      .xchg "_" (Ref.at "inh" (.var "ts")) (.var "t"),   -- 242
      .jmp 250,   -- 243
      .load "e" (Ref.at "tepri" (.var "ts")),   -- 244
      .br (.lt (.var "p") (.var "e")) 250,   -- 245
      .fetchAdd "_" (Ref.at "lent" (.add (.mul (.var "t") (.lit 4)) (.var "p"))) (.lit 1),   -- 246
      .xchg "_" (Ref.at "tepri" (.var "ts")) (.var "p"),   -- 247
      .fetchAdd "_" (Ref.at "back" (.add (.mul (.var "t") (.lit 4)) (.var "e"))) (.lit 1),   -- 248
      .jmp 250,   -- 249
      .prim "lend_changed",   -- 250
      .assign "ok" (.lit 1),   -- 251
      .jmp 253,   -- 252
      .cas "wo" (Ref.at "state" (.var "wk")) (.lit 0) (.lit 3),   -- 253
      .jmp 255,   -- 254
      .fetchAdd "_" (Ref.at "lk_owner" (.var "ch")) (.lit 1),   -- 255
      .prim "preempt_enable",   -- 256
      .assign "top" (.var "nb"),   -- 257
      .jmp 4   -- 258
    ] := by
  decide

set_option maxRecDepth 20000 in
theorem prog0_storeFree : storeFree prog0 = true := by decide

/-- A thread's count of its enrolments. -/
def epOf (t : Expr) : Ref := Ref.at "ep" t

/-- The count, put into a listing of the walk: three instructions
become jumps to nine appended ones, each of which stands for a pc of
the listing (`at`, lend_walk2_view.lean), and no pc moves.

    34   `ts = l` becomes a jump to 259: count the enrolment
         (`ep[self]` one more, its old value to `en`, which nothing
         reads), then 34's own `ts = l`, and back to 35.
    103, 132  the two ways to 133 go to 262: `e0 = ep[o]`, then 133.
    151  becomes a jump to 264: `e1 = ep[o]`; if it is not `e0`, to
         152, the serve that ends the walk; then 151's own branch. -/
def withCount (P : List Instr) : List Instr :=
  ((((P.set 34 (.jmp 259)).set 103 (.br (.eq (.var "ok") (.lit 0)) 262)).set 132 (.jmp 262)).set 151
    (.jmp 264)) ++
  [ .fetchAdd "en" (epOf (.var "self")) (.lit 1),   -- 259
    .assign "ts" (.var "l"),                        -- 260
    .jmp 35,                                        -- 261
    .load "e0" (epOf (.var "o")),                   -- 262
    .jmp 133,                                       -- 263
    .load "e1" (epOf (.var "o")),                   -- 264
    .br (.eq (.var "e1") (.var "e0")) 152,          -- 265
    .br (.ne (.var "m") (.var "l2")) 156,           -- 266
    .jmp 152 ]                                      -- 267

/-- The walk: the statement compiled, with the count. -/
def prog : List Instr := withCount prog0

set_option maxRecDepth 20000 in
theorem prog_length : prog.length = 268 := by decide

set_option maxRecDepth 20000 in
theorem prog_eq : prog =
    [
      .assign "self" (.add .cpu (.lit 1)),   -- 0
      .choose "p" (.lit 4),   -- 1
      .xchg "_" (Ref.at "base" (.var "self")) (.var "p"),   -- 2
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 3
      .br .tt 259,   -- 4
      .choose "op" (.lit 2),   -- 5
      .br (.eq (.var "op") (.lit 0)) 179,   -- 6
      .choose "l" (.lit 3),   -- 7
      .assign "l" (.add (.var "l") (.lit 1)),   -- 8
      .br (.lt (.var "top") (.var "l")) 178,   -- 9
      .br .tt 177,   -- 10
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 11
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 17,   -- 12
      .xchg "_" (Ref.at "below" (.var "l")) (.var "top"),   -- 13
      .assign "top" (.var "l"),   -- 14
      .jmp 177,   -- 15
      .jmp 17,   -- 16
      .assign "ch" (.var "l"),   -- 17
      .prim "preempt_disable",   -- 18
      .fetchAdd "tk" (Ref.at "lk_next" (.var "ch")) (.lit 1),   -- 19
      .load "sv" (Ref.at "lk_owner" (.var "ch")),   -- 20
      .br (.ne (.var "sv") (.var "tk")) 25,   -- 21
      .prim "pause",   -- 22
      .load "sv" (Ref.at "lk_owner" (.var "ch")),   -- 23
      .jmp 21,   -- 24
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 25
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 33,   -- 26
      .fetchAdd "_" (Ref.at "lk_owner" (.var "ch")) (.lit 1),   -- 27
      .prim "preempt_enable",   -- 28
      .xchg "_" (Ref.at "below" (.var "l")) (.var "top"),   -- 29
      .assign "top" (.var "l"),   -- 30
      .jmp 177,   -- 31
      .jmp 33,   -- 32
      .xchg "_" (Ref.at "on" (.var "self")) (.var "l"),   -- 33
      .jmp 259,   -- 34
      .assign "t" (.var "self"),   -- 35
      .load "i" (Ref.at "inh" (.var "ts")),   -- 36
      .br (.ne (.var "i") (.var "t")) 40,   -- 37
      .jmp 44,   -- 38
      .jmp 40,   -- 39
      .load "e" (Ref.at "tepri" (.var "ts")),   -- 40
      .xchg "_" (Ref.at "inh" (.var "ts")) (.sym "THREAD_NONE" 0),   -- 41
      .fetchAdd "_" (Ref.at "back" (.add (.mul (.var "t") (.lit 4)) (.var "e"))) (.lit 1),   -- 42
      .prim "lend_changed",   -- 43
      .load "b" (Ref.at "base" (.var "self")),   -- 44
      .assign "q" (.lit 0),   -- 45
      .br (.lt (.var "q") (.var "b")) 55,   -- 46
      .load "bk" (Ref.at "back" (.add (.mul (.var "t") (.lit 4)) (.var "q"))),   -- 47
      .load "ln" (Ref.at "lent" (.add (.mul (.var "t") (.lit 4)) (.var "q"))),   -- 48
      .br (.ne (.var "bk") (.var "ln")) 53,   -- 49
      .assign "r" (.var "q"),   -- 50
      .jmp 56,   -- 51
      .jmp 53,   -- 52
      .assign "q" (.add (.var "q") (.lit 1)),   -- 53
      .jmp 46,   -- 54
      .assign "r" (.var "b"),   -- 55
      .assign "p" (.var "r"),   -- 56
      .xchg "_" (Ref.at "tpri" (.var "self")) (.var "p"),   -- 57
      .assign "x" (.var "l"),   -- 58
      .br .tt 165,   -- 59
      .load "o" (Ref.at "owner" (.var "x")),   -- 60
      .br (.eq (.var "o") (.sym "THREAD_NONE" 0)) 64,   -- 61
      .load "o" (Ref.at "inh" (.var "x")),   -- 62
      .jmp 64,   -- 63
      .br (.eq (.var "o") (.sym "THREAD_NONE" 0)) 72,   -- 64
      .br (.ne (.var "x") (.var "l")) 70,   -- 65
      .assign "ch" (.var "x"),   -- 66
      .fetchAdd "_" (Ref.at "lk_owner" (.var "ch")) (.lit 1),   -- 67
      .prim "preempt_enable",   -- 68
      .jmp 70,   -- 69
      .jmp 165,   -- 70
      .jmp 72,   -- 71
      .assign "w" (.lit 1),   -- 72
      .br (.lt (.var "w") (.lit 5)) 83,   -- 73
      .load "m" (Ref.at "on" (.var "w")),   -- 74
      .br (.eq (.var "m") (.var "x")) 81,   -- 75
      .load "q" (Ref.at "tpri" (.var "w")),   -- 76
      .br (.lt (.var "q") (.var "p")) 80,   -- 77
      .assign "p" (.var "q"),   -- 78
      .jmp 80,   -- 79
      .jmp 81,   -- 80
      .assign "w" (.add (.var "w") (.lit 1)),   -- 81
      .jmp 73,   -- 82
      .assign "ts" (.var "x"),   -- 83
      .assign "t" (.var "o"),   -- 84
      .load "i" (Ref.at "inh" (.var "ts")),   -- 85
      .br (.and (.ne (.var "i") (.sym "THREAD_NONE" 0)) (.ne (.var "i") (.var "t"))) 90,   -- 86
      .assign "ok" (.lit 0),   -- 87
      .jmp 103,   -- 88
      .jmp 90,   -- 89
      .br (.eq (.var "i") (.sym "THREAD_NONE" 0)) 95,   -- 90
      .fetchAdd "_" (Ref.at "lent" (.add (.mul (.var "t") (.lit 4)) (.var "p"))) (.lit 1),   -- 91
      .xchg "_" (Ref.at "tepri" (.var "ts")) (.var "p"),   -- 92
      .xchg "_" (Ref.at "inh" (.var "ts")) (.var "t"),   -- 93
      .jmp 101,   -- 94
      .load "e" (Ref.at "tepri" (.var "ts")),   -- 95
      .br (.lt (.var "p") (.var "e")) 101,   -- 96
      .fetchAdd "_" (Ref.at "lent" (.add (.mul (.var "t") (.lit 4)) (.var "p"))) (.lit 1),   -- 97
      .xchg "_" (Ref.at "tepri" (.var "ts")) (.var "p"),   -- 98
      .fetchAdd "_" (Ref.at "back" (.add (.mul (.var "t") (.lit 4)) (.var "e"))) (.lit 1),   -- 99
      .jmp 101,   -- 100
      .prim "lend_changed",   -- 101
      .assign "ok" (.lit 1),   -- 102
      .br (.eq (.var "ok") (.lit 0)) 262,   -- 103
      .load "i" (Ref.at "inh" (.var "ts")),   -- 104
      .br (.eq (.var "i") (.sym "THREAD_NONE" 0)) 108,   -- 105
      .jmp 113,   -- 106
      .jmp 108,   -- 107
      .load "e" (Ref.at "tepri" (.var "ts")),   -- 108
      .xchg "_" (Ref.at "inh" (.var "ts")) (.sym "THREAD_NONE" 0),   -- 109
      .fetchAdd "_" (Ref.at "back" (.add (.mul (.var "i") (.lit 4)) (.var "e"))) (.lit 1),   -- 110
      .assign "t" (.var "i"),   -- 111
      .prim "lend_changed",   -- 112
      .assign "t" (.var "o"),   -- 113
      .load "i" (Ref.at "inh" (.var "ts")),   -- 114
      .br (.and (.ne (.var "i") (.sym "THREAD_NONE" 0)) (.ne (.var "i") (.var "t"))) 119,   -- 115
      .assign "ok" (.lit 0),   -- 116
      .jmp 132,   -- 117
      .jmp 119,   -- 118
      .br (.eq (.var "i") (.sym "THREAD_NONE" 0)) 124,   -- 119
      .fetchAdd "_" (Ref.at "lent" (.add (.mul (.var "t") (.lit 4)) (.var "p"))) (.lit 1),   -- 120
      .xchg "_" (Ref.at "tepri" (.var "ts")) (.var "p"),   -- 121
      .xchg "_" (Ref.at "inh" (.var "ts")) (.var "t"),   -- 122
      .jmp 130,   -- 123
      .load "e" (Ref.at "tepri" (.var "ts")),   -- 124
      .br (.lt (.var "p") (.var "e")) 130,   -- 125
      .fetchAdd "_" (Ref.at "lent" (.add (.mul (.var "t") (.lit 4)) (.var "p"))) (.lit 1),   -- 126
      .xchg "_" (Ref.at "tepri" (.var "ts")) (.var "p"),   -- 127
      .fetchAdd "_" (Ref.at "back" (.add (.mul (.var "t") (.lit 4)) (.var "e"))) (.lit 1),   -- 128
      .jmp 130,   -- 129
      .prim "lend_changed",   -- 130
      .assign "ok" (.lit 1),   -- 131
      .jmp 262,   -- 132
      .load "l2" (Ref.at "on" (.var "o")),   -- 133
      .br (.ne (.var "x") (.var "l")) 139,   -- 134
      .assign "ch" (.var "x"),   -- 135
      .fetchAdd "_" (Ref.at "lk_owner" (.var "ch")) (.lit 1),   -- 136
      .prim "preempt_enable",   -- 137
      .jmp 139,   -- 138
      .br (.eq (.var "l2") (.lit 0)) 142,   -- 139
      .jmp 165,   -- 140
      .jmp 142,   -- 141
      .assign "ch" (.var "l2"),   -- 142
      .prim "preempt_disable",   -- 143
      .fetchAdd "tk" (Ref.at "lk_next" (.var "ch")) (.lit 1),   -- 144
      .load "sv" (Ref.at "lk_owner" (.var "ch")),   -- 145
      .br (.ne (.var "sv") (.var "tk")) 150,   -- 146
      .prim "pause",   -- 147
      .load "sv" (Ref.at "lk_owner" (.var "ch")),   -- 148
      .jmp 146,   -- 149
      .load "m" (Ref.at "on" (.var "o")),   -- 150
      .jmp 264,   -- 151
      .fetchAdd "_" (Ref.at "lk_owner" (.var "ch")) (.lit 1),   -- 152
      .prim "preempt_enable",   -- 153
      .jmp 165,   -- 154
      .jmp 156,   -- 155
      .load "q" (Ref.at "tpri" (.var "o")),   -- 156
      .br (.lt (.var "p") (.var "q")) 159,   -- 157
      .jmp 162,   -- 158
      .fetchAdd "_" (Ref.at "lk_owner" (.var "ch")) (.lit 1),   -- 159
      .prim "preempt_enable",   -- 160
      .jmp 165,   -- 161
      .xchg "_" (Ref.at "tpri" (.var "o")) (.var "p"),   -- 162
      .assign "x" (.var "l2"),   -- 163
      .jmp 59,   -- 164
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 165
      .assign "ch" (.var "l"),   -- 166
      .fetchAdd "_" (Ref.at "lk_owner" (.var "ch")) (.lit 1),   -- 167
      .prim "preempt_enable",   -- 168
      .load "st" (Ref.at "state" (.var "self")),   -- 169
      .br (.eq (.var "st") (.lit 0)) 174,   -- 170
      .prim "pause",   -- 171
      .load "st" (Ref.at "state" (.var "self")),   -- 172
      .jmp 170,   -- 173
      .xchg "_" (Ref.at "on" (.var "self")) (.lit 0),   -- 174
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 175
      .jmp 10,   -- 176
      .jmp 178,   -- 177
      .jmp 258,   -- 178
      .br (.eq (.var "top") (.lit 0)) 181,   -- 179
      .jmp 258,   -- 180
      .assign "l" (.var "top"),   -- 181
      .load "nb" (Ref.at "below" (.var "l")),   -- 182
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 183
      .assign "ch" (.var "l"),   -- 184
      .prim "preempt_disable",   -- 185
      .fetchAdd "tk" (Ref.at "lk_next" (.var "ch")) (.lit 1),   -- 186
      .load "sv" (Ref.at "lk_owner" (.var "ch")),   -- 187
      .br (.ne (.var "sv") (.var "tk")) 192,   -- 188
      .prim "pause",   -- 189
      .load "sv" (Ref.at "lk_owner" (.var "ch")),   -- 190
      .jmp 188,   -- 191
      .assign "ts" (.var "l"),   -- 192
      .assign "t" (.var "self"),   -- 193
      .load "i" (Ref.at "inh" (.var "ts")),   -- 194
      .br (.ne (.var "i") (.var "t")) 198,   -- 195
      .jmp 202,   -- 196
      .jmp 198,   -- 197
      .load "e" (Ref.at "tepri" (.var "ts")),   -- 198
      .xchg "_" (Ref.at "inh" (.var "ts")) (.sym "THREAD_NONE" 0),   -- 199
      .fetchAdd "_" (Ref.at "back" (.add (.mul (.var "t") (.lit 4)) (.var "e"))) (.lit 1),   -- 200
      .prim "lend_changed",   -- 201
      .assign "wk" (.lit 0),   -- 202
      .assign "bq" (.lit 4),   -- 203
      .assign "w" (.lit 1),   -- 204
      .br (.lt (.var "w") (.lit 5)) 216,   -- 205
      .load "m" (Ref.at "on" (.var "w")),   -- 206
      .br (.eq (.var "m") (.var "l")) 214,   -- 207
      .load "q" (Ref.at "tpri" (.var "w")),   -- 208
      .br (.lt (.var "q") (.var "bq")) 213,   -- 209
      .assign "bq" (.var "q"),   -- 210
      .assign "wk" (.var "w"),   -- 211
      .jmp 213,   -- 212
      .jmp 214,   -- 213
      .assign "w" (.add (.var "w") (.lit 1)),   -- 214
      .jmp 205,   -- 215
      .br (.ne (.var "wk") (.lit 0)) 219,   -- 216
      .xchg "_" (Ref.at "on" (.var "wk")) (.lit 0),   -- 217
      .jmp 219,   -- 218
      .br (.ne (.var "wk") (.lit 0)) 255,   -- 219
      .assign "p" (.lit 4),   -- 220
      .assign "w" (.lit 1),   -- 221
      .br (.lt (.var "w") (.lit 5)) 232,   -- 222
      .load "m" (Ref.at "on" (.var "w")),   -- 223
      .br (.eq (.var "m") (.var "l")) 230,   -- 224
      .load "q" (Ref.at "tpri" (.var "w")),   -- 225
      .br (.lt (.var "q") (.var "p")) 229,   -- 226
      .assign "p" (.var "q"),   -- 227
      .jmp 229,   -- 228
      .jmp 230,   -- 229
      .assign "w" (.add (.var "w") (.lit 1)),   -- 230
      .jmp 222,   -- 231
      .br (.lt (.var "p") (.lit 4)) 253,   -- 232
      .assign "t" (.var "wk"),   -- 233
      .load "i" (Ref.at "inh" (.var "ts")),   -- 234
      .br (.and (.ne (.var "i") (.sym "THREAD_NONE" 0)) (.ne (.var "i") (.var "t"))) 239,   -- 235
      .assign "ok" (.lit 0),   -- 236
      .jmp 252,   -- 237
      .jmp 239,   -- 238
      .br (.eq (.var "i") (.sym "THREAD_NONE" 0)) 244,   -- 239
      .fetchAdd "_" (Ref.at "lent" (.add (.mul (.var "t") (.lit 4)) (.var "p"))) (.lit 1),   -- 240
      .xchg "_" (Ref.at "tepri" (.var "ts")) (.var "p"),   -- 241
      .xchg "_" (Ref.at "inh" (.var "ts")) (.var "t"),   -- 242
      .jmp 250,   -- 243
      .load "e" (Ref.at "tepri" (.var "ts")),   -- 244
      .br (.lt (.var "p") (.var "e")) 250,   -- 245
      .fetchAdd "_" (Ref.at "lent" (.add (.mul (.var "t") (.lit 4)) (.var "p"))) (.lit 1),   -- 246
      .xchg "_" (Ref.at "tepri" (.var "ts")) (.var "p"),   -- 247
      .fetchAdd "_" (Ref.at "back" (.add (.mul (.var "t") (.lit 4)) (.var "e"))) (.lit 1),   -- 248
      .jmp 250,   -- 249
      .prim "lend_changed",   -- 250
      .assign "ok" (.lit 1),   -- 251
      .jmp 253,   -- 252
      .cas "wo" (Ref.at "state" (.var "wk")) (.lit 0) (.lit 3),   -- 253
      .jmp 255,   -- 254
      .fetchAdd "_" (Ref.at "lk_owner" (.var "ch")) (.lit 1),   -- 255
      .prim "preempt_enable",   -- 256
      .assign "top" (.var "nb"),   -- 257
      .jmp 4,   -- 258
      .fetchAdd "en" (Ref.at "ep" (.var "self")) (.lit 1),   -- 259
      .assign "ts" (.var "l"),   -- 260
      .jmp 35,   -- 261
      .load "e0" (Ref.at "ep" (.var "o")),   -- 262
      .jmp 133,   -- 263
      .load "e1" (Ref.at "ep" (.var "o")),   -- 264
      .br (.eq (.var "e1") (.var "e0")) 152,   -- 265
      .br (.ne (.var "m") (.var "l2")) 156,   -- 266
      .jmp 152   -- 267
    ] := by
  decide

set_option maxRecDepth 20000 in
/-- The count is a fetch-and-add, so the program still has no plain
store and its x86-TSO runs are its SC runs (`ReachT_storeFree`). -/
theorem prog_storeFree : storeFree prog = true := by decide

/-- A walker at 151 put at 152, nothing else changed: the walk ended
though `m` may be `l2`. It is the one step of `prog` that `prog0`
does not make (265, the count found changed, seen through
lend_walk2_view.lean's `seenPc`); each invariant of `prog0` is proved
across it by itself. -/
def leave {n : Nat} (t : Sys n) (k : Fin n) : Sys n :=
  { g := t.g, cpu := upd t.cpu k { t.cpu k with pc := 152 }, ctx := t.ctx }

end Concurrency.LendWalk2
