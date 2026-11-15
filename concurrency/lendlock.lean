-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang
import model.Sem
import model.TSO
import concurrency.corelock
import concurrency.lend
import concurrency.adaptive

/-!
# concurrency/lendlock.lean

The adaptive lock with priority lending, as one program: the lock's
word protocol (concurrency/adaptive.lean), the turnstile's queue by
level (concurrency/turnstile2.lean), the lending record
(concurrency/lend.lean) and the walk with the enrolment count
(concurrency/lend_walk2.lean). PLAN.md, "G8".

A CHECKPOINT (HACKING.md, "Working in parallel"). This file states
the program, its listing (`prog_eq`), the words it stores plainly
(`prog_storeKinds`) and that its lock prints as adaptive.c
(`acquire_text`, `release_text`). concurrency/lendlock_sim.py runs the listing on
random schedules and checks what the four families prove of their
own programs; that is evidence, not proof. NO THEOREM of this
program's reachable states is here: each family's theorems are of
its own test program, and the join is owed (PLAN.md, "G8", says
what, and why it is not a simulation onto lend_walk2.lean's `prog`).

How the lending calls enter the lock, and why so. adaptive.c calls
`turnstile_block(l, b)` and `more = turnstile_wakeone(l)`, and
adaptive.lean has both as `call`s whose bodies are its abstract
turnstile. The lending is in those two functions' real bodies, here:
adaptive.lean's text, its 82 pcs and adaptive.c do not change by a
byte, so no program that embeds the lock's bodies (the descriptor
table's, the vnode count's, the tty's, the pipe's) moves a pc or is
built again. The calls, in the walk's order:

    turnstile_block(l, b), the lock's chain held:
      on[self] = l                    exchange        walk 33
      ep[self] += 1                   locked add      walk 259
      lend_return(l, self)            lend.c          walk 35..43
      p = lend_epri(self, base)       lend.c          walk 44..56
      enqueue self at level p         turnstile2      walk 57
      lend_walk(l, p)           below           walk 58..164
      block                           scheduler       walk 165..176
    turnstile_wakeone(l), the lock's chain held:
      lend_return(l, self)            lend.c          walk 192..201
      pop the best sleeper            turnstile2      walk 202..217
      if sleepers remain:
        p = turnstile_best(l, NPRIO)                  walk 220..231
        lend_inherit(l, popped, p)    lend.c          walk 232..252
      wake it                         scheduler       walk 253
      more = sleepers remain, or the record lends
    lend_walk(l, p): lend_walk2.lean's `walk` with the count's
      three instructions where they belong (after 132, after 150),
      `turnstile_best` the scan of the level heads below `p`, and
      `turnstile_change_pri` turnstile2's move.

Three things are not as the families have them, each forced.

(1) The record is the lock's. lend_walk2.lean's turnstile is its
lock (`ts = l`), and a turnstile there lends to a thread in transit
after its last sleeper is gone. The kernel's turnstile is a thread's,
donated to a lock while threads sleep on it and gone with the last
of them, so the record (`inh`, `tepri`) cannot live in it: it is two
words of the lock (`l->inheritor`, `l->epri`), and lend.c's `ts` is a
`struct adaptive *`. lend.lean's text is unchanged; its printer's
types are not.

(2) `more`. adaptive.lean's release returns by its fast path when
the flag `waiters[l]` reads 0, and never takes the chain lock;
lend_walk2.lean's release has no flag and always gives back under
the chain. With `more` the count of sleepers alone (adaptive.lean's
abstract wake), a thread in transit that is lent through the lock
keeps the loan when the last sleeper is popped by another releaser,
the flag is cleared, the thread takes the lock, and its release
returns by the fast path with the loan standing: lent for ever, or
until the lock is next contended (lendlock_sim.py, `countmore`, is
that program and fails). So the wake also answers 1 while the record
lends, the flag then stays set, and the lent thread's release takes
the slow path and gives back. What that keeps: `inh[l]` is not
THREAD_NONE only while `waiters[l]` is 1 (the simulator's `F:`).
adaptive.lean's abstract wake computes `more` from the count, so its
theorems are of a flag cleared one release earlier than this one's;
that its safety theorems do not depend on when the flag is cleared
late is argued (a flag set with nobody enrolled is a state its
invariant already admits, pc 24 then 25) and owed as a theorem.

(3) The chain. adaptive.lean takes a lock's chain to be any function
of the lock (`l % NCHAIN + 1` in its test); the walk takes chain
locks hand over hand and needs the chain to ascend with the lock's
rank. Here it is the lock's own index, as in lend_walk2.lean; the C's
adaptive_chain ascends with the class (concurrency/adaptive.h).

The woken thread does not clear its own `on` word (lend_walk2.lean,
174): the waker cleared it under the chain (turnstile2.lean, 70).

Names. One CPU has one namespace of locals, and the bodies inlined
here are four families': `b` is adaptive.lean's chain until the
block path's `b = base[self]`, which is the walk's 44 verbatim (the
chain is computed again at the block, `ch`); `ts` is the lock as the
record's index (lend.lean), so the turnstile is `tq`; `t` is the
thread lent to and, in the wake, the thread popped, which is the
thread the release lends to. `w` is adaptive.lean's read of the flag.

The test. Each CPU is thread cpu + 1 with a base level chosen once.
It forever takes a lock above every lock it holds, or releases the
top one, or is taken off its CPU and put back (RUNNABLE, then
RUNNING: without that no spinner ever blocks; adaptive.lean's
`offCpu`). Locks are 1..NLOCKS in rank order, as in lend_walk2.lean.

Assumed, as each family assumes it: one thread per CPU; the chain of
blocked owners ascends in rank (the test only nests upward); a level
is below NPRIO; `lend_changed` has no effect on modelled words (in
the C it requeues: concurrency/lend_prims.h). And one thing new: the
enrolment count is a 64-bit word in the C and a natural number here
(concurrency/INVARIANTS.md, "Priority is lent", states the no-wrap
assumption once).
-/

set_option warningAsError true

namespace Concurrency.LendLock
open Model

def BLOCKED  : Nat := 0
def RUNNING  : Nat := 1
def RUNNABLE : Nat := 2
def WAKING   : Nat := 3
def NTHREADS : Nat := 4
def NLOCKS : Nat := 3
def NPRIO : Nat := Concurrency.Lend.NPRIO

def cNONE : Expr := .sym "THREAD_NONE" 0
def cTSNONE : Expr := .sym "TURNSTILE_NONE" 0
def cRUNNING : Expr := .sym "THREAD_RUNNING" RUNNING
/-- No lock: the `on` word of a thread that sleeps on none. -/
def cLNONE : Expr := .sym "ADAPTIVE_NONE" 0

/-- The word of turnstile `tq` at level `p`. -/
def idx (tq p : Expr) : Expr := .add (.mul tq (.lit NPRIO)) p

def ownerOf (l : Expr) : Ref := Ref.at "owner" l
def waitersOf (l : Expr) : Ref := Ref.at "waiters" l
def belowOf (l : Expr) : Ref := Ref.at "below" l
def stateOf (t : Expr) : Ref := Ref.at "state" t
def baseOf (t : Expr) : Ref := Ref.at "base" t
def onOf (t : Expr) : Ref := Ref.at "on" t
def epOf (t : Expr) : Ref := Ref.at "ep" t
def tsOf (t : Expr) : Ref := Ref.at "ts" t
def tnextOf (t : Expr) : Ref := Ref.at "tnext" t
def tprevOf (t : Expr) : Ref := Ref.at "tprev" t
def tpriOf (t : Expr) : Ref := Ref.at "tpri" t
def ltsOf (l : Expr) : Ref := Ref.at "lts" l
def sobjOf (tq : Expr) : Ref := Ref.at "sobj" tq
def headAt (tq p : Expr) : Ref := Ref.at "head" (idx tq p)
def tailAt (tq p : Expr) : Ref := Ref.at "tail" (idx tq p)
def cntOf (tq : Expr) : Ref := Ref.at "cnt" tq
def curOf (c : Expr) : Ref := Ref.at "current" c
def blkOf (c : Expr) : Ref := Ref.at "blk" c
def lkNext (c : Expr) : Ref := Ref.at "lk_next" c
def lkOwner (c : Expr) : Ref := Ref.at "lk_owner" c

def seqs : List Stmt → Stmt
  | [] => .skip
  | [s] => s
  | s :: r => .seq s (seqs r)

/-- The chain lock named by local `c`, concurrency/corelock.lean
inlined. -/
def chainAcquire (c : String) : Stmt :=
  .call s!"corelock_acquire(SQ_LOCK({c}))"
    (Concurrency.CoreLock.acquire (lkNext (.var c)) (lkOwner (.var c)) "tk" "sv")
def chainRelease (c : String) : Stmt :=
  .call s!"corelock_release(SQ_LOCK({c}))" (Concurrency.CoreLock.release (lkOwner (.var c)))
/-- `c = adaptive_chain(lk)`: the lock's own index here; in the C a
function that ascends with the lock's class. -/
def chainOf (c lk : String) : Stmt :=
  .call s!"{c} = adaptive_chain({lk})" (.assign c (.var lk))

/-! ## The turnstile's queue by level (turnstile2.lean's bodies, the
turnstile named `tq`) -/

/-- Append thread `x` at the tail of level `p` of `tq`. -/
def append (x : String) : Stmt := seqs [
  .store (tnextOf (.var x)) cNONE,
  .load "tl" (tailAt (.var "tq") (.var "p")),
  .store (tprevOf (.var x)) (.var "tl"),
  .ite (.eq (.var "tl") cNONE)
    (.store (headAt (.var "tq") (.var "p")) (.var x))
    (.store (tnextOf (.var "tl")) (.var x)),
  .store (tailAt (.var "tq") (.var "p")) (.var x),
  .store (tpriOf (.var x)) (.var "p")]

/-- Unlink thread `x` from its level `q` of `tq`. -/
def unlink (x : String) : Stmt := seqs [
  .load "n" (tnextOf (.var x)),
  .load "pv" (tprevOf (.var x)),
  .ite (.eq (.var "pv") cNONE)
    (.store (headAt (.var "tq") (.var "q")) (.var "n"))
    (.store (tnextOf (.var "pv")) (.var "n")),
  .ite (.eq (.var "n") cNONE)
    (.store (tailAt (.var "tq") (.var "q")) (.var "pv"))
    (.store (tprevOf (.var "n")) (.var "pv"))]

/-- The head of the best level that has one, from level `q` up. -/
def best : Stmt := seqs [
  .load "t" (headAt (.var "tq") (.var "q")),
  .«while» (.eq (.var "t") cNONE)
    (seqs [.assign "q" (.add (.var "q") (.lit 1)),
           .load "t" (headAt (.var "tq") (.var "q"))])]

/-- `p = turnstile_best(lk, p)`: the best waiting level of lock `lk`
if it is better than `p`, else `p`. Chain lock of `lk` held. A scan
of the level heads below `p`; lend_walk2.lean's scan of the threads
(concurrency/turnstile2_export.lean, `best_is_min`, is why the two
agree, of turnstile2.lean's program). -/
def bestBody (lk : String) : Stmt := .block (seqs [
  .load "tq" (ltsOf (.var lk)),
  .ite (.eq (.var "tq") cTSNONE) .ret .skip,
  .assign "q" (.lit 0),
  .«while» (.lt (.var "q") (.var "p")) (seqs [
    .load "h" (headAt (.var "tq") (.var "q")),
    .ite (.ne (.var "h") cNONE) (.seq (.assign "p" (.var "q")) .ret) .skip,
    .assign "q" (.add (.var "q") (.lit 1))])])
def bestOf (lk : String) : Stmt := .call s!"p = turnstile_best({lk}, p)" (bestBody lk)

/-- `turnstile_change_pri(lk, x, p)`: thread `x`, asleep on `lk`,
moves to the back of level `p`; nothing if it is there already.
Chain lock of `lk` held. turnstile2.lean's `changePri`. -/
def changePriBody (lk x : String) : Stmt := .block (seqs [
  .load "tq" (ltsOf (.var lk)),
  .load "q" (tpriOf (.var x)),
  .ite (.eq (.var "q") (.var "p")) .ret .skip,
  unlink x,
  append x])

/-! ## The walk (lend_walk2.lean's `walk`, with the count) -/

def dropHop : Stmt :=
  .ite (.ne (.var "x") (.var "l")) (.seq (chainOf "ch" "x") (chainRelease "ch")) .skip

/-- `lend_walk(l, p)`: the caller is enrolled on `l` at level
`p` and holds `l`'s chain lock. -/
def walk : Stmt := .block (seqs [
  .assign "x" (.var "l"),
  .«while» .tt (seqs [
    .load "o" (ownerOf (.var "x")),
    .ite (.eq (.var "o") cNONE) (.load "o" (Concurrency.Lend.inhOf (.var "x"))) .skip,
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
    .load "e0" (epOf (.var "o")),
    .load "l2" (onOf (.var "o")),
    dropHop,
    .ite (.eq (.var "l2") cLNONE) .ret .skip,
    chainOf "ch" "l2",
    chainAcquire "ch",
    .load "ml" (onOf (.var "o")),
    .load "e1" (epOf (.var "o")),
    .ite (.or (.ne (.var "e1") (.var "e0")) (.ne (.var "ml") (.var "l2")))
      (.seq (chainRelease "ch") .ret) .skip,
    .load "q" (tpriOf (.var "o")),
    .ite (.lt (.var "p") (.var "q")) .skip (.seq (chainRelease "ch") .ret),
    .call "turnstile_change_pri(l2, o, p)" (changePriBody "l2" "o"),
    .assign "x" (.var "l2")])])

/-! ## The block and the wake -/

def schedBlock : Stmt :=
  .seq (.xchg "_" (stateOf (.var "self")) (.lit BLOCKED))
  (.seq (.fetchAdd "_" (lkOwner (.var "ch")) (.lit 1))
  (.seq (.load "st2" (stateOf (.var "self")))
  (.seq (.«while» (.eq (.var "st2") (.lit BLOCKED))
          (.seq (.prim "pause") (.load "st2" (stateOf (.var "self")))))
        (.xchg "_" (stateOf (.var "self")) (.lit RUNNING)))))

/-- `turnstile_block(l, b)`: chain lock of `l` held. -/
def block : Stmt := .block (seqs [
  .load "self" (curOf .cpu),
  .xchg "_" (onOf (.var "self")) (.var "l"),
  .fetchAdd "_" (epOf (.var "self")) (.lit 1),
  .assign "ts" (.var "l"),
  .assign "t" (.var "self"),
  .call "lend_return(ts, t)" Concurrency.Lend.giveBack,
  .load "b" (baseOf (.var "self")),
  .call "r = lend_epri(t, b)" Concurrency.Lend.scan,
  .assign "p" (.var "r"),
  .load "tq" (ltsOf (.var "l")),
  .ite (.eq (.var "tq") cTSNONE)
    (seqs [.load "tq" (tsOf (.var "self")),
           .store (ltsOf (.var "l")) (.var "tq"),
           .store (sobjOf (.var "tq")) (.var "l")])
    .skip,
  append "self",
  .load "c" (cntOf (.var "tq")),
  .store (cntOf (.var "tq")) (.add (.var "c") (.lit 1)),
  .prim "turnstile_count",
  .call "lend_walk(l, p)" walk,
  chainOf "ch" "l",
  .store (blkOf .cpu) (.var "ch"),
  .call "sched_block()" schedBlock])

def schedWake : Stmt := .cas "wo" (stateOf (.var "t")) (.lit BLOCKED) (.lit WAKING)

/-- `more = turnstile_wakeone(l)`: chain lock of `l` held. -/
def wakeone : Stmt := .block (seqs [
  .load "self" (curOf .cpu),
  .assign "ts" (.var "l"),
  .assign "t" (.var "self"),
  .call "lend_return(ts, t)" Concurrency.Lend.giveBack,
  .load "tq" (ltsOf (.var "l")),
  .ite (.eq (.var "tq") cTSNONE)
    (.assign "more" (.lit 0))
    (seqs [
      .assign "q" (.lit 0),
      best,
      unlink "t",
      .xchg "_" (onOf (.var "t")) cLNONE,
      .load "c" (cntOf (.var "tq")),
      .store (cntOf (.var "tq")) (.sub (.var "c") (.lit 1)),
      .ite (.eq (.var "c") (.lit 1))
        (seqs [.store (ltsOf (.var "l")) cTSNONE,
               .store (sobjOf (.var "tq")) (.sym "NULL" 0),
               .assign "more" (.lit 0)])
        (seqs [.load "m" (tsOf (.var "t")),
               .ite (.eq (.var "m") (.var "tq"))
                 (seqs [.assign "wk" (.var "t"),
                        best,
                        .load "m" (tsOf (.var "t")),
                        .store (tsOf (.var "wk")) (.var "m"),
                        .store (tsOf (.var "t")) (.var "tq"),
                        .assign "t" (.var "wk")])
                 .skip,
               .assign "more" (.lit 1),
               .assign "p" (.sym "NPRIO" NPRIO),
               bestOf "l",
               .ite (.lt (.var "p") (.sym "NPRIO" NPRIO))
                 (.call "ok = lend_inherit(ts, t, p)" Concurrency.Lend.inherit) .skip]),
      .call "sched_wake(t)" schedWake]),
  .load "i" (Concurrency.Lend.inhOf (.var "ts")),
  .ite (.ne (.var "i") cNONE) (.assign "more" (.lit 1)) .skip])

/-! ## The lock (adaptive.lean's protocol, the chain the lock's own) -/

/-- `adaptive_acquire(l)`, adaptive.lean's with the block's body
`blk`. -/
def acquireWith (blk : Stmt) : Stmt :=
  .block (
  .seq (.assign "me" .cpu)
  (.seq (.load "self" (curOf (.var "me")))
        (.«while» .tt
          (.seq (.cas "old" (ownerOf (.var "l")) cNONE (.var "self"))
          (.seq (.ite (.eq (.var "old") cNONE) .ret .skip)
          (.seq (.load "st" (stateOf (.var "old")))
                (.ite (.eq (.var "st") cRUNNING)
                  (.prim "pause")
                  (.seq (chainOf "b" "l")
                  (.seq (chainAcquire "b")
                  (.seq (.xchg "_" (waitersOf (.var "l")) (.lit 1))
                  (.seq (.cas "old" (ownerOf (.var "l")) cNONE (.var "self"))
                        (.ite (.eq (.var "old") cNONE)
                          (.seq (chainRelease "b") .ret)
                          (.call "turnstile_block(l, b)" blk)))))))))))))

/-- `adaptive_release(l)`, adaptive.lean's with the wake's body
`wk`. -/
def releaseWith (wk : Stmt) : Stmt :=
  .block (
  .seq (.xchg "_" (ownerOf (.var "l")) cNONE)
  (.seq (.load "w" (waitersOf (.var "l")))
  (.seq (.ite (.eq (.var "w") (.lit 0)) .ret .skip)
  (.seq (chainOf "b" "l")
  (.seq (chainAcquire "b")
  (.seq (.call "more = turnstile_wakeone(l)" wk)
  (.seq (.ite (.eq (.var "more") (.lit 0)) (.xchg "_" (waitersOf (.var "l")) (.lit 0)) .skip)
        (chainRelease "b"))))))))

def acquire : Stmt := acquireWith block
def release : Stmt := releaseWith wakeone

/-- A statement with every call's body dropped: what the printer
reads of it (model/Print.lean prints a call's text and never its
body, and declares no local of the body's). -/
def textOf : Stmt → Stmt
  | .seq a b => .seq (textOf a) (textOf b)
  | .ite c t e => .ite c (textOf t) (textOf e)
  | .«while» c b => .«while» c (textOf b)
  | .call t _ => .call t .skip
  | .ghost b => .ghost (textOf b)
  | .block b => .block (textOf b)
  | s => s

/-- The lock here is the lock adaptive.c is printed from, but for
what its calls stand for: adaptive.lean's `acquire` and `release`
and this module's differ only inside the bodies of calls (the
chain's function, and the block and the wake, abstract there and
real here), so the two print the same C. -/
theorem acquire_text : textOf acquire = textOf Concurrency.Adaptive.acquire := by
  simp [textOf, acquire, acquireWith, Concurrency.Adaptive.acquire, chainOf, chainAcquire,
    chainRelease, Concurrency.Adaptive.chainOf, Concurrency.Adaptive.chainAcquire,
    Concurrency.Adaptive.chainRelease, ownerOf, stateOf, curOf, waitersOf,
    Concurrency.Adaptive.ownerOf, Concurrency.Adaptive.stateOf, Concurrency.Adaptive.curOf,
    Concurrency.Adaptive.waitersOf, cNONE, cRUNNING, Concurrency.Adaptive.cNONE,
    Concurrency.Adaptive.cRUNNING, RUNNING, Concurrency.Adaptive.RUNNING]
  decide

theorem release_text : textOf release = textOf Concurrency.Adaptive.release := by
  simp [textOf, release, releaseWith, Concurrency.Adaptive.release, chainOf, chainAcquire,
    chainRelease, Concurrency.Adaptive.chainOf, Concurrency.Adaptive.chainAcquire,
    Concurrency.Adaptive.chainRelease, ownerOf, waitersOf, Concurrency.Adaptive.ownerOf,
    Concurrency.Adaptive.waitersOf, cNONE, Concurrency.Adaptive.cNONE]
  decide

def initCpu : Stmt := seqs [
  .xchg "_" (curOf .cpu) (.add .cpu (.lit 1)),
  .xchg "_" (stateOf (.add .cpu (.lit 1))) (.lit RUNNING),
  .xchg "_" (tsOf (.add .cpu (.lit 1))) (.add .cpu (.lit 1)),
  .choose "p" (.lit NPRIO),
  .xchg "_" (baseOf (.add .cpu (.lit 1))) (.var "p")]

/-- What every CPU runs, forever. `top` is the highest lock held and
`below[l]` the lock held under `l`. -/
def test : Stmt :=
  .seq initCpu
    (.«while» .tt (seqs [
      .choose "op" (.lit 3),
      .ite (.eq (.var "op") (.lit 0))
        (seqs [.choose "l" (.lit NLOCKS),
               .assign "l" (.add (.var "l") (.lit 1)),
               .ite (.lt (.var "top") (.var "l"))
                 (seqs [acquire,
                        .xchg "_" (belowOf (.var "l")) (.var "top"),
                        .assign "top" (.var "l")])
                 .skip])
        (.ite (.eq (.var "op") (.lit 1))
          (.ite (.eq (.var "top") (.lit 0)) .skip
            (seqs [.assign "l" (.var "top"),
                   .load "nb" (belowOf (.var "l")),
                   release,
                   .assign "top" (.var "nb")]))
          (seqs [.load "self" (curOf .cpu),
                 .xchg "_" (stateOf (.var "self")) (.lit RUNNABLE),
                 .xchg "_" (stateOf (.var "self")) (.lit RUNNING)]))]))

def prog : List Instr := compile test 0

set_option maxRecDepth 40000 in
theorem prog_length : prog.length = 351 := by decide

set_option maxRecDepth 40000 in
theorem prog_eq : prog =
    [
      .xchg "_" (Ref.at "current" .cpu) (.add .cpu (.lit 1)),   -- 0
      .xchg "_" (Ref.at "state" (.add .cpu (.lit 1))) (.lit 1),   -- 1
      .xchg "_" (Ref.at "ts" (.add .cpu (.lit 1))) (.add .cpu (.lit 1)),   -- 2
      .choose "p" (.lit 4),   -- 3
      .xchg "_" (Ref.at "base" (.add .cpu (.lit 1))) (.var "p"),   -- 4
      .br .tt 351,   -- 5
      .choose "op" (.lit 3),   -- 6
      .br (.eq (.var "op") (.lit 0)) 230,   -- 7
      .choose "l" (.lit 3),   -- 8
      .assign "l" (.add (.var "l") (.lit 1)),   -- 9
      .br (.lt (.var "top") (.var "l")) 229,   -- 10
      .assign "me" .cpu,   -- 11
      .load "self" (Ref.at "current" (.var "me")),   -- 12
      .br .tt 226,   -- 13
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 14
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 18,   -- 15
      .jmp 226,   -- 16
      .jmp 18,   -- 17
      .load "st" (Ref.at "state" (.var "old")),   -- 18
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 22,   -- 19
      .prim "pause",   -- 20
      .jmp 225,   -- 21
      .assign "b" (.var "l"),   -- 22
      .prim "preempt_disable",   -- 23
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 24
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 25
      .br (.ne (.var "sv") (.var "tk")) 30,   -- 26
      .prim "pause",   -- 27
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 28
      .jmp 26,   -- 29
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 30
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 31
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 37,   -- 32
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 33
      .prim "preempt_enable",   -- 34
      .jmp 226,   -- 35
      .jmp 225,   -- 36
      .load "self" (Ref.at "current" .cpu),   -- 37
      .xchg "_" (Ref.at "on" (.var "self")) (.var "l"),   -- 38
      .fetchAdd "_" (Ref.at "ep" (.var "self")) (.lit 1),   -- 39
      .assign "ts" (.var "l"),   -- 40
      .assign "t" (.var "self"),   -- 41
      .load "i" (Ref.at "inh" (.var "ts")),   -- 42
      .br (.ne (.var "i") (.var "t")) 46,   -- 43
      .jmp 50,   -- 44
      .jmp 46,   -- 45
      .load "e" (Ref.at "tepri" (.var "ts")),   -- 46
      .xchg "_" (Ref.at "inh" (.var "ts")) (.sym "THREAD_NONE" 0),   -- 47
      .fetchAdd "_" (Ref.at "back" (.add (.mul (.var "t") (.lit 4)) (.var "e"))) (.lit 1),   -- 48
      .prim "lend_changed",   -- 49
      .load "b" (Ref.at "base" (.var "self")),   -- 50
      .assign "q" (.lit 0),   -- 51
      .br (.lt (.var "q") (.var "b")) 61,   -- 52
      .load "bk" (Ref.at "back" (.add (.mul (.var "t") (.lit 4)) (.var "q"))),   -- 53
      .load "ln" (Ref.at "lent" (.add (.mul (.var "t") (.lit 4)) (.var "q"))),   -- 54
      .br (.ne (.var "bk") (.var "ln")) 59,   -- 55
      .assign "r" (.var "q"),   -- 56
      .jmp 62,   -- 57
      .jmp 59,   -- 58
      .assign "q" (.add (.var "q") (.lit 1)),   -- 59
      .jmp 52,   -- 60
      .assign "r" (.var "b"),   -- 61
      .assign "p" (.var "r"),   -- 62
      .load "tq" (Ref.at "lts" (.var "l")),   -- 63
      .br (.eq (.var "tq") (.sym "TURNSTILE_NONE" 0)) 69,   -- 64
      .load "tq" (Ref.at "ts" (.var "self")),   -- 65
      .store (Ref.at "lts" (.var "l")) (.var "tq"),   -- 66
      .store (Ref.at "sobj" (.var "tq")) (.var "l"),   -- 67
      .jmp 69,   -- 68
      .store (Ref.at "tnext" (.var "self")) (.sym "THREAD_NONE" 0),   -- 69
      .load "tl" (Ref.at "tail" (.add (.mul (.var "tq") (.lit 4)) (.var "p"))),   -- 70
      .store (Ref.at "tprev" (.var "self")) (.var "tl"),   -- 71
      .br (.eq (.var "tl") (.sym "THREAD_NONE" 0)) 75,   -- 72
      .store (Ref.at "head" (.add (.mul (.var "tq") (.lit 4)) (.var "p"))) (.var "self"),   -- 73
      .jmp 76,   -- 74
      .store (Ref.at "tnext" (.var "tl")) (.var "self"),   -- 75
      .store (Ref.at "tail" (.add (.mul (.var "tq") (.lit 4)) (.var "p"))) (.var "self"),   -- 76
      .store (Ref.at "tpri" (.var "self")) (.var "p"),   -- 77
      .load "c" (Ref.at "cnt" (.var "tq")),   -- 78
      .store (Ref.at "cnt" (.var "tq")) (.add (.var "c") (.lit 1)),   -- 79
      .prim "turnstile_count",   -- 80
      .assign "x" (.var "l"),   -- 81
      .br .tt 215,   -- 82
      .load "o" (Ref.at "owner" (.var "x")),   -- 83
      .br (.eq (.var "o") (.sym "THREAD_NONE" 0)) 87,   -- 84
      .load "o" (Ref.at "inh" (.var "x")),   -- 85
      .jmp 87,   -- 86
      .br (.eq (.var "o") (.sym "THREAD_NONE" 0)) 95,   -- 87
      .br (.ne (.var "x") (.var "l")) 93,   -- 88
      .assign "ch" (.var "x"),   -- 89
      .fetchAdd "_" (Ref.at "lk_owner" (.var "ch")) (.lit 1),   -- 90
      .prim "preempt_enable",   -- 91
      .jmp 93,   -- 92
      .jmp 215,   -- 93
      .jmp 95,   -- 94
      .load "tq" (Ref.at "lts" (.var "x")),   -- 95
      .br (.eq (.var "tq") (.sym "TURNSTILE_NONE" 0)) 99,   -- 96
      .jmp 108,   -- 97
      .jmp 99,   -- 98
      .assign "q" (.lit 0),   -- 99
      .br (.lt (.var "q") (.var "p")) 108,   -- 100
      .load "h" (Ref.at "head" (.add (.mul (.var "tq") (.lit 4)) (.var "q"))),   -- 101
      .br (.ne (.var "h") (.sym "THREAD_NONE" 0)) 106,   -- 102
      .assign "p" (.var "q"),   -- 103
      .jmp 108,   -- 104
      .jmp 106,   -- 105
      .assign "q" (.add (.var "q") (.lit 1)),   -- 106
      .jmp 100,   -- 107
      .assign "ts" (.var "x"),   -- 108
      .assign "t" (.var "o"),   -- 109
      .load "i" (Ref.at "inh" (.var "ts")),   -- 110
      .br (.and (.ne (.var "i") (.sym "THREAD_NONE" 0)) (.ne (.var "i") (.var "t"))) 115,   -- 111
      .assign "ok" (.lit 0),   -- 112
      .jmp 128,   -- 113
      .jmp 115,   -- 114
      .br (.eq (.var "i") (.sym "THREAD_NONE" 0)) 120,   -- 115
      .fetchAdd "_" (Ref.at "lent" (.add (.mul (.var "t") (.lit 4)) (.var "p"))) (.lit 1),   -- 116
      .xchg "_" (Ref.at "tepri" (.var "ts")) (.var "p"),   -- 117
      .xchg "_" (Ref.at "inh" (.var "ts")) (.var "t"),   -- 118
      .jmp 126,   -- 119
      .load "e" (Ref.at "tepri" (.var "ts")),   -- 120
      .br (.lt (.var "p") (.var "e")) 126,   -- 121
      .fetchAdd "_" (Ref.at "lent" (.add (.mul (.var "t") (.lit 4)) (.var "p"))) (.lit 1),   -- 122
      .xchg "_" (Ref.at "tepri" (.var "ts")) (.var "p"),   -- 123
      .fetchAdd "_" (Ref.at "back" (.add (.mul (.var "t") (.lit 4)) (.var "e"))) (.lit 1),   -- 124
      .jmp 126,   -- 125
      .prim "lend_changed",   -- 126
      .assign "ok" (.lit 1),   -- 127
      .br (.eq (.var "ok") (.lit 0)) 158,   -- 128
      .load "i" (Ref.at "inh" (.var "ts")),   -- 129
      .br (.eq (.var "i") (.sym "THREAD_NONE" 0)) 133,   -- 130
      .jmp 138,   -- 131
      .jmp 133,   -- 132
      .load "e" (Ref.at "tepri" (.var "ts")),   -- 133
      .xchg "_" (Ref.at "inh" (.var "ts")) (.sym "THREAD_NONE" 0),   -- 134
      .fetchAdd "_" (Ref.at "back" (.add (.mul (.var "i") (.lit 4)) (.var "e"))) (.lit 1),   -- 135
      .assign "t" (.var "i"),   -- 136
      .prim "lend_changed",   -- 137
      .assign "t" (.var "o"),   -- 138
      .load "i" (Ref.at "inh" (.var "ts")),   -- 139
      .br (.and (.ne (.var "i") (.sym "THREAD_NONE" 0)) (.ne (.var "i") (.var "t"))) 144,   -- 140
      .assign "ok" (.lit 0),   -- 141
      .jmp 157,   -- 142
      .jmp 144,   -- 143
      .br (.eq (.var "i") (.sym "THREAD_NONE" 0)) 149,   -- 144
      .fetchAdd "_" (Ref.at "lent" (.add (.mul (.var "t") (.lit 4)) (.var "p"))) (.lit 1),   -- 145
      .xchg "_" (Ref.at "tepri" (.var "ts")) (.var "p"),   -- 146
      .xchg "_" (Ref.at "inh" (.var "ts")) (.var "t"),   -- 147
      .jmp 155,   -- 148
      .load "e" (Ref.at "tepri" (.var "ts")),   -- 149
      .br (.lt (.var "p") (.var "e")) 155,   -- 150
      .fetchAdd "_" (Ref.at "lent" (.add (.mul (.var "t") (.lit 4)) (.var "p"))) (.lit 1),   -- 151
      .xchg "_" (Ref.at "tepri" (.var "ts")) (.var "p"),   -- 152
      .fetchAdd "_" (Ref.at "back" (.add (.mul (.var "t") (.lit 4)) (.var "e"))) (.lit 1),   -- 153
      .jmp 155,   -- 154
      .prim "lend_changed",   -- 155
      .assign "ok" (.lit 1),   -- 156
      .jmp 158,   -- 157
      .load "e0" (Ref.at "ep" (.var "o")),   -- 158
      .load "l2" (Ref.at "on" (.var "o")),   -- 159
      .br (.ne (.var "x") (.var "l")) 165,   -- 160
      .assign "ch" (.var "x"),   -- 161
      .fetchAdd "_" (Ref.at "lk_owner" (.var "ch")) (.lit 1),   -- 162
      .prim "preempt_enable",   -- 163
      .jmp 165,   -- 164
      .br (.eq (.var "l2") (.sym "ADAPTIVE_NONE" 0)) 168,   -- 165
      .jmp 215,   -- 166
      .jmp 168,   -- 167
      .assign "ch" (.var "l2"),   -- 168
      .prim "preempt_disable",   -- 169
      .fetchAdd "tk" (Ref.at "lk_next" (.var "ch")) (.lit 1),   -- 170
      .load "sv" (Ref.at "lk_owner" (.var "ch")),   -- 171
      .br (.ne (.var "sv") (.var "tk")) 176,   -- 172
      .prim "pause",   -- 173
      .load "sv" (Ref.at "lk_owner" (.var "ch")),   -- 174
      .jmp 172,   -- 175
      .load "ml" (Ref.at "on" (.var "o")),   -- 176
      .load "e1" (Ref.at "ep" (.var "o")),   -- 177
      .br (.or (.ne (.var "e1") (.var "e0")) (.ne (.var "ml") (.var "l2"))) 183,   -- 178
      .fetchAdd "_" (Ref.at "lk_owner" (.var "ch")) (.lit 1),   -- 179
      .prim "preempt_enable",   -- 180
      .jmp 215,   -- 181
      .jmp 183,   -- 182
      .load "q" (Ref.at "tpri" (.var "o")),   -- 183
      .br (.lt (.var "p") (.var "q")) 186,   -- 184
      .jmp 189,   -- 185
      .fetchAdd "_" (Ref.at "lk_owner" (.var "ch")) (.lit 1),   -- 186
      .prim "preempt_enable",   -- 187
      .jmp 215,   -- 188
      .load "tq" (Ref.at "lts" (.var "l2")),   -- 189
      .load "q" (Ref.at "tpri" (.var "o")),   -- 190
      .br (.eq (.var "q") (.var "p")) 194,   -- 191
      .jmp 213,   -- 192
      .jmp 194,   -- 193
      .load "n" (Ref.at "tnext" (.var "o")),   -- 194
      .load "pv" (Ref.at "tprev" (.var "o")),   -- 195
      .br (.eq (.var "pv") (.sym "THREAD_NONE" 0)) 199,   -- 196
      .store (Ref.at "head" (.add (.mul (.var "tq") (.lit 4)) (.var "q"))) (.var "n"),   -- 197
      .jmp 200,   -- 198
      .store (Ref.at "tnext" (.var "pv")) (.var "n"),   -- 199
      .br (.eq (.var "n") (.sym "THREAD_NONE" 0)) 203,   -- 200
      .store (Ref.at "tail" (.add (.mul (.var "tq") (.lit 4)) (.var "q"))) (.var "pv"),   -- 201
      .jmp 204,   -- 202
      .store (Ref.at "tprev" (.var "n")) (.var "pv"),   -- 203
      .store (Ref.at "tnext" (.var "o")) (.sym "THREAD_NONE" 0),   -- 204
      .load "tl" (Ref.at "tail" (.add (.mul (.var "tq") (.lit 4)) (.var "p"))),   -- 205
      .store (Ref.at "tprev" (.var "o")) (.var "tl"),   -- 206
      .br (.eq (.var "tl") (.sym "THREAD_NONE" 0)) 210,   -- 207
      .store (Ref.at "head" (.add (.mul (.var "tq") (.lit 4)) (.var "p"))) (.var "o"),   -- 208
      .jmp 211,   -- 209
      .store (Ref.at "tnext" (.var "tl")) (.var "o"),   -- 210
      .store (Ref.at "tail" (.add (.mul (.var "tq") (.lit 4)) (.var "p"))) (.var "o"),   -- 211
      .store (Ref.at "tpri" (.var "o")) (.var "p"),   -- 212
      .assign "x" (.var "l2"),   -- 213
      .jmp 82,   -- 214
      .assign "ch" (.var "l"),   -- 215
      .store (Ref.at "blk" .cpu) (.var "ch"),   -- 216
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 217
      .fetchAdd "_" (Ref.at "lk_owner" (.var "ch")) (.lit 1),   -- 218
      .load "st2" (Ref.at "state" (.var "self")),   -- 219
      .br (.eq (.var "st2") (.lit 0)) 224,   -- 220
      .prim "pause",   -- 221
      .load "st2" (Ref.at "state" (.var "self")),   -- 222
      .jmp 220,   -- 223
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 224
      .jmp 13,   -- 225
      .xchg "_" (Ref.at "below" (.var "l")) (.var "top"),   -- 226
      .assign "top" (.var "l"),   -- 227
      .jmp 229,   -- 228
      .jmp 350,   -- 229
      .br (.eq (.var "op") (.lit 1)) 347,   -- 230
      .br (.eq (.var "top") (.lit 0)) 233,   -- 231
      .jmp 346,   -- 232
      .assign "l" (.var "top"),   -- 233
      .load "nb" (Ref.at "below" (.var "l")),   -- 234
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 235
      .load "w" (Ref.at "waiters" (.var "l")),   -- 236
      .br (.eq (.var "w") (.lit 0)) 240,   -- 237
      .jmp 345,   -- 238
      .jmp 240,   -- 239
      .assign "b" (.var "l"),   -- 240
      .prim "preempt_disable",   -- 241
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 242
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 243
      .br (.ne (.var "sv") (.var "tk")) 248,   -- 244
      .prim "pause",   -- 245
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 246
      .jmp 244,   -- 247
      .load "self" (Ref.at "current" .cpu),   -- 248
      .assign "ts" (.var "l"),   -- 249
      .assign "t" (.var "self"),   -- 250
      .load "i" (Ref.at "inh" (.var "ts")),   -- 251
      .br (.ne (.var "i") (.var "t")) 255,   -- 252
      .jmp 259,   -- 253
      .jmp 255,   -- 254
      .load "e" (Ref.at "tepri" (.var "ts")),   -- 255
      .xchg "_" (Ref.at "inh" (.var "ts")) (.sym "THREAD_NONE" 0),   -- 256
      .fetchAdd "_" (Ref.at "back" (.add (.mul (.var "t") (.lit 4)) (.var "e"))) (.lit 1),   -- 257
      .prim "lend_changed",   -- 258
      .load "tq" (Ref.at "lts" (.var "l")),   -- 259
      .br (.eq (.var "tq") (.sym "TURNSTILE_NONE" 0)) 263,   -- 260
      .assign "more" (.lit 0),   -- 261
      .jmp 336,   -- 262
      .assign "q" (.lit 0),   -- 263
      .load "t" (Ref.at "head" (.add (.mul (.var "tq") (.lit 4)) (.var "q"))),   -- 264
      .br (.eq (.var "t") (.sym "THREAD_NONE" 0)) 269,   -- 265
      .assign "q" (.add (.var "q") (.lit 1)),   -- 266
      .load "t" (Ref.at "head" (.add (.mul (.var "tq") (.lit 4)) (.var "q"))),   -- 267
      .jmp 265,   -- 268
      .load "n" (Ref.at "tnext" (.var "t")),   -- 269
      .load "pv" (Ref.at "tprev" (.var "t")),   -- 270
      .br (.eq (.var "pv") (.sym "THREAD_NONE" 0)) 274,   -- 271
      .store (Ref.at "head" (.add (.mul (.var "tq") (.lit 4)) (.var "q"))) (.var "n"),   -- 272
      .jmp 275,   -- 273
      .store (Ref.at "tnext" (.var "pv")) (.var "n"),   -- 274
      .br (.eq (.var "n") (.sym "THREAD_NONE" 0)) 278,   -- 275
      .store (Ref.at "tail" (.add (.mul (.var "tq") (.lit 4)) (.var "q"))) (.var "pv"),   -- 276
      .jmp 279,   -- 277
      .store (Ref.at "tprev" (.var "n")) (.var "pv"),   -- 278
      .xchg "_" (Ref.at "on" (.var "t")) (.sym "ADAPTIVE_NONE" 0),   -- 279
      .load "c" (Ref.at "cnt" (.var "tq")),   -- 280
      .store (Ref.at "cnt" (.var "tq")) (.sub (.var "c") (.lit 1)),   -- 281
      .br (.eq (.var "c") (.lit 1)) 287,   -- 282
      .store (Ref.at "lts" (.var "l")) (.sym "TURNSTILE_NONE" 0),   -- 283
      .store (Ref.at "sobj" (.var "tq")) (.sym "NULL" 0),   -- 284
      .assign "more" (.lit 0),   -- 285
      .jmp 335,   -- 286
      .load "m" (Ref.at "ts" (.var "t")),   -- 287
      .br (.eq (.var "m") (.var "tq")) 300,   -- 288
      .assign "wk" (.var "t"),   -- 289
      .load "t" (Ref.at "head" (.add (.mul (.var "tq") (.lit 4)) (.var "q"))),   -- 290
      .br (.eq (.var "t") (.sym "THREAD_NONE" 0)) 295,   -- 291
      .assign "q" (.add (.var "q") (.lit 1)),   -- 292
      .load "t" (Ref.at "head" (.add (.mul (.var "tq") (.lit 4)) (.var "q"))),   -- 293
      .jmp 291,   -- 294
      .load "m" (Ref.at "ts" (.var "t")),   -- 295
      .store (Ref.at "ts" (.var "wk")) (.var "m"),   -- 296
      .store (Ref.at "ts" (.var "t")) (.var "tq"),   -- 297
      .assign "t" (.var "wk"),   -- 298
      .jmp 300,   -- 299
      .assign "more" (.lit 1),   -- 300
      .assign "p" (.sym "NPRIO" 4),   -- 301
      .load "tq" (Ref.at "lts" (.var "l")),   -- 302
      .br (.eq (.var "tq") (.sym "TURNSTILE_NONE" 0)) 306,   -- 303
      .jmp 315,   -- 304
      .jmp 306,   -- 305
      .assign "q" (.lit 0),   -- 306
      .br (.lt (.var "q") (.var "p")) 315,   -- 307
      .load "h" (Ref.at "head" (.add (.mul (.var "tq") (.lit 4)) (.var "q"))),   -- 308
      .br (.ne (.var "h") (.sym "THREAD_NONE" 0)) 313,   -- 309
      .assign "p" (.var "q"),   -- 310
      .jmp 315,   -- 311
      .jmp 313,   -- 312
      .assign "q" (.add (.var "q") (.lit 1)),   -- 313
      .jmp 307,   -- 314
      .br (.lt (.var "p") (.sym "NPRIO" 4)) 335,   -- 315
      .load "i" (Ref.at "inh" (.var "ts")),   -- 316
      .br (.and (.ne (.var "i") (.sym "THREAD_NONE" 0)) (.ne (.var "i") (.var "t"))) 321,   -- 317
      .assign "ok" (.lit 0),   -- 318
      .jmp 334,   -- 319
      .jmp 321,   -- 320
      .br (.eq (.var "i") (.sym "THREAD_NONE" 0)) 326,   -- 321
      .fetchAdd "_" (Ref.at "lent" (.add (.mul (.var "t") (.lit 4)) (.var "p"))) (.lit 1),   -- 322
      .xchg "_" (Ref.at "tepri" (.var "ts")) (.var "p"),   -- 323
      .xchg "_" (Ref.at "inh" (.var "ts")) (.var "t"),   -- 324
      .jmp 332,   -- 325
      .load "e" (Ref.at "tepri" (.var "ts")),   -- 326
      .br (.lt (.var "p") (.var "e")) 332,   -- 327
      .fetchAdd "_" (Ref.at "lent" (.add (.mul (.var "t") (.lit 4)) (.var "p"))) (.lit 1),   -- 328
      .xchg "_" (Ref.at "tepri" (.var "ts")) (.var "p"),   -- 329
      .fetchAdd "_" (Ref.at "back" (.add (.mul (.var "t") (.lit 4)) (.var "e"))) (.lit 1),   -- 330
      .jmp 332,   -- 331
      .prim "lend_changed",   -- 332
      .assign "ok" (.lit 1),   -- 333
      .jmp 335,   -- 334
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 335
      .load "i" (Ref.at "inh" (.var "ts")),   -- 336
      .br (.ne (.var "i") (.sym "THREAD_NONE" 0)) 340,   -- 337
      .assign "more" (.lit 1),   -- 338
      .jmp 340,   -- 339
      .br (.eq (.var "more") (.lit 0)) 343,   -- 340
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 341
      .jmp 343,   -- 342
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 343
      .prim "preempt_enable",   -- 344
      .assign "top" (.var "nb"),   -- 345
      .jmp 350,   -- 346
      .load "self" (Ref.at "current" .cpu),   -- 347
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 2),   -- 348
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 349
      .jmp 5   -- 350
    ] := by
  decide

/-- The words the program stores plainly: the queue's, a thread's
turnstile and the CPU's record of the chain it blocks under. Each is
written inside a chain lock's section (the first exchange of a
thread's own `ts` apart). Every other write is a read-modify-write:
the lock's words, the record's, the counts, `on`, `ep`, `state`. -/
def plainWords : List String :=
  ["lts", "sobj", "tnext", "tprev", "head", "tail", "tpri", "cnt", "ts", "blk"]

set_option maxRecDepth 40000 in
theorem prog_storeKinds :
    prog.all (fun i => match i with
      | .store r _ => plainWords.contains r.name
      | _ => true) = true := by
  decide

end Concurrency.LendLock
