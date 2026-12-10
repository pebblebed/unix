-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lendlock2

/-!
# concurrency/gatelock2.lean

The lending lock with a gate word, its release changed so that
EVERY POP IS MADE WITH THE GATE IN HAND (Linear PEB-1144; decided by
the owner, 2026-12-04: "the release's second look retakes the gate
before any pop, and a release that loses the retake returns its loan
and walks the chain from the gate's thread, as an enroller does").
Written as a twin of concurrency/gatelock.lean (the first gate
lock, deleted at the switch) beside concurrency/lendlock2.lean.
THE KERNEL'S ADAPTIVE LOCK since the hand-off switch (owner's GO,
2026-12-09): concurrency/gatelock2_gen.lean prints
concurrency/gatelock2.c from this file's terms. Where this page
says "gatelock.lean's" it names that deleted lock (git history
before the switch).

A CHECKPOINT. This file states the program, its listing (`prog_eq`,
598 instructions), the words it stores plainly (`prog_storeKinds`)
and how the gate and the owner word are written (`prog_gateKinds`).
concurrency/adaptive_gate2.lean has that its acquire and release,
renamed apart, stand behind the adaptive lock's contract, with no
pinned statement changed. concurrency/gatelock2_sim.py runs the
listing; that is evidence, not proof. NO THEOREM of this program's
reachable states is here.

## Why the change

concurrency/gatelock.lean's release, when its first look finds the
flag clear, frees the gate and looks again; if the second look finds
the flag set it takes the chain lock and pops a sleeper WITHOUT the
gate. A sleeper that had lost is then woken to race for the gate and
can lose again, so nothing bounds a waiter's wait from its loss to
the hand of the gate (concurrency/gatelock_waiter.lean's head;
measured there, 14 to 20 of 1,520 wakes of lost sleepers on four
CPUs).

## What is changed, and nothing else

The acquire, the walk, the block and the test are gatelock.lean's,
instruction for instruction (stated again here so that this file
does not import that one). The release's own instructions are the
same. The wake is changed:

    wake      give back the loan, as before. THEN, if the gate is
              not in hand (`hg = 0`, the fast path freed it): one
              compare-and-swap of the gate from THREAD_NONE to this
              thread. Won: `hg = 1`.
              With the gate: gatelock.lean's wake from its read of
              the turnstile on. Pop the best sleeper, lend to it if
              sleepers remain, write it into the gate if it has
              lost, else free the gate; wake it. With no sleeper,
              free the gate.
              Without the gate (the retake was lost): pop NOBODY.
              If the lock has a turnstile, `lend_walk(l, NPRIO)`;
              and `more = 1`, so the flag stays set.

So a pop is reached only with the gate in hand, and the thread that
holds the gate when a sleeper is left on the queue finds the flag
set at its own release, keeps the gate and pops with it.

## Where the losing release's walk starts

The owner's sentence says "from the gate's thread". The walk is the
enroller's, the same term: it starts at the LOCK, and its first
read, under that lock's chain, is the gate word. So the first thread
it lends to is THE GATE'S THREAD WHEN THE WALK READS THE GATE. That
need not be the thread that beat the retake: that thread may have
read the flag clear before the sleeper enrolled, and frees the gate
before the walk's read. The walk then lends to the next holder, or
to the thread the lock's record names, or to nobody and returns;
and the thread that freed the gate is at its own second look with
the flag set, so it comes to the chain itself. By reading and on the
simulator; no theorem here.

Why the walk at all: the losing release has given its loan back,
and the thread at the gate took it by a compare-and-swap, with no
chain lock and no loan. Without the walk the lock has sleepers and
lends to nobody until that thread's release (gatelock2_sim.py, the
mutant `nowalk` on the schedule `lostretake`).

Why the gate is tested before the turnstile is read: the queue's
proofs see every state as a state of concurrency/turnstile2.lean's
program, whose wake has no way out of its non-empty branch but a
pop. The losing release never enters that wake; it reads the
turnstile word into `tw`, a local of its own.

## The two dead tests

The pop's side of the wake still tests `hg` twice (before the free
of the gate on no turnstile, and before the hand-off). Both are
DEAD: that side is entered only with `hg` not 0. They are kept so
that the pop's instructions are gatelock.lean's, moved, and the
family's proofs port by a map of pcs. Not proved dead here.

## Sizes

598 instructions: the acquire 244, as before; the release 286
(gatelock.lean: 131), the walk being written out a second time
inside it. In emitted C that would be one more call of a function
that exists. Nothing is added to the uncontended acquire and
release. An earlier scratch of this change was recorded as 596
instructions (release 284); that listing is lost and the difference
of two is not explained.

Names new against gatelock.lean: the local `tw`.

Assumed, as lendlock2.lean and gatelock.lean assume: sequential
consistency in the simulator's runs.
-/

set_option warningAsError true

namespace Concurrency.GateLock2
open Model Concurrency.LendLock2

def gateOf (l : Expr) : Ref := Ref.at "gate" l
/-- A thread's "has lost": written by the thread before it enrols,
read by the releaser that pops it, both under the lock's chain. -/
def lostOf (t : Expr) : Ref := Ref.at "lost" t
/-- How often a thread that has not lost may find the gate's holder
RUNNING and try again before it enrols. 1000 since the hand-off
switch's gate (2026-12-10): at 3 a contended acquire spun out at
once, slept as a thread that has lost and was handed the gate
asleep, a convoy of wakes; the boot's mount selftest took 10 to
21 s under TCG against 2.7 to 4.3 s for the lending lock, and at
1000 2.7 to 3.3 s (100000: the same). No proof names the value. -/
def SPIN_MAX : Nat := 1000
def cSPIN : Expr := .sym "ADAPTIVE_SPIN_MAX" SPIN_MAX

/-! ## The walk and the block (the holder read from the gate) -/

/-- `lend_walk(l, p)`: lendlock2.lean's `walk`, its first read the
gate. -/
def walk : Stmt := .block (seqs [
  .assign "x" (.var "l"),
  .assign "ch" (.lit 0),
  .«while» .tt (seqs [
    .load "o" (gateOf (.var "x")),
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
    chainAsleep,
    .ite (.eq (.var "ch") (.lit 0)) .ret .skip,
    chainAcquire "ch",
    .load "ml" (onOf (.var "o")),
    .load "e1" (epOf (.var "o")),
    .ite (.or (.ne (.var "e1") (.var "e0")) (.ne (.var "ml") (.var "l2")))
      (.seq (chainRelease "ch") .ret) .skip,
    .load "q" (tpriOf (.var "o")),
    .ite (.lt (.var "p") (.var "q")) .skip (.seq (chainRelease "ch") .ret),
    .call "turnstile_change_pri(l2, o, p)" (changePriBody "l2" "o"),
    .assign "x" (.var "l2")])])

/-- `turnstile_block(l, b)`: lendlock2.lean's `block` with this walk. -/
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

/-! ## The wake -/

/-- `more = turnstile_wakeone(l, hg)`: chain lock of `l` held; `hg`
says whether the caller still has the gate (in the C a parameter,
the release's local passed in; the release reads only `more` after
the call). The loan is given back
first. A caller without the gate then tries to take it back, by one
compare-and-swap from THREAD_NONE to itself. With the gate: the pop
of concurrency/gatelock.lean's wake, and the gate's hand-off after
it. Without: no pop; if the lock has a turnstile the caller walks
the chain from the lock, as an enroller does, and the flag stays
set (`more = 1`). `tw` is the losing caller's own read of the
turnstile word, so that it writes none of the pop's locals.

The two tests of `hg` on the pop's side are DEAD: that side is
entered only with `hg` not 0. They are kept so that the pop's
instructions are the landed listing's, moved. -/
def wakeone : Stmt := .block (seqs [
  .load "self" (curOf .cpu),
  .assign "ts" (.var "l"),
  .assign "t" (.var "self"),
  .call "lend_return(ts, t)" Concurrency.Lend.giveBack,
  .ite (.eq (.var "hg") (.lit 0))
    (seqs [.cas "gt" (gateOf (.var "l")) cNONE (.var "self"),
           .ite (.eq (.var "gt") cNONE) (.assign "hg" (.lit 1)) .skip])
    .skip,
  .ite (.eq (.var "hg") (.lit 0))
    (seqs [.load "tw" (ltsOf (.var "l")),
           .assign "more" (.lit 1),
           .ite (.eq (.var "tw") cTSNONE) .skip
             (seqs [.assign "p" (.sym "NPRIO" NPRIO),
                    .call "lend_walk(l, p)" walk])])
    (seqs [
      .load "tq" (ltsOf (.var "l")),
      .ite (.eq (.var "tq") cTSNONE)
        (seqs [.assign "more" (.lit 0),
               .ite (.ne (.var "hg") (.lit 0)) (.xchg "_" (gateOf (.var "l")) cNONE) .skip])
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
          .ite (.ne (.var "hg") (.lit 0))
            (seqs [.load "ro" (lostOf (.var "t")),
                   .ite (.ne (.var "ro") (.lit 0))
                     (.xchg "_" (gateOf (.var "l")) (.var "t"))
                     (.xchg "_" (gateOf (.var "l")) cNONE)])
            .skip,
          .call "sched_wake(t)" schedWake])]),
  .load "i" (Concurrency.Lend.inhOf (.var "ts")),
  .ite (.ne (.var "i") cNONE) (.assign "more" (.lit 1)) .skip])

/-! ## The lock -/

/-- The gate is this thread's: taken, or handed. -/
def mine (x : String) : Cond := .or (.eq (.var x) cNONE) (.eq (.var x) (.var "self"))

/-- `adaptive_acquire(l)` with the block's body `blk`: the gate, then
the owner word. -/
def acquireWith (blk : Stmt) : Stmt :=
  .block (seqs [
    .assign "me" .cpu,
    .load "self" (curOf (.var "me")),
    .assign "lo" (.lit 0),
    .assign "sp" (.lit 0),
    .«while» .tt (seqs [
      .assign "go" (.lit 0),
      .«while» (.eq (.var "go") (.lit 0)) (seqs [
        .cas "gt" (gateOf (.var "l")) cNONE (.var "self"),
        .ite (mine "gt")
          (.assign "go" (.lit 1))
          (seqs [
            .load "st" (stateOf (.var "gt")),
            .ite (.and (.eq (.var "st") cRUNNING)
                   (.and (.eq (.var "lo") (.lit 0)) (.lt (.var "sp") cSPIN)))
              (.seq (.prim "pause") (.assign "sp" (.add (.var "sp") (.lit 1))))
              (seqs [
                .ite (.lt (.var "sp") cSPIN) .skip (.assign "lo" (.lit 1)),
                chainEnrol "b" "l",
                chainAcquire "b",
                .xchg "_" (waitersOf (.var "l")) (.lit 1),
                .cas "gt" (gateOf (.var "l")) cNONE (.var "self"),
                .ite (mine "gt")
                  (.seq (chainRelease "b") (.assign "go" (.lit 1)))
                  (seqs [.store (lostOf (.var "self")) (.var "lo"),
                         .call "turnstile_block(l, b)" blk,
                         .assign "lo" (.lit 1)])])])]),
      .cas "old" (ownerOf (.var "l")) cNONE (.var "self"),
      .ite (.eq (.var "old") cNONE) .ret .skip])])

/-- `adaptive_release(l)` with the wake's body `wk`: the owner word's
exchange first; then the gate, freed here if the flag is clear at
the first look, else by the wake under the chain lock. -/
def releaseWith (wk : Stmt) : Stmt :=
  .block (seqs [
    .xchg "_" (ownerOf (.var "l")) cNONE,
    .assign "hg" (.lit 1),
    .load "w" (waitersOf (.var "l")),
    .ite (.eq (.var "w") (.lit 0))
      (seqs [.xchg "_" (gateOf (.var "l")) cNONE,
             .assign "hg" (.lit 0),
             .load "w" (waitersOf (.var "l")),
             .ite (.eq (.var "w") (.lit 0)) .ret .skip])
      .skip,
    chainEnrol "b" "l",
    chainAcquire "b",
    .call "more = turnstile_wakeone(l, hg)" wk,
    .ite (.eq (.var "more") (.lit 0)) (.xchg "_" (waitersOf (.var "l")) (.lit 0)) .skip,
    chainRelease "b"])

def acquire : Stmt := acquireWith block
def release : Stmt := releaseWith wakeone

/-- What every CPU runs, forever: lendlock2.lean's `test` with this
acquire and this release. -/
def test : Stmt :=
  .seq initCpu
    (.«while» .tt (seqs [
      .choose "op" (.lit 5),
      .ite (.eq (.var "op") (.lit 0))
        (seqs [.choose "l" (.lit NLOCKS),
               .assign "l" (.add (.var "l") (.lit 1)),
               .fetchAdd "u" (getsOf (.var "l")) (.lit 2),
               .ite (.eq (.mod (.var "u") (.lit 2)) (.lit 0))
                 (seqs [.load "kc" (clsOf (.var "l")),
                        .assign "nc" chainE,
                        .ite (.lt (.var "tc") (.var "nc"))
                          (seqs [acquire,
                                 .xchg "_" (belowOf (.var "l")) (.var "top"),
                                 .assign "top" (.var "l"),
                                 .assign "tc" (.var "nc")])
                          (.fetchAdd "_" (putsOf (.var "l")) (.lit 2))])
                 .skip])
        (.ite (.eq (.var "op") (.lit 1))
          (.ite (.eq (.var "top") (.lit 0)) .skip
            (seqs [.assign "l" (.var "top"),
                   .load "nb" (belowOf (.var "l")),
                   release,
                   .fetchAdd "_" (putsOf (.var "l")) (.lit 2),
                   .assign "top" (.var "nb"),
                   .ite (.eq (.var "nb") (.lit 0))
                     (.assign "tc" (.lit 0))
                     (.seq (.load "kc" (clsOf (.var "nb"))) (.assign "tc" chainE))]))
          (.ite (.eq (.var "op") (.lit 2))
            (seqs [.load "self" (curOf .cpu),
                   .xchg "_" (stateOf (.var "self")) (.lit RUNNABLE),
                   .xchg "_" (stateOf (.var "self")) (.lit RUNNING)])
            (.ite (.eq (.var "op") (.lit 3)) recycle retire)))]))
def prog : List Instr := compile test 0

set_option maxRecDepth 60000 in
theorem prog_length : prog.length = 598 := by decide

set_option maxRecDepth 60000 in
theorem prog_eq : prog =
    [
      .xchg "_" (Ref.at "current" .cpu) (.add .cpu (.lit 1)),   -- 0
      .xchg "_" (Ref.at "state" (.add .cpu (.lit 1))) (.lit 1),   -- 1
      .xchg "_" (Ref.at "ts" (.add .cpu (.lit 1))) (.add .cpu (.lit 1)),   -- 2
      .choose "p" (.lit 4),   -- 3
      .xchg "_" (Ref.at "base" (.add .cpu (.lit 1))) (.var "p"),   -- 4
      .br .tt 598,   -- 5
      .choose "op" (.lit 5),   -- 6
      .br (.eq (.var "op") (.lit 0)) 266,   -- 7
      .choose "l" (.lit 3),   -- 8
      .assign "l" (.add (.var "l") (.lit 1)),   -- 9
      .fetchAdd "u" (Ref.at "gets" (.var "l")) (.lit 2),   -- 10
      .br (.eq (.mod (.var "u") (.lit 2)) (.lit 0)) 265,   -- 11
      .load "kc" (Ref.at "cls" (.var "l")),   -- 12
      .assign "nc" (.add (.var "kc") (.lit 1)),   -- 13
      .br (.lt (.var "tc") (.var "nc")) 263,   -- 14
      .assign "me" .cpu,   -- 15
      .load "self" (Ref.at "current" (.var "me")),   -- 16
      .assign "lo" (.lit 0),   -- 17
      .assign "sp" (.lit 0),   -- 18
      .br .tt 259,   -- 19
      .assign "go" (.lit 0),   -- 20
      .br (.eq (.var "go") (.lit 0)) 254,   -- 21
      .cas "gt" (Ref.at "gate" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 22
      .br (.or (.eq (.var "gt") (.sym "THREAD_NONE" 0)) (.eq (.var "gt") (.var "self"))) 26,   -- 23
      .assign "go" (.lit 1),   -- 24
      .jmp 253,   -- 25
      .load "st" (Ref.at "state" (.var "gt")),   -- 26
      .br (.and (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) (.and (.eq (.var "lo") (.lit 0)) (.lt (.var "sp") (.sym "ADAPTIVE_SPIN_MAX" 1000)))) 31,   -- 27
      .prim "pause",   -- 28
      .assign "sp" (.add (.var "sp") (.lit 1)),   -- 29
      .jmp 253,   -- 30
      .br (.lt (.var "sp") (.sym "ADAPTIVE_SPIN_MAX" 1000)) 33,   -- 31
      .jmp 34,   -- 32
      .assign "lo" (.lit 1),   -- 33
      .load "cs" (Ref.at "current" .cpu),   -- 34
      .fetchAdd "_" (Ref.at "ep" (.var "cs")) (.lit 1),   -- 35
      .load "kc" (Ref.at "cls" (.var "l")),   -- 36
      .store (Ref.at "tchain" (.var "cs")) (.add (.var "kc") (.lit 1)),   -- 37
      .assign "oc" (.add (.var "kc") (.lit 1)),   -- 38
      .assign "b" (.add (.var "kc") (.lit 1)),   -- 39
      .prim "preempt_disable",   -- 40
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 41
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 42
      .br (.ne (.var "sv") (.var "tk")) 47,   -- 43
      .prim "pause",   -- 44
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 45
      .jmp 43,   -- 46
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 47
      .cas "gt" (Ref.at "gate" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 48
      .br (.or (.eq (.var "gt") (.sym "THREAD_NONE" 0)) (.eq (.var "gt") (.var "self"))) 54,   -- 49
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 50
      .prim "preempt_enable",   -- 51
      .assign "go" (.lit 1),   -- 52
      .jmp 253,   -- 53
      .store (Ref.at "lost" (.var "self")) (.var "lo"),   -- 54
      .load "self" (Ref.at "current" .cpu),   -- 55
      .xchg "_" (Ref.at "on" (.var "self")) (.var "l"),   -- 56
      .fetchAdd "_" (Ref.at "ep" (.var "self")) (.lit 1),   -- 57
      .assign "ts" (.var "l"),   -- 58
      .assign "t" (.var "self"),   -- 59
      .load "i" (Ref.at "inh" (.var "ts")),   -- 60
      .br (.ne (.var "i") (.var "t")) 64,   -- 61
      .jmp 68,   -- 62
      .jmp 64,   -- 63
      .load "e" (Ref.at "tepri" (.var "ts")),   -- 64
      .xchg "_" (Ref.at "inh" (.var "ts")) (.sym "THREAD_NONE" 0),   -- 65
      .fetchAdd "_" (Ref.at "back" (.add (.mul (.var "t") (.lit 4)) (.var "e"))) (.lit 1),   -- 66
      .prim "lend_changed",   -- 67
      .load "b" (Ref.at "base" (.var "self")),   -- 68
      .assign "q" (.lit 0),   -- 69
      .br (.lt (.var "q") (.var "b")) 79,   -- 70
      .load "bk" (Ref.at "back" (.add (.mul (.var "t") (.lit 4)) (.var "q"))),   -- 71
      .load "ln" (Ref.at "lent" (.add (.mul (.var "t") (.lit 4)) (.var "q"))),   -- 72
      .br (.ne (.var "bk") (.var "ln")) 77,   -- 73
      .assign "r" (.var "q"),   -- 74
      .jmp 80,   -- 75
      .jmp 77,   -- 76
      .assign "q" (.add (.var "q") (.lit 1)),   -- 77
      .jmp 70,   -- 78
      .assign "r" (.var "b"),   -- 79
      .assign "p" (.var "r"),   -- 80
      .load "tq" (Ref.at "lts" (.var "l")),   -- 81
      .br (.eq (.var "tq") (.sym "TURNSTILE_NONE" 0)) 87,   -- 82
      .load "tq" (Ref.at "ts" (.var "self")),   -- 83
      .store (Ref.at "lts" (.var "l")) (.var "tq"),   -- 84
      .store (Ref.at "sobj" (.var "tq")) (.var "l"),   -- 85
      .jmp 87,   -- 86
      .store (Ref.at "tnext" (.var "self")) (.sym "THREAD_NONE" 0),   -- 87
      .load "tl" (Ref.at "tail" (.add (.mul (.var "tq") (.lit 4)) (.var "p"))),   -- 88
      .store (Ref.at "tprev" (.var "self")) (.var "tl"),   -- 89
      .br (.eq (.var "tl") (.sym "THREAD_NONE" 0)) 93,   -- 90
      .store (Ref.at "head" (.add (.mul (.var "tq") (.lit 4)) (.var "p"))) (.var "self"),   -- 91
      .jmp 94,   -- 92
      .store (Ref.at "tnext" (.var "tl")) (.var "self"),   -- 93
      .store (Ref.at "tail" (.add (.mul (.var "tq") (.lit 4)) (.var "p"))) (.var "self"),   -- 94
      .store (Ref.at "tpri" (.var "self")) (.var "p"),   -- 95
      .load "c" (Ref.at "cnt" (.var "tq")),   -- 96
      .store (Ref.at "cnt" (.var "tq")) (.add (.var "c") (.lit 1)),   -- 97
      .prim "turnstile_count",   -- 98
      .assign "x" (.var "l"),   -- 99
      .assign "ch" (.lit 0),   -- 100
      .br .tt 241,   -- 101
      .load "o" (Ref.at "gate" (.var "x")),   -- 102
      .br (.eq (.var "o") (.sym "THREAD_NONE" 0)) 106,   -- 103
      .load "o" (Ref.at "inh" (.var "x")),   -- 104
      .jmp 106,   -- 105
      .br (.eq (.var "o") (.sym "THREAD_NONE" 0)) 113,   -- 106
      .br (.ne (.var "ch") (.lit 0)) 111,   -- 107
      .fetchAdd "_" (Ref.at "lk_owner" (.var "ch")) (.lit 1),   -- 108
      .prim "preempt_enable",   -- 109
      .jmp 111,   -- 110
      .jmp 241,   -- 111
      .jmp 113,   -- 112
      .load "tq" (Ref.at "lts" (.var "x")),   -- 113
      .br (.eq (.var "tq") (.sym "TURNSTILE_NONE" 0)) 117,   -- 114
      .jmp 126,   -- 115
      .jmp 117,   -- 116
      .assign "q" (.lit 0),   -- 117
      .br (.lt (.var "q") (.var "p")) 126,   -- 118
      .load "h" (Ref.at "head" (.add (.mul (.var "tq") (.lit 4)) (.var "q"))),   -- 119
      .br (.ne (.var "h") (.sym "THREAD_NONE" 0)) 124,   -- 120
      .assign "p" (.var "q"),   -- 121
      .jmp 126,   -- 122
      .jmp 124,   -- 123
      .assign "q" (.add (.var "q") (.lit 1)),   -- 124
      .jmp 118,   -- 125
      .assign "ts" (.var "x"),   -- 126
      .assign "t" (.var "o"),   -- 127
      .load "i" (Ref.at "inh" (.var "ts")),   -- 128
      .br (.and (.ne (.var "i") (.sym "THREAD_NONE" 0)) (.ne (.var "i") (.var "t"))) 133,   -- 129
      .assign "ok" (.lit 0),   -- 130
      .jmp 146,   -- 131
      .jmp 133,   -- 132
      .br (.eq (.var "i") (.sym "THREAD_NONE" 0)) 138,   -- 133
      .fetchAdd "_" (Ref.at "lent" (.add (.mul (.var "t") (.lit 4)) (.var "p"))) (.lit 1),   -- 134
      .xchg "_" (Ref.at "tepri" (.var "ts")) (.var "p"),   -- 135
      .xchg "_" (Ref.at "inh" (.var "ts")) (.var "t"),   -- 136
      .jmp 144,   -- 137
      .load "e" (Ref.at "tepri" (.var "ts")),   -- 138
      .br (.lt (.var "p") (.var "e")) 144,   -- 139
      .fetchAdd "_" (Ref.at "lent" (.add (.mul (.var "t") (.lit 4)) (.var "p"))) (.lit 1),   -- 140
      .xchg "_" (Ref.at "tepri" (.var "ts")) (.var "p"),   -- 141
      .fetchAdd "_" (Ref.at "back" (.add (.mul (.var "t") (.lit 4)) (.var "e"))) (.lit 1),   -- 142
      .jmp 144,   -- 143
      .prim "lend_changed",   -- 144
      .assign "ok" (.lit 1),   -- 145
      .br (.eq (.var "ok") (.lit 0)) 176,   -- 146
      .load "i" (Ref.at "inh" (.var "ts")),   -- 147
      .br (.eq (.var "i") (.sym "THREAD_NONE" 0)) 151,   -- 148
      .jmp 156,   -- 149
      .jmp 151,   -- 150
      .load "e" (Ref.at "tepri" (.var "ts")),   -- 151
      .xchg "_" (Ref.at "inh" (.var "ts")) (.sym "THREAD_NONE" 0),   -- 152
      .fetchAdd "_" (Ref.at "back" (.add (.mul (.var "i") (.lit 4)) (.var "e"))) (.lit 1),   -- 153
      .assign "t" (.var "i"),   -- 154
      .prim "lend_changed",   -- 155
      .assign "t" (.var "o"),   -- 156
      .load "i" (Ref.at "inh" (.var "ts")),   -- 157
      .br (.and (.ne (.var "i") (.sym "THREAD_NONE" 0)) (.ne (.var "i") (.var "t"))) 162,   -- 158
      .assign "ok" (.lit 0),   -- 159
      .jmp 175,   -- 160
      .jmp 162,   -- 161
      .br (.eq (.var "i") (.sym "THREAD_NONE" 0)) 167,   -- 162
      .fetchAdd "_" (Ref.at "lent" (.add (.mul (.var "t") (.lit 4)) (.var "p"))) (.lit 1),   -- 163
      .xchg "_" (Ref.at "tepri" (.var "ts")) (.var "p"),   -- 164
      .xchg "_" (Ref.at "inh" (.var "ts")) (.var "t"),   -- 165
      .jmp 173,   -- 166
      .load "e" (Ref.at "tepri" (.var "ts")),   -- 167
      .br (.lt (.var "p") (.var "e")) 173,   -- 168
      .fetchAdd "_" (Ref.at "lent" (.add (.mul (.var "t") (.lit 4)) (.var "p"))) (.lit 1),   -- 169
      .xchg "_" (Ref.at "tepri" (.var "ts")) (.var "p"),   -- 170
      .fetchAdd "_" (Ref.at "back" (.add (.mul (.var "t") (.lit 4)) (.var "e"))) (.lit 1),   -- 171
      .jmp 173,   -- 172
      .prim "lend_changed",   -- 173
      .assign "ok" (.lit 1),   -- 174
      .jmp 176,   -- 175
      .load "e0" (Ref.at "ep" (.var "o")),   -- 176
      .load "l2" (Ref.at "on" (.var "o")),   -- 177
      .br (.ne (.var "ch") (.lit 0)) 182,   -- 178
      .fetchAdd "_" (Ref.at "lk_owner" (.var "ch")) (.lit 1),   -- 179
      .prim "preempt_enable",   -- 180
      .jmp 182,   -- 181
      .br (.eq (.var "l2") (.sym "ADAPTIVE_NONE" 0)) 185,   -- 182
      .jmp 241,   -- 183
      .jmp 185,   -- 184
      .load "sc" (Ref.at "tchain" (.var "o")),   -- 185
      .load "kc" (Ref.at "cls" (.var "l")),   -- 186
      .assign "mc" (.add (.var "kc") (.lit 1)),   -- 187
      .br (.and (.lt (.var "mc") (.var "sc")) (.lt (.var "sc") (.sym "ADAPTIVE_CHAIN_END" 4))) 191,   -- 188
      .assign "ch" (.var "sc"),   -- 189
      .jmp 192,   -- 190
      .assign "ch" (.lit 0),   -- 191
      .br (.eq (.var "ch") (.lit 0)) 195,   -- 192
      .jmp 241,   -- 193
      .jmp 195,   -- 194
      .prim "preempt_disable",   -- 195
      .fetchAdd "tk" (Ref.at "lk_next" (.var "ch")) (.lit 1),   -- 196
      .load "sv" (Ref.at "lk_owner" (.var "ch")),   -- 197
      .br (.ne (.var "sv") (.var "tk")) 202,   -- 198
      .prim "pause",   -- 199
      .load "sv" (Ref.at "lk_owner" (.var "ch")),   -- 200
      .jmp 198,   -- 201
      .load "ml" (Ref.at "on" (.var "o")),   -- 202
      .load "e1" (Ref.at "ep" (.var "o")),   -- 203
      .br (.or (.ne (.var "e1") (.var "e0")) (.ne (.var "ml") (.var "l2"))) 209,   -- 204
      .fetchAdd "_" (Ref.at "lk_owner" (.var "ch")) (.lit 1),   -- 205
      .prim "preempt_enable",   -- 206
      .jmp 241,   -- 207
      .jmp 209,   -- 208
      .load "q" (Ref.at "tpri" (.var "o")),   -- 209
      .br (.lt (.var "p") (.var "q")) 212,   -- 210
      .jmp 215,   -- 211
      .fetchAdd "_" (Ref.at "lk_owner" (.var "ch")) (.lit 1),   -- 212
      .prim "preempt_enable",   -- 213
      .jmp 241,   -- 214
      .load "tq" (Ref.at "lts" (.var "l2")),   -- 215
      .load "q" (Ref.at "tpri" (.var "o")),   -- 216
      .br (.eq (.var "q") (.var "p")) 220,   -- 217
      .jmp 239,   -- 218
      .jmp 220,   -- 219
      .load "n" (Ref.at "tnext" (.var "o")),   -- 220
      .load "pv" (Ref.at "tprev" (.var "o")),   -- 221
      .br (.eq (.var "pv") (.sym "THREAD_NONE" 0)) 225,   -- 222
      .store (Ref.at "head" (.add (.mul (.var "tq") (.lit 4)) (.var "q"))) (.var "n"),   -- 223
      .jmp 226,   -- 224
      .store (Ref.at "tnext" (.var "pv")) (.var "n"),   -- 225
      .br (.eq (.var "n") (.sym "THREAD_NONE" 0)) 229,   -- 226
      .store (Ref.at "tail" (.add (.mul (.var "tq") (.lit 4)) (.var "q"))) (.var "pv"),   -- 227
      .jmp 230,   -- 228
      .store (Ref.at "tprev" (.var "n")) (.var "pv"),   -- 229
      .store (Ref.at "tnext" (.var "o")) (.sym "THREAD_NONE" 0),   -- 230
      .load "tl" (Ref.at "tail" (.add (.mul (.var "tq") (.lit 4)) (.var "p"))),   -- 231
      .store (Ref.at "tprev" (.var "o")) (.var "tl"),   -- 232
      .br (.eq (.var "tl") (.sym "THREAD_NONE" 0)) 236,   -- 233
      .store (Ref.at "head" (.add (.mul (.var "tq") (.lit 4)) (.var "p"))) (.var "o"),   -- 234
      .jmp 237,   -- 235
      .store (Ref.at "tnext" (.var "tl")) (.var "o"),   -- 236
      .store (Ref.at "tail" (.add (.mul (.var "tq") (.lit 4)) (.var "p"))) (.var "o"),   -- 237
      .store (Ref.at "tpri" (.var "o")) (.var "p"),   -- 238
      .assign "x" (.var "l2"),   -- 239
      .jmp 101,   -- 240
      .load "kc" (Ref.at "cls" (.var "l")),   -- 241
      .assign "ch" (.add (.var "kc") (.lit 1)),   -- 242
      .store (Ref.at "blk" .cpu) (.var "ch"),   -- 243
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 244
      .fetchAdd "_" (Ref.at "lk_owner" (.var "ch")) (.lit 1),   -- 245
      .load "st2" (Ref.at "state" (.var "self")),   -- 246
      .br (.eq (.var "st2") (.lit 0)) 251,   -- 247
      .prim "pause",   -- 248
      .load "st2" (Ref.at "state" (.var "self")),   -- 249
      .jmp 247,   -- 250
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 251
      .assign "lo" (.lit 1),   -- 252
      .jmp 21,   -- 253
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 254
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 258,   -- 255
      .jmp 259,   -- 256
      .jmp 258,   -- 257
      .jmp 19,   -- 258
      .xchg "_" (Ref.at "below" (.var "l")) (.var "top"),   -- 259
      .assign "top" (.var "l"),   -- 260
      .assign "tc" (.var "nc"),   -- 261
      .jmp 264,   -- 262
      .fetchAdd "_" (Ref.at "puts" (.var "l")) (.lit 2),   -- 263
      .jmp 265,   -- 264
      .jmp 597,   -- 265
      .br (.eq (.var "op") (.lit 1)) 565,   -- 266
      .br (.eq (.var "top") (.lit 0)) 269,   -- 267
      .jmp 564,   -- 268
      .assign "l" (.var "top"),   -- 269
      .load "nb" (Ref.at "below" (.var "l")),   -- 270
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 271
      .assign "hg" (.lit 1),   -- 272
      .load "w" (Ref.at "waiters" (.var "l")),   -- 273
      .br (.eq (.var "w") (.lit 0)) 282,   -- 274
      .xchg "_" (Ref.at "gate" (.var "l")) (.sym "THREAD_NONE" 0),   -- 275
      .assign "hg" (.lit 0),   -- 276
      .load "w" (Ref.at "waiters" (.var "l")),   -- 277
      .br (.eq (.var "w") (.lit 0)) 281,   -- 278
      .jmp 557,   -- 279
      .jmp 281,   -- 280
      .jmp 282,   -- 281
      .load "cs" (Ref.at "current" .cpu),   -- 282
      .fetchAdd "_" (Ref.at "ep" (.var "cs")) (.lit 1),   -- 283
      .load "kc" (Ref.at "cls" (.var "l")),   -- 284
      .store (Ref.at "tchain" (.var "cs")) (.add (.var "kc") (.lit 1)),   -- 285
      .assign "oc" (.add (.var "kc") (.lit 1)),   -- 286
      .assign "b" (.add (.var "kc") (.lit 1)),   -- 287
      .prim "preempt_disable",   -- 288
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 289
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 290
      .br (.ne (.var "sv") (.var "tk")) 295,   -- 291
      .prim "pause",   -- 292
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 293
      .jmp 291,   -- 294
      .load "self" (Ref.at "current" .cpu),   -- 295
      .assign "ts" (.var "l"),   -- 296
      .assign "t" (.var "self"),   -- 297
      .load "i" (Ref.at "inh" (.var "ts")),   -- 298
      .br (.ne (.var "i") (.var "t")) 302,   -- 299
      .jmp 306,   -- 300
      .jmp 302,   -- 301
      .load "e" (Ref.at "tepri" (.var "ts")),   -- 302
      .xchg "_" (Ref.at "inh" (.var "ts")) (.sym "THREAD_NONE" 0),   -- 303
      .fetchAdd "_" (Ref.at "back" (.add (.mul (.var "t") (.lit 4)) (.var "e"))) (.lit 1),   -- 304
      .prim "lend_changed",   -- 305
      .br (.eq (.var "hg") (.lit 0)) 312,   -- 306
      .cas "gt" (Ref.at "gate" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 307
      .br (.eq (.var "gt") (.sym "THREAD_NONE" 0)) 311,   -- 308
      .assign "hg" (.lit 1),   -- 309
      .jmp 311,   -- 310
      .jmp 312,   -- 311
      .br (.eq (.var "hg") (.lit 0)) 461,   -- 312
      .load "tw" (Ref.at "lts" (.var "l")),   -- 313
      .assign "more" (.lit 1),   -- 314
      .br (.eq (.var "tw") (.sym "TURNSTILE_NONE" 0)) 317,   -- 315
      .jmp 460,   -- 316
      .assign "p" (.sym "NPRIO" 4),   -- 317
      .assign "x" (.var "l"),   -- 318
      .assign "ch" (.lit 0),   -- 319
      .br .tt 460,   -- 320
      .load "o" (Ref.at "gate" (.var "x")),   -- 321
      .br (.eq (.var "o") (.sym "THREAD_NONE" 0)) 325,   -- 322
      .load "o" (Ref.at "inh" (.var "x")),   -- 323
      .jmp 325,   -- 324
      .br (.eq (.var "o") (.sym "THREAD_NONE" 0)) 332,   -- 325
      .br (.ne (.var "ch") (.lit 0)) 330,   -- 326
      .fetchAdd "_" (Ref.at "lk_owner" (.var "ch")) (.lit 1),   -- 327
      .prim "preempt_enable",   -- 328
      .jmp 330,   -- 329
      .jmp 460,   -- 330
      .jmp 332,   -- 331
      .load "tq" (Ref.at "lts" (.var "x")),   -- 332
      .br (.eq (.var "tq") (.sym "TURNSTILE_NONE" 0)) 336,   -- 333
      .jmp 345,   -- 334
      .jmp 336,   -- 335
      .assign "q" (.lit 0),   -- 336
      .br (.lt (.var "q") (.var "p")) 345,   -- 337
      .load "h" (Ref.at "head" (.add (.mul (.var "tq") (.lit 4)) (.var "q"))),   -- 338
      .br (.ne (.var "h") (.sym "THREAD_NONE" 0)) 343,   -- 339
      .assign "p" (.var "q"),   -- 340
      .jmp 345,   -- 341
      .jmp 343,   -- 342
      .assign "q" (.add (.var "q") (.lit 1)),   -- 343
      .jmp 337,   -- 344
      .assign "ts" (.var "x"),   -- 345
      .assign "t" (.var "o"),   -- 346
      .load "i" (Ref.at "inh" (.var "ts")),   -- 347
      .br (.and (.ne (.var "i") (.sym "THREAD_NONE" 0)) (.ne (.var "i") (.var "t"))) 352,   -- 348
      .assign "ok" (.lit 0),   -- 349
      .jmp 365,   -- 350
      .jmp 352,   -- 351
      .br (.eq (.var "i") (.sym "THREAD_NONE" 0)) 357,   -- 352
      .fetchAdd "_" (Ref.at "lent" (.add (.mul (.var "t") (.lit 4)) (.var "p"))) (.lit 1),   -- 353
      .xchg "_" (Ref.at "tepri" (.var "ts")) (.var "p"),   -- 354
      .xchg "_" (Ref.at "inh" (.var "ts")) (.var "t"),   -- 355
      .jmp 363,   -- 356
      .load "e" (Ref.at "tepri" (.var "ts")),   -- 357
      .br (.lt (.var "p") (.var "e")) 363,   -- 358
      .fetchAdd "_" (Ref.at "lent" (.add (.mul (.var "t") (.lit 4)) (.var "p"))) (.lit 1),   -- 359
      .xchg "_" (Ref.at "tepri" (.var "ts")) (.var "p"),   -- 360
      .fetchAdd "_" (Ref.at "back" (.add (.mul (.var "t") (.lit 4)) (.var "e"))) (.lit 1),   -- 361
      .jmp 363,   -- 362
      .prim "lend_changed",   -- 363
      .assign "ok" (.lit 1),   -- 364
      .br (.eq (.var "ok") (.lit 0)) 395,   -- 365
      .load "i" (Ref.at "inh" (.var "ts")),   -- 366
      .br (.eq (.var "i") (.sym "THREAD_NONE" 0)) 370,   -- 367
      .jmp 375,   -- 368
      .jmp 370,   -- 369
      .load "e" (Ref.at "tepri" (.var "ts")),   -- 370
      .xchg "_" (Ref.at "inh" (.var "ts")) (.sym "THREAD_NONE" 0),   -- 371
      .fetchAdd "_" (Ref.at "back" (.add (.mul (.var "i") (.lit 4)) (.var "e"))) (.lit 1),   -- 372
      .assign "t" (.var "i"),   -- 373
      .prim "lend_changed",   -- 374
      .assign "t" (.var "o"),   -- 375
      .load "i" (Ref.at "inh" (.var "ts")),   -- 376
      .br (.and (.ne (.var "i") (.sym "THREAD_NONE" 0)) (.ne (.var "i") (.var "t"))) 381,   -- 377
      .assign "ok" (.lit 0),   -- 378
      .jmp 394,   -- 379
      .jmp 381,   -- 380
      .br (.eq (.var "i") (.sym "THREAD_NONE" 0)) 386,   -- 381
      .fetchAdd "_" (Ref.at "lent" (.add (.mul (.var "t") (.lit 4)) (.var "p"))) (.lit 1),   -- 382
      .xchg "_" (Ref.at "tepri" (.var "ts")) (.var "p"),   -- 383
      .xchg "_" (Ref.at "inh" (.var "ts")) (.var "t"),   -- 384
      .jmp 392,   -- 385
      .load "e" (Ref.at "tepri" (.var "ts")),   -- 386
      .br (.lt (.var "p") (.var "e")) 392,   -- 387
      .fetchAdd "_" (Ref.at "lent" (.add (.mul (.var "t") (.lit 4)) (.var "p"))) (.lit 1),   -- 388
      .xchg "_" (Ref.at "tepri" (.var "ts")) (.var "p"),   -- 389
      .fetchAdd "_" (Ref.at "back" (.add (.mul (.var "t") (.lit 4)) (.var "e"))) (.lit 1),   -- 390
      .jmp 392,   -- 391
      .prim "lend_changed",   -- 392
      .assign "ok" (.lit 1),   -- 393
      .jmp 395,   -- 394
      .load "e0" (Ref.at "ep" (.var "o")),   -- 395
      .load "l2" (Ref.at "on" (.var "o")),   -- 396
      .br (.ne (.var "ch") (.lit 0)) 401,   -- 397
      .fetchAdd "_" (Ref.at "lk_owner" (.var "ch")) (.lit 1),   -- 398
      .prim "preempt_enable",   -- 399
      .jmp 401,   -- 400
      .br (.eq (.var "l2") (.sym "ADAPTIVE_NONE" 0)) 404,   -- 401
      .jmp 460,   -- 402
      .jmp 404,   -- 403
      .load "sc" (Ref.at "tchain" (.var "o")),   -- 404
      .load "kc" (Ref.at "cls" (.var "l")),   -- 405
      .assign "mc" (.add (.var "kc") (.lit 1)),   -- 406
      .br (.and (.lt (.var "mc") (.var "sc")) (.lt (.var "sc") (.sym "ADAPTIVE_CHAIN_END" 4))) 410,   -- 407
      .assign "ch" (.var "sc"),   -- 408
      .jmp 411,   -- 409
      .assign "ch" (.lit 0),   -- 410
      .br (.eq (.var "ch") (.lit 0)) 414,   -- 411
      .jmp 460,   -- 412
      .jmp 414,   -- 413
      .prim "preempt_disable",   -- 414
      .fetchAdd "tk" (Ref.at "lk_next" (.var "ch")) (.lit 1),   -- 415
      .load "sv" (Ref.at "lk_owner" (.var "ch")),   -- 416
      .br (.ne (.var "sv") (.var "tk")) 421,   -- 417
      .prim "pause",   -- 418
      .load "sv" (Ref.at "lk_owner" (.var "ch")),   -- 419
      .jmp 417,   -- 420
      .load "ml" (Ref.at "on" (.var "o")),   -- 421
      .load "e1" (Ref.at "ep" (.var "o")),   -- 422
      .br (.or (.ne (.var "e1") (.var "e0")) (.ne (.var "ml") (.var "l2"))) 428,   -- 423
      .fetchAdd "_" (Ref.at "lk_owner" (.var "ch")) (.lit 1),   -- 424
      .prim "preempt_enable",   -- 425
      .jmp 460,   -- 426
      .jmp 428,   -- 427
      .load "q" (Ref.at "tpri" (.var "o")),   -- 428
      .br (.lt (.var "p") (.var "q")) 431,   -- 429
      .jmp 434,   -- 430
      .fetchAdd "_" (Ref.at "lk_owner" (.var "ch")) (.lit 1),   -- 431
      .prim "preempt_enable",   -- 432
      .jmp 460,   -- 433
      .load "tq" (Ref.at "lts" (.var "l2")),   -- 434
      .load "q" (Ref.at "tpri" (.var "o")),   -- 435
      .br (.eq (.var "q") (.var "p")) 439,   -- 436
      .jmp 458,   -- 437
      .jmp 439,   -- 438
      .load "n" (Ref.at "tnext" (.var "o")),   -- 439
      .load "pv" (Ref.at "tprev" (.var "o")),   -- 440
      .br (.eq (.var "pv") (.sym "THREAD_NONE" 0)) 444,   -- 441
      .store (Ref.at "head" (.add (.mul (.var "tq") (.lit 4)) (.var "q"))) (.var "n"),   -- 442
      .jmp 445,   -- 443
      .store (Ref.at "tnext" (.var "pv")) (.var "n"),   -- 444
      .br (.eq (.var "n") (.sym "THREAD_NONE" 0)) 448,   -- 445
      .store (Ref.at "tail" (.add (.mul (.var "tq") (.lit 4)) (.var "q"))) (.var "pv"),   -- 446
      .jmp 449,   -- 447
      .store (Ref.at "tprev" (.var "n")) (.var "pv"),   -- 448
      .store (Ref.at "tnext" (.var "o")) (.sym "THREAD_NONE" 0),   -- 449
      .load "tl" (Ref.at "tail" (.add (.mul (.var "tq") (.lit 4)) (.var "p"))),   -- 450
      .store (Ref.at "tprev" (.var "o")) (.var "tl"),   -- 451
      .br (.eq (.var "tl") (.sym "THREAD_NONE" 0)) 455,   -- 452
      .store (Ref.at "head" (.add (.mul (.var "tq") (.lit 4)) (.var "p"))) (.var "o"),   -- 453
      .jmp 456,   -- 454
      .store (Ref.at "tnext" (.var "tl")) (.var "o"),   -- 455
      .store (Ref.at "tail" (.add (.mul (.var "tq") (.lit 4)) (.var "p"))) (.var "o"),   -- 456
      .store (Ref.at "tpri" (.var "o")) (.var "p"),   -- 457
      .assign "x" (.var "l2"),   -- 458
      .jmp 320,   -- 459
      .jmp 548,   -- 460
      .load "tq" (Ref.at "lts" (.var "l")),   -- 461
      .br (.eq (.var "tq") (.sym "TURNSTILE_NONE" 0)) 468,   -- 462
      .assign "more" (.lit 0),   -- 463
      .br (.ne (.var "hg") (.lit 0)) 467,   -- 464
      .xchg "_" (Ref.at "gate" (.var "l")) (.sym "THREAD_NONE" 0),   -- 465
      .jmp 467,   -- 466
      .jmp 548,   -- 467
      .assign "q" (.lit 0),   -- 468
      .load "t" (Ref.at "head" (.add (.mul (.var "tq") (.lit 4)) (.var "q"))),   -- 469
      .br (.eq (.var "t") (.sym "THREAD_NONE" 0)) 474,   -- 470
      .assign "q" (.add (.var "q") (.lit 1)),   -- 471
      .load "t" (Ref.at "head" (.add (.mul (.var "tq") (.lit 4)) (.var "q"))),   -- 472
      .jmp 470,   -- 473
      .load "n" (Ref.at "tnext" (.var "t")),   -- 474
      .load "pv" (Ref.at "tprev" (.var "t")),   -- 475
      .br (.eq (.var "pv") (.sym "THREAD_NONE" 0)) 479,   -- 476
      .store (Ref.at "head" (.add (.mul (.var "tq") (.lit 4)) (.var "q"))) (.var "n"),   -- 477
      .jmp 480,   -- 478
      .store (Ref.at "tnext" (.var "pv")) (.var "n"),   -- 479
      .br (.eq (.var "n") (.sym "THREAD_NONE" 0)) 483,   -- 480
      .store (Ref.at "tail" (.add (.mul (.var "tq") (.lit 4)) (.var "q"))) (.var "pv"),   -- 481
      .jmp 484,   -- 482
      .store (Ref.at "tprev" (.var "n")) (.var "pv"),   -- 483
      .xchg "_" (Ref.at "on" (.var "t")) (.sym "ADAPTIVE_NONE" 0),   -- 484
      .load "c" (Ref.at "cnt" (.var "tq")),   -- 485
      .store (Ref.at "cnt" (.var "tq")) (.sub (.var "c") (.lit 1)),   -- 486
      .br (.eq (.var "c") (.lit 1)) 492,   -- 487
      .store (Ref.at "lts" (.var "l")) (.sym "TURNSTILE_NONE" 0),   -- 488
      .store (Ref.at "sobj" (.var "tq")) (.sym "NULL" 0),   -- 489
      .assign "more" (.lit 0),   -- 490
      .jmp 540,   -- 491
      .load "m" (Ref.at "ts" (.var "t")),   -- 492
      .br (.eq (.var "m") (.var "tq")) 505,   -- 493
      .assign "wk" (.var "t"),   -- 494
      .load "t" (Ref.at "head" (.add (.mul (.var "tq") (.lit 4)) (.var "q"))),   -- 495
      .br (.eq (.var "t") (.sym "THREAD_NONE" 0)) 500,   -- 496
      .assign "q" (.add (.var "q") (.lit 1)),   -- 497
      .load "t" (Ref.at "head" (.add (.mul (.var "tq") (.lit 4)) (.var "q"))),   -- 498
      .jmp 496,   -- 499
      .load "m" (Ref.at "ts" (.var "t")),   -- 500
      .store (Ref.at "ts" (.var "wk")) (.var "m"),   -- 501
      .store (Ref.at "ts" (.var "t")) (.var "tq"),   -- 502
      .assign "t" (.var "wk"),   -- 503
      .jmp 505,   -- 504
      .assign "more" (.lit 1),   -- 505
      .assign "p" (.sym "NPRIO" 4),   -- 506
      .load "tq" (Ref.at "lts" (.var "l")),   -- 507
      .br (.eq (.var "tq") (.sym "TURNSTILE_NONE" 0)) 511,   -- 508
      .jmp 520,   -- 509
      .jmp 511,   -- 510
      .assign "q" (.lit 0),   -- 511
      .br (.lt (.var "q") (.var "p")) 520,   -- 512
      .load "h" (Ref.at "head" (.add (.mul (.var "tq") (.lit 4)) (.var "q"))),   -- 513
      .br (.ne (.var "h") (.sym "THREAD_NONE" 0)) 518,   -- 514
      .assign "p" (.var "q"),   -- 515
      .jmp 520,   -- 516
      .jmp 518,   -- 517
      .assign "q" (.add (.var "q") (.lit 1)),   -- 518
      .jmp 512,   -- 519
      .br (.lt (.var "p") (.sym "NPRIO" 4)) 540,   -- 520
      .load "i" (Ref.at "inh" (.var "ts")),   -- 521
      .br (.and (.ne (.var "i") (.sym "THREAD_NONE" 0)) (.ne (.var "i") (.var "t"))) 526,   -- 522
      .assign "ok" (.lit 0),   -- 523
      .jmp 539,   -- 524
      .jmp 526,   -- 525
      .br (.eq (.var "i") (.sym "THREAD_NONE" 0)) 531,   -- 526
      .fetchAdd "_" (Ref.at "lent" (.add (.mul (.var "t") (.lit 4)) (.var "p"))) (.lit 1),   -- 527
      .xchg "_" (Ref.at "tepri" (.var "ts")) (.var "p"),   -- 528
      .xchg "_" (Ref.at "inh" (.var "ts")) (.var "t"),   -- 529
      .jmp 537,   -- 530
      .load "e" (Ref.at "tepri" (.var "ts")),   -- 531
      .br (.lt (.var "p") (.var "e")) 537,   -- 532
      .fetchAdd "_" (Ref.at "lent" (.add (.mul (.var "t") (.lit 4)) (.var "p"))) (.lit 1),   -- 533
      .xchg "_" (Ref.at "tepri" (.var "ts")) (.var "p"),   -- 534
      .fetchAdd "_" (Ref.at "back" (.add (.mul (.var "t") (.lit 4)) (.var "e"))) (.lit 1),   -- 535
      .jmp 537,   -- 536
      .prim "lend_changed",   -- 537
      .assign "ok" (.lit 1),   -- 538
      .jmp 540,   -- 539
      .br (.ne (.var "hg") (.lit 0)) 547,   -- 540
      .load "ro" (Ref.at "lost" (.var "t")),   -- 541
      .br (.ne (.var "ro") (.lit 0)) 545,   -- 542
      .xchg "_" (Ref.at "gate" (.var "l")) (.var "t"),   -- 543
      .jmp 546,   -- 544
      .xchg "_" (Ref.at "gate" (.var "l")) (.sym "THREAD_NONE" 0),   -- 545
      .jmp 547,   -- 546
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 547
      .load "i" (Ref.at "inh" (.var "ts")),   -- 548
      .br (.ne (.var "i") (.sym "THREAD_NONE" 0)) 552,   -- 549
      .assign "more" (.lit 1),   -- 550
      .jmp 552,   -- 551
      .br (.eq (.var "more") (.lit 0)) 555,   -- 552
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 553
      .jmp 555,   -- 554
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 555
      .prim "preempt_enable",   -- 556
      .fetchAdd "_" (Ref.at "puts" (.var "l")) (.lit 2),   -- 557
      .assign "top" (.var "nb"),   -- 558
      .br (.eq (.var "nb") (.lit 0)) 562,   -- 559
      .assign "tc" (.lit 0),   -- 560
      .jmp 564,   -- 561
      .load "kc" (Ref.at "cls" (.var "nb")),   -- 562
      .assign "tc" (.add (.var "kc") (.lit 1)),   -- 563
      .jmp 597,   -- 564
      .br (.eq (.var "op") (.lit 2)) 570,   -- 565
      .load "self" (Ref.at "current" .cpu),   -- 566
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 2),   -- 567
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 568
      .jmp 597,   -- 569
      .br (.eq (.var "op") (.lit 3)) 584,   -- 570
      .br (.eq (.var "top") (.lit 0)) 583,   -- 571
      .load "self" (Ref.at "current" .cpu),   -- 572
      .xchg "_" (Ref.at "tchain" (.var "self")) (.lit 0),   -- 573
      .assign "q" (.lit 0),   -- 574
      .br (.lt (.var "q") (.lit 4)) 580,   -- 575
      .xchg "_" (Ref.at "lent" (.add (.mul (.var "self") (.lit 4)) (.var "q"))) (.lit 0),   -- 576
      .xchg "_" (Ref.at "back" (.add (.mul (.var "self") (.lit 4)) (.var "q"))) (.lit 0),   -- 577
      .assign "q" (.add (.var "q") (.lit 1)),   -- 578
      .jmp 575,   -- 579
      .choose "p" (.lit 4),   -- 580
      .xchg "_" (Ref.at "base" (.var "self")) (.var "p"),   -- 581
      .jmp 583,   -- 582
      .jmp 597,   -- 583
      .choose "rl" (.lit 3),   -- 584
      .assign "rl" (.add (.var "rl") (.lit 1)),   -- 585
      .load "rp" (Ref.at "puts" (.var "rl")),   -- 586
      .cas "rg" (Ref.at "gets" (.var "rl")) (.var "rp") (.add (.var "rp") (.lit 1)),   -- 587
      .br (.eq (.var "rg") (.var "rp")) 597,   -- 588
      .choose "hv" (.lit 6),   -- 589
      .xchg "_" (Ref.at "cls" (.var "rl")) (.var "hv"),   -- 590
      .xchg "_" (Ref.at "inh" (.var "rl")) (.sym "THREAD_NONE" 0),   -- 591
      .xchg "_" (Ref.at "waiters" (.var "rl")) (.lit 0),   -- 592
      .choose "hv" (.lit 3),   -- 593
      .xchg "_" (Ref.at "cls" (.var "rl")) (.var "hv"),   -- 594
      .xchg "_" (Ref.at "gets" (.var "rl")) (.var "rp"),   -- 595
      .jmp 597,   -- 596
      .jmp 5   -- 597
    ] := by
  decide

/-- The words the program stores plainly: lendlock2.lean's, each
inside a chain lock's section or the thread's own as said there, and
`lost`, stored by its thread under its lock's chain before it enrols
and read by the releaser that pops it, under the same chain. Every
other write is a read-modify-write: the gate among them, by a
compare-and-swap or an exchange at each of its writes. -/
def plainWords : List String := Concurrency.LendLock2.plainWords ++ ["lost"]

set_option maxRecDepth 60000 in
theorem prog_storeKinds :
    prog.all (fun i => match i with
      | .store r _ => plainWords.contains r.name
      | _ => true) = true := by
  decide

set_option maxRecDepth 60000 in
/-- The gate is written by a locked instruction at each of its
writes, and the owner word at the contract's two kinds alone: the
compare-and-swap from THREAD_NONE to `self` and the exchange to
THREAD_NONE. -/
theorem prog_gateKinds :
    prog.all (fun i => match i with
      | .store r _ | .fetchAdd _ r _ => r.name != "gate" && r.name != "owner"
      | .cas _ r _ _ | .xchg _ r _ =>
        r.name != "owner" ||
          i == Instr.cas "old" (ownerOf (.var "l")) cNONE (.var "self") ||
          i == Instr.xchg "_" (ownerOf (.var "l")) cNONE
      | _ => true) = true := by
  decide +kernel

end Concurrency.GateLock2
