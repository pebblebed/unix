-- Copyright 2026 Pebblebed Management Company, LLC.
import concurrency.lendlock2

/-!
# concurrency/gatelock.lean

The lending lock with a GATE WORD: concurrency/lendlock2.lean's lock
handing itself to a waiter that has lost (Linear PEB-1144, decided by
the owner, 2026-12-03: the gate word, of three routes measured). A
twin beside lendlock2.lean, which stays until this one's family is
proved (HACKING.md, "A proved program many families are built on,
changed"). A model: it emits nothing. The kernel's lock is
lendlock2.lean's, printed as lendlock2.c since the lending switch
(PEB-1099).

A CHECKPOINT. This file states the program, its listing (`prog_eq`)
and the words it stores plainly (`prog_storeKinds`).
concurrency/adaptive_gate.lean has that its acquire and release,
renamed apart, stand behind the adaptive lock's contract (`Behind`),
with no pinned statement changed. concurrency/gatelock_sim.py runs
the listing on random schedules, on a starving one, and on mutants
that must fail; that is evidence, not proof. NO THEOREM of this
program's reachable states is here.

## Why

lendlock2's lock barges: a release clears the owner word and then
wakes, and whoever reaches the owner word first has the lock. So
what is proved of it is that a wanted lock is taken by SOME thread
within a bound, and a thread can be passed without limit
(concurrency/adaptive_progress.lean, `barging_starves`;
concurrency/lendlock2_chain.lean's head). The owner's decision
(2026-12-02): the lock hands off, but only to a waiter that has
already lost once, and "lost" includes spinning out
ADAPTIVE_SPIN_MAX.

A release that writes the next owner into the owner word cannot
stand behind the lock's contract: the contract pins that word's
changes (concurrency/adaptive_contract.lean, `owner_step`:
free to a thread by a compare-and-swap, a thread to free by the
release's exchange, and the exchange the release's FIRST
instruction, `Behind.rel_tail`), and the refinement's check has no
rule for a value the callee reads from its own words
(model/Refine.lean, `simOK`). So the hand-off is on a word of the
lock's own.

## The protocol

`gate[l]` is the lock. `owner[l]`, the contract's word, is its
shadow: free, or the gate's holder.

    acquire   take the gate, by a compare-and-swap of it from
              THREAD_NONE to the thread; the thread has it too when
              the word already names it (it was handed). While
              another has it: spin while that thread is RUNNING, at
              most ADAPTIVE_SPIN_MAX times and only if this thread
              has not lost; else take the chain lock, set the flag,
              try the gate again, and block. A thread that spun
              out, or that returns from the block, has LOST (`lo`),
              and stores that in its `lost` word, under the chain
              lock, before it enrols.
              Then, and only then, the owner word: the contract's
              compare-and-swap, which finds it free.
    release   the owner word's exchange, FIRST. Then the flag.
              Clear: free the gate, and read the flag again; clear
              again, return. Set, at either look: the chain lock,
              and the wake.
    wake      give back the loan; pop the best sleeper, as
              lendlock2 does; lend to it if sleepers remain. THEN,
              if the gate is still in hand (`hg`): write the popped
              thread into the gate if its `lost` word is set, else
              free the gate. Wake it. With no sleeper, free the
              gate.
    walk      as lendlock2's, the holder read from the GATE.

Why no thread has the owner word without the gate: the owner word's
compare-and-swap stands after the loop that takes the gate, and the
holder clears the owner word before it lets the gate go. So that
compare-and-swap never fails (gatelock_sim.py, `GZ`), the abstract
acquire's loop is never taken twice, and everything a thread does
before it is a stutter of the abstract acquire at its
compare-and-swap.

Why the second look at the flag: a blocker sets the flag and then
tries the gate; a releaser that read the flag clear frees the gate
and then reads the flag. One of them sees the other. Without the
second look a sleeper is left on a free lock (gatelock_sim.py, the
mutant `nosecond`).

What the gate's hand-off is NOT: a count. A waiter that has lost is
handed the lock at the next release that pops it with the gate in
hand. Between its loss and its enrolment the lock may look
uncontended and be taken and released by others; and a release that
found the flag clear has freed the gate before its second look.
Measured (2026-12-02, all threads at one level, 4 and 8 CPUs), the
most takings by others after a woken waiter's loss: 4 and 5, where
lendlock2 has 6 and 21. What is to be proved is a bound in the
awaited CPUs' steps for the waiter, not that it is passed once.

Costs, on the uncontended paths, in locked instructions and loads
of shared words: acquire 2 and 1 (lendlock2: 1 and 1); release 2
and 2 (lendlock2: 1 and 1). Accepted by the owner, 2026-12-03.

## The text

The chain's functions, the queue by level, the walk's hop, the block
and the test's world (locks that die, records recycled) are
lendlock2.lean's definitions, imported and not copied; the walk and
the block are stated again because the walk reads another word.
Names new here: `gate` (the lock's), `lost` (a thread's); the locals
`lo`, `sp`, `go`, `gt` of the acquire and `hg`, `ro` of the release
and its wake.

Assumed, as lendlock2.lean assumes. And as there, sequential
consistency in the simulator's runs; `lost` is the one plain store
added, written by its thread and read by a releaser under one chain
lock.
-/

set_option warningAsError true

namespace Concurrency.GateLock
open Model Concurrency.LendLock2

def gateOf (l : Expr) : Ref := Ref.at "gate" l
/-- A thread's "has lost": written by the thread before it enrols,
read by the releaser that pops it, both under the lock's chain. -/
def lostOf (t : Expr) : Ref := Ref.at "lost" t
/-- How often a thread that has not lost may find the gate's holder
RUNNING and try again before it enrols. -/
def SPIN_MAX : Nat := 3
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

/-- `more = turnstile_wakeone(l)`: chain lock of `l` held; `hg` says
whether the caller still has the gate. lendlock2.lean's `wakeone`,
and the gate's hand-off: after the pop and the loan, the gate goes to
the thread popped if it has lost, else it is freed; with no sleeper
it is freed. -/
def wakeone : Stmt := .block (seqs [
  .load "self" (curOf .cpu),
  .assign "ts" (.var "l"),
  .assign "t" (.var "self"),
  .call "lend_return(ts, t)" Concurrency.Lend.giveBack,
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
      .call "sched_wake(t)" schedWake]),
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
    .call "more = turnstile_wakeone(l)" wk,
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

set_option maxRecDepth 40000 in
theorem prog_length : prog.length = 443 := by decide

set_option maxRecDepth 40000 in
theorem prog_eq : prog =
    [
      .xchg "_" (Ref.at "current" .cpu) (.add .cpu (.lit 1)),   -- 0
      .xchg "_" (Ref.at "state" (.add .cpu (.lit 1))) (.lit 1),   -- 1
      .xchg "_" (Ref.at "ts" (.add .cpu (.lit 1))) (.add .cpu (.lit 1)),   -- 2
      .choose "p" (.lit 4),   -- 3
      .xchg "_" (Ref.at "base" (.add .cpu (.lit 1))) (.var "p"),   -- 4
      .br .tt 443,   -- 5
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
      .br (.and (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) (.and (.eq (.var "lo") (.lit 0)) (.lt (.var "sp") (.sym "ADAPTIVE_SPIN_MAX" 3)))) 31,   -- 27
      .prim "pause",   -- 28
      .assign "sp" (.add (.var "sp") (.lit 1)),   -- 29
      .jmp 253,   -- 30
      .br (.lt (.var "sp") (.sym "ADAPTIVE_SPIN_MAX" 3)) 33,   -- 31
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
      .jmp 442,   -- 265
      .br (.eq (.var "op") (.lit 1)) 410,   -- 266
      .br (.eq (.var "top") (.lit 0)) 269,   -- 267
      .jmp 409,   -- 268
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
      .jmp 402,   -- 279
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
      .load "tq" (Ref.at "lts" (.var "l")),   -- 306
      .br (.eq (.var "tq") (.sym "TURNSTILE_NONE" 0)) 313,   -- 307
      .assign "more" (.lit 0),   -- 308
      .br (.ne (.var "hg") (.lit 0)) 312,   -- 309
      .xchg "_" (Ref.at "gate" (.var "l")) (.sym "THREAD_NONE" 0),   -- 310
      .jmp 312,   -- 311
      .jmp 393,   -- 312
      .assign "q" (.lit 0),   -- 313
      .load "t" (Ref.at "head" (.add (.mul (.var "tq") (.lit 4)) (.var "q"))),   -- 314
      .br (.eq (.var "t") (.sym "THREAD_NONE" 0)) 319,   -- 315
      .assign "q" (.add (.var "q") (.lit 1)),   -- 316
      .load "t" (Ref.at "head" (.add (.mul (.var "tq") (.lit 4)) (.var "q"))),   -- 317
      .jmp 315,   -- 318
      .load "n" (Ref.at "tnext" (.var "t")),   -- 319
      .load "pv" (Ref.at "tprev" (.var "t")),   -- 320
      .br (.eq (.var "pv") (.sym "THREAD_NONE" 0)) 324,   -- 321
      .store (Ref.at "head" (.add (.mul (.var "tq") (.lit 4)) (.var "q"))) (.var "n"),   -- 322
      .jmp 325,   -- 323
      .store (Ref.at "tnext" (.var "pv")) (.var "n"),   -- 324
      .br (.eq (.var "n") (.sym "THREAD_NONE" 0)) 328,   -- 325
      .store (Ref.at "tail" (.add (.mul (.var "tq") (.lit 4)) (.var "q"))) (.var "pv"),   -- 326
      .jmp 329,   -- 327
      .store (Ref.at "tprev" (.var "n")) (.var "pv"),   -- 328
      .xchg "_" (Ref.at "on" (.var "t")) (.sym "ADAPTIVE_NONE" 0),   -- 329
      .load "c" (Ref.at "cnt" (.var "tq")),   -- 330
      .store (Ref.at "cnt" (.var "tq")) (.sub (.var "c") (.lit 1)),   -- 331
      .br (.eq (.var "c") (.lit 1)) 337,   -- 332
      .store (Ref.at "lts" (.var "l")) (.sym "TURNSTILE_NONE" 0),   -- 333
      .store (Ref.at "sobj" (.var "tq")) (.sym "NULL" 0),   -- 334
      .assign "more" (.lit 0),   -- 335
      .jmp 385,   -- 336
      .load "m" (Ref.at "ts" (.var "t")),   -- 337
      .br (.eq (.var "m") (.var "tq")) 350,   -- 338
      .assign "wk" (.var "t"),   -- 339
      .load "t" (Ref.at "head" (.add (.mul (.var "tq") (.lit 4)) (.var "q"))),   -- 340
      .br (.eq (.var "t") (.sym "THREAD_NONE" 0)) 345,   -- 341
      .assign "q" (.add (.var "q") (.lit 1)),   -- 342
      .load "t" (Ref.at "head" (.add (.mul (.var "tq") (.lit 4)) (.var "q"))),   -- 343
      .jmp 341,   -- 344
      .load "m" (Ref.at "ts" (.var "t")),   -- 345
      .store (Ref.at "ts" (.var "wk")) (.var "m"),   -- 346
      .store (Ref.at "ts" (.var "t")) (.var "tq"),   -- 347
      .assign "t" (.var "wk"),   -- 348
      .jmp 350,   -- 349
      .assign "more" (.lit 1),   -- 350
      .assign "p" (.sym "NPRIO" 4),   -- 351
      .load "tq" (Ref.at "lts" (.var "l")),   -- 352
      .br (.eq (.var "tq") (.sym "TURNSTILE_NONE" 0)) 356,   -- 353
      .jmp 365,   -- 354
      .jmp 356,   -- 355
      .assign "q" (.lit 0),   -- 356
      .br (.lt (.var "q") (.var "p")) 365,   -- 357
      .load "h" (Ref.at "head" (.add (.mul (.var "tq") (.lit 4)) (.var "q"))),   -- 358
      .br (.ne (.var "h") (.sym "THREAD_NONE" 0)) 363,   -- 359
      .assign "p" (.var "q"),   -- 360
      .jmp 365,   -- 361
      .jmp 363,   -- 362
      .assign "q" (.add (.var "q") (.lit 1)),   -- 363
      .jmp 357,   -- 364
      .br (.lt (.var "p") (.sym "NPRIO" 4)) 385,   -- 365
      .load "i" (Ref.at "inh" (.var "ts")),   -- 366
      .br (.and (.ne (.var "i") (.sym "THREAD_NONE" 0)) (.ne (.var "i") (.var "t"))) 371,   -- 367
      .assign "ok" (.lit 0),   -- 368
      .jmp 384,   -- 369
      .jmp 371,   -- 370
      .br (.eq (.var "i") (.sym "THREAD_NONE" 0)) 376,   -- 371
      .fetchAdd "_" (Ref.at "lent" (.add (.mul (.var "t") (.lit 4)) (.var "p"))) (.lit 1),   -- 372
      .xchg "_" (Ref.at "tepri" (.var "ts")) (.var "p"),   -- 373
      .xchg "_" (Ref.at "inh" (.var "ts")) (.var "t"),   -- 374
      .jmp 382,   -- 375
      .load "e" (Ref.at "tepri" (.var "ts")),   -- 376
      .br (.lt (.var "p") (.var "e")) 382,   -- 377
      .fetchAdd "_" (Ref.at "lent" (.add (.mul (.var "t") (.lit 4)) (.var "p"))) (.lit 1),   -- 378
      .xchg "_" (Ref.at "tepri" (.var "ts")) (.var "p"),   -- 379
      .fetchAdd "_" (Ref.at "back" (.add (.mul (.var "t") (.lit 4)) (.var "e"))) (.lit 1),   -- 380
      .jmp 382,   -- 381
      .prim "lend_changed",   -- 382
      .assign "ok" (.lit 1),   -- 383
      .jmp 385,   -- 384
      .br (.ne (.var "hg") (.lit 0)) 392,   -- 385
      .load "ro" (Ref.at "lost" (.var "t")),   -- 386
      .br (.ne (.var "ro") (.lit 0)) 390,   -- 387
      .xchg "_" (Ref.at "gate" (.var "l")) (.var "t"),   -- 388
      .jmp 391,   -- 389
      .xchg "_" (Ref.at "gate" (.var "l")) (.sym "THREAD_NONE" 0),   -- 390
      .jmp 392,   -- 391
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 392
      .load "i" (Ref.at "inh" (.var "ts")),   -- 393
      .br (.ne (.var "i") (.sym "THREAD_NONE" 0)) 397,   -- 394
      .assign "more" (.lit 1),   -- 395
      .jmp 397,   -- 396
      .br (.eq (.var "more") (.lit 0)) 400,   -- 397
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 398
      .jmp 400,   -- 399
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 400
      .prim "preempt_enable",   -- 401
      .fetchAdd "_" (Ref.at "puts" (.var "l")) (.lit 2),   -- 402
      .assign "top" (.var "nb"),   -- 403
      .br (.eq (.var "nb") (.lit 0)) 407,   -- 404
      .assign "tc" (.lit 0),   -- 405
      .jmp 409,   -- 406
      .load "kc" (Ref.at "cls" (.var "nb")),   -- 407
      .assign "tc" (.add (.var "kc") (.lit 1)),   -- 408
      .jmp 442,   -- 409
      .br (.eq (.var "op") (.lit 2)) 415,   -- 410
      .load "self" (Ref.at "current" .cpu),   -- 411
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 2),   -- 412
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 413
      .jmp 442,   -- 414
      .br (.eq (.var "op") (.lit 3)) 429,   -- 415
      .br (.eq (.var "top") (.lit 0)) 428,   -- 416
      .load "self" (Ref.at "current" .cpu),   -- 417
      .xchg "_" (Ref.at "tchain" (.var "self")) (.lit 0),   -- 418
      .assign "q" (.lit 0),   -- 419
      .br (.lt (.var "q") (.lit 4)) 425,   -- 420
      .xchg "_" (Ref.at "lent" (.add (.mul (.var "self") (.lit 4)) (.var "q"))) (.lit 0),   -- 421
      .xchg "_" (Ref.at "back" (.add (.mul (.var "self") (.lit 4)) (.var "q"))) (.lit 0),   -- 422
      .assign "q" (.add (.var "q") (.lit 1)),   -- 423
      .jmp 420,   -- 424
      .choose "p" (.lit 4),   -- 425
      .xchg "_" (Ref.at "base" (.var "self")) (.var "p"),   -- 426
      .jmp 428,   -- 427
      .jmp 442,   -- 428
      .choose "rl" (.lit 3),   -- 429
      .assign "rl" (.add (.var "rl") (.lit 1)),   -- 430
      .load "rp" (Ref.at "puts" (.var "rl")),   -- 431
      .cas "rg" (Ref.at "gets" (.var "rl")) (.var "rp") (.add (.var "rp") (.lit 1)),   -- 432
      .br (.eq (.var "rg") (.var "rp")) 442,   -- 433
      .choose "hv" (.lit 6),   -- 434
      .xchg "_" (Ref.at "cls" (.var "rl")) (.var "hv"),   -- 435
      .xchg "_" (Ref.at "inh" (.var "rl")) (.sym "THREAD_NONE" 0),   -- 436
      .xchg "_" (Ref.at "waiters" (.var "rl")) (.lit 0),   -- 437
      .choose "hv" (.lit 3),   -- 438
      .xchg "_" (Ref.at "cls" (.var "rl")) (.var "hv"),   -- 439
      .xchg "_" (Ref.at "gets" (.var "rl")) (.var "rp"),   -- 440
      .jmp 442,   -- 441
      .jmp 5   -- 442
    ] := by
  decide

/-- The words the program stores plainly: lendlock2.lean's, each
inside a chain lock's section or the thread's own as said there, and
`lost`, stored by its thread under its lock's chain before it enrols
and read by the releaser that pops it, under the same chain. Every
other write is a read-modify-write: the gate among them, by a
compare-and-swap or an exchange at each of its five writes. -/
def plainWords : List String := Concurrency.LendLock2.plainWords ++ ["lost"]

set_option maxRecDepth 40000 in
theorem prog_storeKinds :
    prog.all (fun i => match i with
      | .store r _ => plainWords.contains r.name
      | _ => true) = true := by
  decide

set_option maxRecDepth 40000 in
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

end Concurrency.GateLock
