-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang
import model.Sem
import model.TSO
import concurrency.corelock
import concurrency.lend
import concurrency.adaptive

/-!
# concurrency/lendlock2.lean

concurrency/lendlock.lean's lock with priority lending, in the world
the kernel has: locks that die and thread records that are recycled
(PLAN.md, "G8s", (I) and (II); "G8t"). A twin beside lendlock.lean,
which stays until this one's family is proved (HACKING.md, "A proved
program many families are built on, changed"). A model: it emits
nothing.

A CHECKPOINT (HACKING.md, "Working in parallel"). This file states
the program, its listing (`prog_eq`), the words it stores plainly
(`prog_storeKinds`) and that its lock prints as adaptive.c
(`acquire_text`, `release_text`). concurrency/lendlock2_sim.py runs
the listing on random and directed schedules; that is evidence, not
proof. NO THEOREM of this program's reachable states is here.

What lendlock.lean leaves out, and what is here.

(1) The chain is a word apart from the lock. A lock has a class, a
word of the lock (`cls[l]`); its chain is the class's, `cls[l] + 1`,
so every lock of a class shares one chain, as in the C
(concurrency/adaptive.h: a band of one chain a class). In
lendlock.lean a lock's chain is the lock's index and no word is
read for it.

(2) Locks die. A lock is a word of an object that is freed and
whose memory is handed out again. The test counts the object's
references in two words that are not in the C (`gets`, `puts`): a
thread takes one before it reads the lock's class and gives it back
after its release, the kernel's "a thread inside adaptive_acquire
holds its object". `retire` is the free and the reuse: when no
reference is out it marks the lock dead, its class word then reads
as any value below HAVOC (classes, the top lock's index and words
that are no chain), and the index is initialised as a lock of any
class and published. Only the class word is given garbage: that no
CPU reads or writes ANY word of a dead lock is to be a theorem, and
with it the other words' garbage is not read.

(3) Thread records are recycled. `recycle`: a thread that holds no
lock ends, and its record is the next thread's: its `tchain` and its
counts of loans go to zero, its base is chosen again, and its
enrolment count `ep` is KEPT, the mend of G8s's first fault (the
kernel's thread_unit_reset zeroed it). The simulator's `zero` is
the variant that zeroes it, and fails. Not reset here: the queue's
links and level of the thread (`tnext`, `tprev`, `tpri`), each
written by the block before the queue reads it, and its turnstile
(`ts`), which stays with the record.

(4) The protocol that makes the walk sound in that world, three
primitives where lendlock.lean has one assignment:

    P1  c = adaptive_chain_of(lk)       chainOf
          kc = cls[lk]; c = kc + 1
        the caller's own lock, or the lock the walk stands at with
        its chain held: alive.
    P2  b = adaptive_chain(l)           chainEnrol
          ep[self] += 1                 locked add, FIRST
          kc = cls[l]
          tchain[self] = kc + 1         plain store
          b = kc + 1
        by a thread enrolled nowhere, holding no chain, on its way
        to block on `l` or to a contended release of it.
    P3  ch = adaptive_chain_asleep(o, l)   chainAsleep
          sc = tchain[o]                the record may be anyone's
          kc = cls[l]; mc = kc + 1      the walker's own lock
          ch = sc if mc < sc < NSLEEPQ, else NSLEEPQ
        the hop's chain, from the thread's record and never from
        the lock `l2` it was read as sleeping on, which may be dead.

The walk's re-check under `ch` (the count and the `on` word read
again) is what the walker goes by. To be proved: at a pass, `ch` is
the chain of `l2`, the thread is asleep on `l2` in the enrolment
first read, and `l2` is alive while `ch` is held; and a chain is
asked for only above every chain held, whatever the record said
(the clamp, and NSLEEPQ above all).

The test. As lendlock.lean's, with a reference around each use of a
lock and the nesting upward in CLASS (`tc`, the chain of the top
lock held, below `nc`, the new lock's), strictly: two locks of one
class are never held together. All locks begin alive with class 0.

Names new here: `kc` a class read, `cs` the thread in P2, `sc` and
`mc` P3's two chains, `nc` and `tc` the test's chains, `u` the
reference count read, `rl`, `rp`, `rg`, `hv` the retirer's.

Assumed, beside what lendlock.lean assumes: a thread's record is
never freed (the walker reads `ep`, `on`, `tchain` of a record that
may be another thread's, never of memory that is no record); the
C's classes are ordered as these; the test's references stand for
the kernel's (an object is not freed while a thread is inside
acquire or release of a lock in it).
-/

set_option warningAsError true

namespace Concurrency.LendLock2
open Model

def BLOCKED  : Nat := 0
def RUNNING  : Nat := 1
def RUNNABLE : Nat := 2
def WAKING   : Nat := 3
def NLOCKS : Nat := 3
def NPRIO : Nat := Concurrency.Lend.NPRIO
/-- Lock classes, 0 to NCLASS - 1; the chain of class `k` is `k + 1`. -/
def NCLASS : Nat := 3
/-- The sleep-queue lock above every chain (the C's NSLEEPQ). -/
def NTOP : Nat := NCLASS + 1
/-- What a dead lock's class word may read as: any value below this,
classes and words that are no class. -/
def HAVOC : Nat := NCLASS + 3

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
/-- The lock's class word (`l->cls`): read only while the lock lives. -/
def clsOf (l : Expr) : Ref := Ref.at "cls" l
/-- The chain a thread last set out to sleep under (`ts_chain`). -/
def tchainOf (t : Expr) : Ref := Ref.at "tchain" t
/-- The lock's object, counted by the test and not in the C: twice
the references ever taken, odd while the object is dead. -/
def getsOf (l : Expr) : Ref := Ref.at "gets" l
/-- Twice the references ever given back. -/
def putsOf (l : Expr) : Ref := Ref.at "puts" l
/-- The chain of the class in local `kc`. -/
def chainE : Expr := .add (.var "kc") (.lit 1)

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
/-- `c = adaptive_chain_of(lk)` (P1): the chain of lock `lk`'s class,
one read of the class word. Called only with `lk` alive: the
caller's own lock, or a lock whose chain it holds with a thread
asleep on it. -/
def chainOf (c lk : String) : Stmt :=
  .call s!"{c} = adaptive_chain_of({lk})"
    (.seq (.load "kc" (clsOf (.var lk))) (.assign c chainE))
/-- `c = adaptive_chain(lk)` (P2), by a thread enrolled nowhere on
its way to a chain of its own lock `lk`: its count first, by a
locked add, then the chain into its `tchain` word, then the chain. -/
def chainEnrol (c lk : String) : Stmt :=
  .call s!"{c} = adaptive_chain({lk})" (seqs [
    .load "cs" (curOf .cpu),
    .fetchAdd "_" (epOf (.var "cs")) (.lit 1),
    .load "kc" (clsOf (.var lk)),
    .store (tchainOf (.var "cs")) chainE,
    .assign c chainE])
/-- `ch = adaptive_chain_asleep(o, l)` (P3), by a walker enrolled on
its own lock `l`: the chain thread `o`'s record names if that is
above the walker's own chain and a chain, else the lock above every
chain. The lock `o` sleeps on is not read. -/
def chainAsleep : Stmt :=
  .call "ch = adaptive_chain_asleep(o, l)" (seqs [
    .load "sc" (tchainOf (.var "o")),
    .load "kc" (clsOf (.var "l")),
    .assign "mc" chainE,
    .ite (.and (.lt (.var "mc") (.var "sc")) (.lt (.var "sc") (.sym "NSLEEPQ" NTOP)))
      (.assign "ch" (.var "sc"))
      (.assign "ch" (.sym "NSLEEPQ" NTOP))])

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
    chainAsleep,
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
                  (.seq (chainEnrol "b" "l")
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
  (.seq (chainEnrol "b" "l")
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
chain's function, which here counts and names the chain in the
thread's record, and the block and the wake, abstract there and
real here), so the two print the same C. -/
theorem acquire_text : textOf acquire = textOf Concurrency.Adaptive.acquire := by
  simp [textOf, acquire, acquireWith, Concurrency.Adaptive.acquire, chainEnrol, chainAcquire,
    chainRelease, Concurrency.Adaptive.chainOf, Concurrency.Adaptive.chainAcquire,
    Concurrency.Adaptive.chainRelease, ownerOf, stateOf, curOf, waitersOf,
    Concurrency.Adaptive.ownerOf, Concurrency.Adaptive.stateOf, Concurrency.Adaptive.curOf,
    Concurrency.Adaptive.waitersOf, cNONE, cRUNNING, Concurrency.Adaptive.cNONE,
    Concurrency.Adaptive.cRUNNING, RUNNING, Concurrency.Adaptive.RUNNING]
  decide

theorem release_text : textOf release = textOf Concurrency.Adaptive.release := by
  simp [textOf, release, releaseWith, Concurrency.Adaptive.release, chainEnrol, chainAcquire,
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

/-- A thread at rest (it holds no lock) ends and its record is a new
thread's: every word of the record the listing reads before it
writes goes to its first value, but the count `ep`, which is kept
across the record's lives. The exchanges stand for the reset's
plain stores, which are in memory before the record is handed out
again. -/
def recycle : Stmt :=
  .ite (.eq (.var "top") (.lit 0))
    (seqs [.load "self" (curOf .cpu),
           .xchg "_" (tchainOf (.var "self")) (.lit 0),
           .assign "q" (.lit 0),
           .«while» (.lt (.var "q") (.lit NPRIO)) (seqs [
             .xchg "_" (Concurrency.Lend.lentAt (.var "self") (.var "q")) (.lit 0),
             .xchg "_" (Concurrency.Lend.backAt (.var "self") (.var "q")) (.lit 0),
             .assign "q" (.add (.var "q") (.lit 1))]),
           .choose "p" (.lit NPRIO),
           .xchg "_" (baseOf (.var "self")) (.var "p")])
    .skip

/-- A lock with no reference dies and its index is a new lock's: the
compare-and-swap takes the last look (`gets` = `puts`: nobody is
between taking a reference and giving it back) and marks the object
dead in one step; the class word then reads as anything (the memory
is another object's); then the lock is initialised with any class
and published. -/
def retire : Stmt := seqs [
  .choose "rl" (.lit NLOCKS),
  .assign "rl" (.add (.var "rl") (.lit 1)),
  .load "rp" (putsOf (.var "rl")),
  .cas "rg" (getsOf (.var "rl")) (.var "rp") (.add (.var "rp") (.lit 1)),
  .ite (.eq (.var "rg") (.var "rp"))
    (seqs [.choose "hv" (.lit HAVOC),
           .xchg "_" (clsOf (.var "rl")) (.var "hv"),
           .xchg "_" (Concurrency.Lend.inhOf (.var "rl")) cNONE,
           .xchg "_" (waitersOf (.var "rl")) (.lit 0),
           .choose "hv" (.lit NCLASS),
           .xchg "_" (clsOf (.var "rl")) (.var "hv"),
           .xchg "_" (getsOf (.var "rl")) (.var "rp")])
    .skip]

/-- What every CPU runs, forever. `top` is the highest lock held,
`tc` its chain (0 with none held) and `below[l]` the lock held under
`l`. A lock is used between a reference taken (`gets`) and given
back (`puts`), and taken only if its class is above the top's. -/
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
theorem prog_length : prog.length = 410 := by decide

set_option maxRecDepth 40000 in
theorem prog_eq : prog =
    [
      .xchg "_" (Ref.at "current" .cpu) (.add .cpu (.lit 1)),   -- 0
      .xchg "_" (Ref.at "state" (.add .cpu (.lit 1))) (.lit 1),   -- 1
      .xchg "_" (Ref.at "ts" (.add .cpu (.lit 1))) (.add .cpu (.lit 1)),   -- 2
      .choose "p" (.lit 4),   -- 3
      .xchg "_" (Ref.at "base" (.add .cpu (.lit 1))) (.var "p"),   -- 4
      .br .tt 410,   -- 5
      .choose "op" (.lit 5),   -- 6
      .br (.eq (.var "op") (.lit 0)) 250,   -- 7
      .choose "l" (.lit 3),   -- 8
      .assign "l" (.add (.var "l") (.lit 1)),   -- 9
      .fetchAdd "u" (Ref.at "gets" (.var "l")) (.lit 2),   -- 10
      .br (.eq (.mod (.var "u") (.lit 2)) (.lit 0)) 249,   -- 11
      .load "kc" (Ref.at "cls" (.var "l")),   -- 12
      .assign "nc" (.add (.var "kc") (.lit 1)),   -- 13
      .br (.lt (.var "tc") (.var "nc")) 247,   -- 14
      .assign "me" .cpu,   -- 15
      .load "self" (Ref.at "current" (.var "me")),   -- 16
      .br .tt 243,   -- 17
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 18
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 22,   -- 19
      .jmp 243,   -- 20
      .jmp 22,   -- 21
      .load "st" (Ref.at "state" (.var "old")),   -- 22
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 26,   -- 23
      .prim "pause",   -- 24
      .jmp 242,   -- 25
      .load "cs" (Ref.at "current" .cpu),   -- 26
      .fetchAdd "_" (Ref.at "ep" (.var "cs")) (.lit 1),   -- 27
      .load "kc" (Ref.at "cls" (.var "l")),   -- 28
      .store (Ref.at "tchain" (.var "cs")) (.add (.var "kc") (.lit 1)),   -- 29
      .assign "b" (.add (.var "kc") (.lit 1)),   -- 30
      .prim "preempt_disable",   -- 31
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 32
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 33
      .br (.ne (.var "sv") (.var "tk")) 38,   -- 34
      .prim "pause",   -- 35
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 36
      .jmp 34,   -- 37
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 38
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 39
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 45,   -- 40
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 41
      .prim "preempt_enable",   -- 42
      .jmp 243,   -- 43
      .jmp 242,   -- 44
      .load "self" (Ref.at "current" .cpu),   -- 45
      .xchg "_" (Ref.at "on" (.var "self")) (.var "l"),   -- 46
      .fetchAdd "_" (Ref.at "ep" (.var "self")) (.lit 1),   -- 47
      .assign "ts" (.var "l"),   -- 48
      .assign "t" (.var "self"),   -- 49
      .load "i" (Ref.at "inh" (.var "ts")),   -- 50
      .br (.ne (.var "i") (.var "t")) 54,   -- 51
      .jmp 58,   -- 52
      .jmp 54,   -- 53
      .load "e" (Ref.at "tepri" (.var "ts")),   -- 54
      .xchg "_" (Ref.at "inh" (.var "ts")) (.sym "THREAD_NONE" 0),   -- 55
      .fetchAdd "_" (Ref.at "back" (.add (.mul (.var "t") (.lit 4)) (.var "e"))) (.lit 1),   -- 56
      .prim "lend_changed",   -- 57
      .load "b" (Ref.at "base" (.var "self")),   -- 58
      .assign "q" (.lit 0),   -- 59
      .br (.lt (.var "q") (.var "b")) 69,   -- 60
      .load "bk" (Ref.at "back" (.add (.mul (.var "t") (.lit 4)) (.var "q"))),   -- 61
      .load "ln" (Ref.at "lent" (.add (.mul (.var "t") (.lit 4)) (.var "q"))),   -- 62
      .br (.ne (.var "bk") (.var "ln")) 67,   -- 63
      .assign "r" (.var "q"),   -- 64
      .jmp 70,   -- 65
      .jmp 67,   -- 66
      .assign "q" (.add (.var "q") (.lit 1)),   -- 67
      .jmp 60,   -- 68
      .assign "r" (.var "b"),   -- 69
      .assign "p" (.var "r"),   -- 70
      .load "tq" (Ref.at "lts" (.var "l")),   -- 71
      .br (.eq (.var "tq") (.sym "TURNSTILE_NONE" 0)) 77,   -- 72
      .load "tq" (Ref.at "ts" (.var "self")),   -- 73
      .store (Ref.at "lts" (.var "l")) (.var "tq"),   -- 74
      .store (Ref.at "sobj" (.var "tq")) (.var "l"),   -- 75
      .jmp 77,   -- 76
      .store (Ref.at "tnext" (.var "self")) (.sym "THREAD_NONE" 0),   -- 77
      .load "tl" (Ref.at "tail" (.add (.mul (.var "tq") (.lit 4)) (.var "p"))),   -- 78
      .store (Ref.at "tprev" (.var "self")) (.var "tl"),   -- 79
      .br (.eq (.var "tl") (.sym "THREAD_NONE" 0)) 83,   -- 80
      .store (Ref.at "head" (.add (.mul (.var "tq") (.lit 4)) (.var "p"))) (.var "self"),   -- 81
      .jmp 84,   -- 82
      .store (Ref.at "tnext" (.var "tl")) (.var "self"),   -- 83
      .store (Ref.at "tail" (.add (.mul (.var "tq") (.lit 4)) (.var "p"))) (.var "self"),   -- 84
      .store (Ref.at "tpri" (.var "self")) (.var "p"),   -- 85
      .load "c" (Ref.at "cnt" (.var "tq")),   -- 86
      .store (Ref.at "cnt" (.var "tq")) (.add (.var "c") (.lit 1)),   -- 87
      .prim "turnstile_count",   -- 88
      .assign "x" (.var "l"),   -- 89
      .br .tt 231,   -- 90
      .load "o" (Ref.at "owner" (.var "x")),   -- 91
      .br (.eq (.var "o") (.sym "THREAD_NONE" 0)) 95,   -- 92
      .load "o" (Ref.at "inh" (.var "x")),   -- 93
      .jmp 95,   -- 94
      .br (.eq (.var "o") (.sym "THREAD_NONE" 0)) 104,   -- 95
      .br (.ne (.var "x") (.var "l")) 102,   -- 96
      .load "kc" (Ref.at "cls" (.var "x")),   -- 97
      .assign "ch" (.add (.var "kc") (.lit 1)),   -- 98
      .fetchAdd "_" (Ref.at "lk_owner" (.var "ch")) (.lit 1),   -- 99
      .prim "preempt_enable",   -- 100
      .jmp 102,   -- 101
      .jmp 231,   -- 102
      .jmp 104,   -- 103
      .load "tq" (Ref.at "lts" (.var "x")),   -- 104
      .br (.eq (.var "tq") (.sym "TURNSTILE_NONE" 0)) 108,   -- 105
      .jmp 117,   -- 106
      .jmp 108,   -- 107
      .assign "q" (.lit 0),   -- 108
      .br (.lt (.var "q") (.var "p")) 117,   -- 109
      .load "h" (Ref.at "head" (.add (.mul (.var "tq") (.lit 4)) (.var "q"))),   -- 110
      .br (.ne (.var "h") (.sym "THREAD_NONE" 0)) 115,   -- 111
      .assign "p" (.var "q"),   -- 112
      .jmp 117,   -- 113
      .jmp 115,   -- 114
      .assign "q" (.add (.var "q") (.lit 1)),   -- 115
      .jmp 109,   -- 116
      .assign "ts" (.var "x"),   -- 117
      .assign "t" (.var "o"),   -- 118
      .load "i" (Ref.at "inh" (.var "ts")),   -- 119
      .br (.and (.ne (.var "i") (.sym "THREAD_NONE" 0)) (.ne (.var "i") (.var "t"))) 124,   -- 120
      .assign "ok" (.lit 0),   -- 121
      .jmp 137,   -- 122
      .jmp 124,   -- 123
      .br (.eq (.var "i") (.sym "THREAD_NONE" 0)) 129,   -- 124
      .fetchAdd "_" (Ref.at "lent" (.add (.mul (.var "t") (.lit 4)) (.var "p"))) (.lit 1),   -- 125
      .xchg "_" (Ref.at "tepri" (.var "ts")) (.var "p"),   -- 126
      .xchg "_" (Ref.at "inh" (.var "ts")) (.var "t"),   -- 127
      .jmp 135,   -- 128
      .load "e" (Ref.at "tepri" (.var "ts")),   -- 129
      .br (.lt (.var "p") (.var "e")) 135,   -- 130
      .fetchAdd "_" (Ref.at "lent" (.add (.mul (.var "t") (.lit 4)) (.var "p"))) (.lit 1),   -- 131
      .xchg "_" (Ref.at "tepri" (.var "ts")) (.var "p"),   -- 132
      .fetchAdd "_" (Ref.at "back" (.add (.mul (.var "t") (.lit 4)) (.var "e"))) (.lit 1),   -- 133
      .jmp 135,   -- 134
      .prim "lend_changed",   -- 135
      .assign "ok" (.lit 1),   -- 136
      .br (.eq (.var "ok") (.lit 0)) 167,   -- 137
      .load "i" (Ref.at "inh" (.var "ts")),   -- 138
      .br (.eq (.var "i") (.sym "THREAD_NONE" 0)) 142,   -- 139
      .jmp 147,   -- 140
      .jmp 142,   -- 141
      .load "e" (Ref.at "tepri" (.var "ts")),   -- 142
      .xchg "_" (Ref.at "inh" (.var "ts")) (.sym "THREAD_NONE" 0),   -- 143
      .fetchAdd "_" (Ref.at "back" (.add (.mul (.var "i") (.lit 4)) (.var "e"))) (.lit 1),   -- 144
      .assign "t" (.var "i"),   -- 145
      .prim "lend_changed",   -- 146
      .assign "t" (.var "o"),   -- 147
      .load "i" (Ref.at "inh" (.var "ts")),   -- 148
      .br (.and (.ne (.var "i") (.sym "THREAD_NONE" 0)) (.ne (.var "i") (.var "t"))) 153,   -- 149
      .assign "ok" (.lit 0),   -- 150
      .jmp 166,   -- 151
      .jmp 153,   -- 152
      .br (.eq (.var "i") (.sym "THREAD_NONE" 0)) 158,   -- 153
      .fetchAdd "_" (Ref.at "lent" (.add (.mul (.var "t") (.lit 4)) (.var "p"))) (.lit 1),   -- 154
      .xchg "_" (Ref.at "tepri" (.var "ts")) (.var "p"),   -- 155
      .xchg "_" (Ref.at "inh" (.var "ts")) (.var "t"),   -- 156
      .jmp 164,   -- 157
      .load "e" (Ref.at "tepri" (.var "ts")),   -- 158
      .br (.lt (.var "p") (.var "e")) 164,   -- 159
      .fetchAdd "_" (Ref.at "lent" (.add (.mul (.var "t") (.lit 4)) (.var "p"))) (.lit 1),   -- 160
      .xchg "_" (Ref.at "tepri" (.var "ts")) (.var "p"),   -- 161
      .fetchAdd "_" (Ref.at "back" (.add (.mul (.var "t") (.lit 4)) (.var "e"))) (.lit 1),   -- 162
      .jmp 164,   -- 163
      .prim "lend_changed",   -- 164
      .assign "ok" (.lit 1),   -- 165
      .jmp 167,   -- 166
      .load "e0" (Ref.at "ep" (.var "o")),   -- 167
      .load "l2" (Ref.at "on" (.var "o")),   -- 168
      .br (.ne (.var "x") (.var "l")) 175,   -- 169
      .load "kc" (Ref.at "cls" (.var "x")),   -- 170
      .assign "ch" (.add (.var "kc") (.lit 1)),   -- 171
      .fetchAdd "_" (Ref.at "lk_owner" (.var "ch")) (.lit 1),   -- 172
      .prim "preempt_enable",   -- 173
      .jmp 175,   -- 174
      .br (.eq (.var "l2") (.sym "ADAPTIVE_NONE" 0)) 178,   -- 175
      .jmp 231,   -- 176
      .jmp 178,   -- 177
      .load "sc" (Ref.at "tchain" (.var "o")),   -- 178
      .load "kc" (Ref.at "cls" (.var "l")),   -- 179
      .assign "mc" (.add (.var "kc") (.lit 1)),   -- 180
      .br (.and (.lt (.var "mc") (.var "sc")) (.lt (.var "sc") (.sym "NSLEEPQ" 4))) 184,   -- 181
      .assign "ch" (.var "sc"),   -- 182
      .jmp 185,   -- 183
      .assign "ch" (.sym "NSLEEPQ" 4),   -- 184
      .prim "preempt_disable",   -- 185
      .fetchAdd "tk" (Ref.at "lk_next" (.var "ch")) (.lit 1),   -- 186
      .load "sv" (Ref.at "lk_owner" (.var "ch")),   -- 187
      .br (.ne (.var "sv") (.var "tk")) 192,   -- 188
      .prim "pause",   -- 189
      .load "sv" (Ref.at "lk_owner" (.var "ch")),   -- 190
      .jmp 188,   -- 191
      .load "ml" (Ref.at "on" (.var "o")),   -- 192
      .load "e1" (Ref.at "ep" (.var "o")),   -- 193
      .br (.or (.ne (.var "e1") (.var "e0")) (.ne (.var "ml") (.var "l2"))) 199,   -- 194
      .fetchAdd "_" (Ref.at "lk_owner" (.var "ch")) (.lit 1),   -- 195
      .prim "preempt_enable",   -- 196
      .jmp 231,   -- 197
      .jmp 199,   -- 198
      .load "q" (Ref.at "tpri" (.var "o")),   -- 199
      .br (.lt (.var "p") (.var "q")) 202,   -- 200
      .jmp 205,   -- 201
      .fetchAdd "_" (Ref.at "lk_owner" (.var "ch")) (.lit 1),   -- 202
      .prim "preempt_enable",   -- 203
      .jmp 231,   -- 204
      .load "tq" (Ref.at "lts" (.var "l2")),   -- 205
      .load "q" (Ref.at "tpri" (.var "o")),   -- 206
      .br (.eq (.var "q") (.var "p")) 210,   -- 207
      .jmp 229,   -- 208
      .jmp 210,   -- 209
      .load "n" (Ref.at "tnext" (.var "o")),   -- 210
      .load "pv" (Ref.at "tprev" (.var "o")),   -- 211
      .br (.eq (.var "pv") (.sym "THREAD_NONE" 0)) 215,   -- 212
      .store (Ref.at "head" (.add (.mul (.var "tq") (.lit 4)) (.var "q"))) (.var "n"),   -- 213
      .jmp 216,   -- 214
      .store (Ref.at "tnext" (.var "pv")) (.var "n"),   -- 215
      .br (.eq (.var "n") (.sym "THREAD_NONE" 0)) 219,   -- 216
      .store (Ref.at "tail" (.add (.mul (.var "tq") (.lit 4)) (.var "q"))) (.var "pv"),   -- 217
      .jmp 220,   -- 218
      .store (Ref.at "tprev" (.var "n")) (.var "pv"),   -- 219
      .store (Ref.at "tnext" (.var "o")) (.sym "THREAD_NONE" 0),   -- 220
      .load "tl" (Ref.at "tail" (.add (.mul (.var "tq") (.lit 4)) (.var "p"))),   -- 221
      .store (Ref.at "tprev" (.var "o")) (.var "tl"),   -- 222
      .br (.eq (.var "tl") (.sym "THREAD_NONE" 0)) 226,   -- 223
      .store (Ref.at "head" (.add (.mul (.var "tq") (.lit 4)) (.var "p"))) (.var "o"),   -- 224
      .jmp 227,   -- 225
      .store (Ref.at "tnext" (.var "tl")) (.var "o"),   -- 226
      .store (Ref.at "tail" (.add (.mul (.var "tq") (.lit 4)) (.var "p"))) (.var "o"),   -- 227
      .store (Ref.at "tpri" (.var "o")) (.var "p"),   -- 228
      .assign "x" (.var "l2"),   -- 229
      .jmp 90,   -- 230
      .load "kc" (Ref.at "cls" (.var "l")),   -- 231
      .assign "ch" (.add (.var "kc") (.lit 1)),   -- 232
      .store (Ref.at "blk" .cpu) (.var "ch"),   -- 233
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 234
      .fetchAdd "_" (Ref.at "lk_owner" (.var "ch")) (.lit 1),   -- 235
      .load "st2" (Ref.at "state" (.var "self")),   -- 236
      .br (.eq (.var "st2") (.lit 0)) 241,   -- 237
      .prim "pause",   -- 238
      .load "st2" (Ref.at "state" (.var "self")),   -- 239
      .jmp 237,   -- 240
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 241
      .jmp 17,   -- 242
      .xchg "_" (Ref.at "below" (.var "l")) (.var "top"),   -- 243
      .assign "top" (.var "l"),   -- 244
      .assign "tc" (.var "nc"),   -- 245
      .jmp 248,   -- 246
      .fetchAdd "_" (Ref.at "puts" (.var "l")) (.lit 2),   -- 247
      .jmp 249,   -- 248
      .jmp 409,   -- 249
      .br (.eq (.var "op") (.lit 1)) 377,   -- 250
      .br (.eq (.var "top") (.lit 0)) 253,   -- 251
      .jmp 376,   -- 252
      .assign "l" (.var "top"),   -- 253
      .load "nb" (Ref.at "below" (.var "l")),   -- 254
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 255
      .load "w" (Ref.at "waiters" (.var "l")),   -- 256
      .br (.eq (.var "w") (.lit 0)) 260,   -- 257
      .jmp 369,   -- 258
      .jmp 260,   -- 259
      .load "cs" (Ref.at "current" .cpu),   -- 260
      .fetchAdd "_" (Ref.at "ep" (.var "cs")) (.lit 1),   -- 261
      .load "kc" (Ref.at "cls" (.var "l")),   -- 262
      .store (Ref.at "tchain" (.var "cs")) (.add (.var "kc") (.lit 1)),   -- 263
      .assign "b" (.add (.var "kc") (.lit 1)),   -- 264
      .prim "preempt_disable",   -- 265
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 266
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 267
      .br (.ne (.var "sv") (.var "tk")) 272,   -- 268
      .prim "pause",   -- 269
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 270
      .jmp 268,   -- 271
      .load "self" (Ref.at "current" .cpu),   -- 272
      .assign "ts" (.var "l"),   -- 273
      .assign "t" (.var "self"),   -- 274
      .load "i" (Ref.at "inh" (.var "ts")),   -- 275
      .br (.ne (.var "i") (.var "t")) 279,   -- 276
      .jmp 283,   -- 277
      .jmp 279,   -- 278
      .load "e" (Ref.at "tepri" (.var "ts")),   -- 279
      .xchg "_" (Ref.at "inh" (.var "ts")) (.sym "THREAD_NONE" 0),   -- 280
      .fetchAdd "_" (Ref.at "back" (.add (.mul (.var "t") (.lit 4)) (.var "e"))) (.lit 1),   -- 281
      .prim "lend_changed",   -- 282
      .load "tq" (Ref.at "lts" (.var "l")),   -- 283
      .br (.eq (.var "tq") (.sym "TURNSTILE_NONE" 0)) 287,   -- 284
      .assign "more" (.lit 0),   -- 285
      .jmp 360,   -- 286
      .assign "q" (.lit 0),   -- 287
      .load "t" (Ref.at "head" (.add (.mul (.var "tq") (.lit 4)) (.var "q"))),   -- 288
      .br (.eq (.var "t") (.sym "THREAD_NONE" 0)) 293,   -- 289
      .assign "q" (.add (.var "q") (.lit 1)),   -- 290
      .load "t" (Ref.at "head" (.add (.mul (.var "tq") (.lit 4)) (.var "q"))),   -- 291
      .jmp 289,   -- 292
      .load "n" (Ref.at "tnext" (.var "t")),   -- 293
      .load "pv" (Ref.at "tprev" (.var "t")),   -- 294
      .br (.eq (.var "pv") (.sym "THREAD_NONE" 0)) 298,   -- 295
      .store (Ref.at "head" (.add (.mul (.var "tq") (.lit 4)) (.var "q"))) (.var "n"),   -- 296
      .jmp 299,   -- 297
      .store (Ref.at "tnext" (.var "pv")) (.var "n"),   -- 298
      .br (.eq (.var "n") (.sym "THREAD_NONE" 0)) 302,   -- 299
      .store (Ref.at "tail" (.add (.mul (.var "tq") (.lit 4)) (.var "q"))) (.var "pv"),   -- 300
      .jmp 303,   -- 301
      .store (Ref.at "tprev" (.var "n")) (.var "pv"),   -- 302
      .xchg "_" (Ref.at "on" (.var "t")) (.sym "ADAPTIVE_NONE" 0),   -- 303
      .load "c" (Ref.at "cnt" (.var "tq")),   -- 304
      .store (Ref.at "cnt" (.var "tq")) (.sub (.var "c") (.lit 1)),   -- 305
      .br (.eq (.var "c") (.lit 1)) 311,   -- 306
      .store (Ref.at "lts" (.var "l")) (.sym "TURNSTILE_NONE" 0),   -- 307
      .store (Ref.at "sobj" (.var "tq")) (.sym "NULL" 0),   -- 308
      .assign "more" (.lit 0),   -- 309
      .jmp 359,   -- 310
      .load "m" (Ref.at "ts" (.var "t")),   -- 311
      .br (.eq (.var "m") (.var "tq")) 324,   -- 312
      .assign "wk" (.var "t"),   -- 313
      .load "t" (Ref.at "head" (.add (.mul (.var "tq") (.lit 4)) (.var "q"))),   -- 314
      .br (.eq (.var "t") (.sym "THREAD_NONE" 0)) 319,   -- 315
      .assign "q" (.add (.var "q") (.lit 1)),   -- 316
      .load "t" (Ref.at "head" (.add (.mul (.var "tq") (.lit 4)) (.var "q"))),   -- 317
      .jmp 315,   -- 318
      .load "m" (Ref.at "ts" (.var "t")),   -- 319
      .store (Ref.at "ts" (.var "wk")) (.var "m"),   -- 320
      .store (Ref.at "ts" (.var "t")) (.var "tq"),   -- 321
      .assign "t" (.var "wk"),   -- 322
      .jmp 324,   -- 323
      .assign "more" (.lit 1),   -- 324
      .assign "p" (.sym "NPRIO" 4),   -- 325
      .load "tq" (Ref.at "lts" (.var "l")),   -- 326
      .br (.eq (.var "tq") (.sym "TURNSTILE_NONE" 0)) 330,   -- 327
      .jmp 339,   -- 328
      .jmp 330,   -- 329
      .assign "q" (.lit 0),   -- 330
      .br (.lt (.var "q") (.var "p")) 339,   -- 331
      .load "h" (Ref.at "head" (.add (.mul (.var "tq") (.lit 4)) (.var "q"))),   -- 332
      .br (.ne (.var "h") (.sym "THREAD_NONE" 0)) 337,   -- 333
      .assign "p" (.var "q"),   -- 334
      .jmp 339,   -- 335
      .jmp 337,   -- 336
      .assign "q" (.add (.var "q") (.lit 1)),   -- 337
      .jmp 331,   -- 338
      .br (.lt (.var "p") (.sym "NPRIO" 4)) 359,   -- 339
      .load "i" (Ref.at "inh" (.var "ts")),   -- 340
      .br (.and (.ne (.var "i") (.sym "THREAD_NONE" 0)) (.ne (.var "i") (.var "t"))) 345,   -- 341
      .assign "ok" (.lit 0),   -- 342
      .jmp 358,   -- 343
      .jmp 345,   -- 344
      .br (.eq (.var "i") (.sym "THREAD_NONE" 0)) 350,   -- 345
      .fetchAdd "_" (Ref.at "lent" (.add (.mul (.var "t") (.lit 4)) (.var "p"))) (.lit 1),   -- 346
      .xchg "_" (Ref.at "tepri" (.var "ts")) (.var "p"),   -- 347
      .xchg "_" (Ref.at "inh" (.var "ts")) (.var "t"),   -- 348
      .jmp 356,   -- 349
      .load "e" (Ref.at "tepri" (.var "ts")),   -- 350
      .br (.lt (.var "p") (.var "e")) 356,   -- 351
      .fetchAdd "_" (Ref.at "lent" (.add (.mul (.var "t") (.lit 4)) (.var "p"))) (.lit 1),   -- 352
      .xchg "_" (Ref.at "tepri" (.var "ts")) (.var "p"),   -- 353
      .fetchAdd "_" (Ref.at "back" (.add (.mul (.var "t") (.lit 4)) (.var "e"))) (.lit 1),   -- 354
      .jmp 356,   -- 355
      .prim "lend_changed",   -- 356
      .assign "ok" (.lit 1),   -- 357
      .jmp 359,   -- 358
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 359
      .load "i" (Ref.at "inh" (.var "ts")),   -- 360
      .br (.ne (.var "i") (.sym "THREAD_NONE" 0)) 364,   -- 361
      .assign "more" (.lit 1),   -- 362
      .jmp 364,   -- 363
      .br (.eq (.var "more") (.lit 0)) 367,   -- 364
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 365
      .jmp 367,   -- 366
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 367
      .prim "preempt_enable",   -- 368
      .fetchAdd "_" (Ref.at "puts" (.var "l")) (.lit 2),   -- 369
      .assign "top" (.var "nb"),   -- 370
      .br (.eq (.var "nb") (.lit 0)) 374,   -- 371
      .assign "tc" (.lit 0),   -- 372
      .jmp 376,   -- 373
      .load "kc" (Ref.at "cls" (.var "nb")),   -- 374
      .assign "tc" (.add (.var "kc") (.lit 1)),   -- 375
      .jmp 409,   -- 376
      .br (.eq (.var "op") (.lit 2)) 382,   -- 377
      .load "self" (Ref.at "current" .cpu),   -- 378
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 2),   -- 379
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 380
      .jmp 409,   -- 381
      .br (.eq (.var "op") (.lit 3)) 396,   -- 382
      .br (.eq (.var "top") (.lit 0)) 395,   -- 383
      .load "self" (Ref.at "current" .cpu),   -- 384
      .xchg "_" (Ref.at "tchain" (.var "self")) (.lit 0),   -- 385
      .assign "q" (.lit 0),   -- 386
      .br (.lt (.var "q") (.lit 4)) 392,   -- 387
      .xchg "_" (Ref.at "lent" (.add (.mul (.var "self") (.lit 4)) (.var "q"))) (.lit 0),   -- 388
      .xchg "_" (Ref.at "back" (.add (.mul (.var "self") (.lit 4)) (.var "q"))) (.lit 0),   -- 389
      .assign "q" (.add (.var "q") (.lit 1)),   -- 390
      .jmp 387,   -- 391
      .choose "p" (.lit 4),   -- 392
      .xchg "_" (Ref.at "base" (.var "self")) (.var "p"),   -- 393
      .jmp 395,   -- 394
      .jmp 409,   -- 395
      .choose "rl" (.lit 3),   -- 396
      .assign "rl" (.add (.var "rl") (.lit 1)),   -- 397
      .load "rp" (Ref.at "puts" (.var "rl")),   -- 398
      .cas "rg" (Ref.at "gets" (.var "rl")) (.var "rp") (.add (.var "rp") (.lit 1)),   -- 399
      .br (.eq (.var "rg") (.var "rp")) 409,   -- 400
      .choose "hv" (.lit 6),   -- 401
      .xchg "_" (Ref.at "cls" (.var "rl")) (.var "hv"),   -- 402
      .xchg "_" (Ref.at "inh" (.var "rl")) (.sym "THREAD_NONE" 0),   -- 403
      .xchg "_" (Ref.at "waiters" (.var "rl")) (.lit 0),   -- 404
      .choose "hv" (.lit 3),   -- 405
      .xchg "_" (Ref.at "cls" (.var "rl")) (.var "hv"),   -- 406
      .xchg "_" (Ref.at "gets" (.var "rl")) (.var "rp"),   -- 407
      .jmp 409,   -- 408
      .jmp 5   -- 409
    ] := by
  decide

/-- The words the program stores plainly: the queue's, a thread's
turnstile, the CPU's record of the chain it blocks under and the
thread's `tchain`. Each but the last is written inside a chain
lock's section (the first exchange of a thread's own `ts` apart);
`tchain` is stored by a thread that holds no chain, after its
count's locked add and before its ticket's. Every other write is a
read-modify-write: the lock's words, the record's, the counts, `on`,
`ep`, `state`, and the test's own (`cls`, `gets`, `puts`). -/
def plainWords : List String :=
  ["lts", "sobj", "tnext", "tprev", "head", "tail", "tpri", "cnt", "ts", "blk", "tchain"]

set_option maxRecDepth 40000 in
theorem prog_storeKinds :
    prog.all (fun i => match i with
      | .store r _ => plainWords.contains r.name
      | _ => true) = true := by
  decide

end Concurrency.LendLock2
