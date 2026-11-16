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
        the caller's own lock only: alive.
    P2  b = adaptive_chain(l)           chainEnrol
          ep[self] += 1                 locked add, FIRST
          kc = cls[l]
          tchain[self] = kc + 1         plain store
          oc = kc + 1; b = kc + 1
        by a thread enrolled nowhere, holding no chain, on its way
        to block on `l` or to a contended release of it.
    P3  ch = adaptive_chain_asleep(o, l)   chainAsleep
          sc = tchain[o]                the record may be anyone's
          kc = cls[l]; mc = kc + 1      the walker's own lock
          ch = sc if mc < sc < ADAPTIVE_CHAIN_END, else 0
        the hop's chain, from the thread's record and never from
        the lock `l2` it was read as sleeping on, which may be dead.
        On 0 the walk returns: a refusal.

The walk's re-check under `ch` (the count and the `on` word read
again) is what the walker goes by. To be proved: at a pass, `ch` is
the chain of `l2`, the thread is asleep on `l2` in the enrolment
first read, and `l2` is alive while `ch` is held; and a chain is
asked for only above every chain held, whatever the record said
(the clamp).

Two things are not as PLAN's "G8s", (II), first had them, each for
the proofs' layers (PLAN.md, "G8t"; the commit before this listing
has the walk as specified, and its runs). The walk lets a hop's
chain go by the local `ch`, where (II) computes it again by P1 on
the lock the walk stands at, and whether it has one to let go is
`ch != 0` (zero at the walk's start), where the listing tests `x !=
l`: that a CPU releases the chain it holds, and all of it, is then
the first layer's, as in lendlock.lean, and does not wait for the
joining line. And P3 answers 0 where (II) clamps to the
lock above every chain, and the walk returns without a lock: the
joining line then needs no order of the classes of a thread read,
and there is no top lock to trust.

The test. As lendlock.lean's, with a reference around each use of a
lock and the nesting upward in CLASS (`tc`, the chain of the top
lock held, below `nc`, the new lock's), strictly: two locks of one
class are never held together. All locks begin alive with class 0.

Names new here: `kc` a class read, `cs` the thread in P2 and `oc`
the chain it answered, `sc` and `mc` P3's two chains, `nc` and `tc`
the test's chains, `u` the reference count read, `rl`, `rp`, `rg`,
`hv` the retirer's.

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
/-- One more than the last chain, printed ADAPTIVE_CHAIN_END: a word
at or above it is no chain. NOT the C's NSLEEPQ, which is the last
sleep-queue lock's own index and may be the last chain's. -/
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
locked add, then the chain into its `tchain` word, then the chain.
`oc` is the model's own name for the chain answered, beside `b`,
which the block path's `b = base[self]` writes over. -/
def chainEnrol (c lk : String) : Stmt :=
  .call s!"{c} = adaptive_chain({lk})" (seqs [
    .load "cs" (curOf .cpu),
    .fetchAdd "_" (epOf (.var "cs")) (.lit 1),
    .load "kc" (clsOf (.var lk)),
    .store (tchainOf (.var "cs")) chainE,
    .assign "oc" chainE,
    .assign c chainE])
/-- `ch = adaptive_chain_asleep(o, l)` (P3), by a walker enrolled on
its own lock `l`: the chain thread `o`'s record names if that is
above the walker's own chain and a chain, else 0, no chain. The
lock `o` sleeps on is not read. -/
def chainAsleep : Stmt :=
  .call "ch = adaptive_chain_asleep(o, l)" (seqs [
    .load "sc" (tchainOf (.var "o")),
    .load "kc" (clsOf (.var "l")),
    .assign "mc" chainE,
    .ite (.and (.lt (.var "mc") (.var "sc")) (.lt (.var "sc") (.sym "ADAPTIVE_CHAIN_END" NTOP)))
      (.assign "ch" (.var "sc"))
      (.assign "ch" (.lit 0))])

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

/-- The hop's chain let go: the chain P3 answered, still in `ch`
(nothing writes it between), and never read again from the lock.
`ch` is 0 until the walk has a hop's chain. -/
def dropHop : Stmt :=
  .ite (.ne (.var "ch") (.lit 0)) (chainRelease "ch") .skip

/-- `lend_walk(l, p)`: the caller is enrolled on `l` at level
`p` and holds `l`'s chain lock. -/
def walk : Stmt := .block (seqs [
  .assign "x" (.var "l"),
  .assign "ch" (.lit 0),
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
theorem prog_length : prog.length = 412 := by decide

set_option maxRecDepth 40000 in
theorem prog_eq : prog =
    [
      .xchg "_" (Ref.at "current" .cpu) (.add .cpu (.lit 1)),   -- 0
      .xchg "_" (Ref.at "state" (.add .cpu (.lit 1))) (.lit 1),   -- 1
      .xchg "_" (Ref.at "ts" (.add .cpu (.lit 1))) (.add .cpu (.lit 1)),   -- 2
      .choose "p" (.lit 4),   -- 3
      .xchg "_" (Ref.at "base" (.add .cpu (.lit 1))) (.var "p"),   -- 4
      .br .tt 412,   -- 5
      .choose "op" (.lit 5),   -- 6
      .br (.eq (.var "op") (.lit 0)) 251,   -- 7
      .choose "l" (.lit 3),   -- 8
      .assign "l" (.add (.var "l") (.lit 1)),   -- 9
      .fetchAdd "u" (Ref.at "gets" (.var "l")) (.lit 2),   -- 10
      .br (.eq (.mod (.var "u") (.lit 2)) (.lit 0)) 250,   -- 11
      .load "kc" (Ref.at "cls" (.var "l")),   -- 12
      .assign "nc" (.add (.var "kc") (.lit 1)),   -- 13
      .br (.lt (.var "tc") (.var "nc")) 248,   -- 14
      .assign "me" .cpu,   -- 15
      .load "self" (Ref.at "current" (.var "me")),   -- 16
      .br .tt 244,   -- 17
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 18
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 22,   -- 19
      .jmp 244,   -- 20
      .jmp 22,   -- 21
      .load "st" (Ref.at "state" (.var "old")),   -- 22
      .br (.eq (.var "st") (.sym "THREAD_RUNNING" 1)) 26,   -- 23
      .prim "pause",   -- 24
      .jmp 243,   -- 25
      .load "cs" (Ref.at "current" .cpu),   -- 26
      .fetchAdd "_" (Ref.at "ep" (.var "cs")) (.lit 1),   -- 27
      .load "kc" (Ref.at "cls" (.var "l")),   -- 28
      .store (Ref.at "tchain" (.var "cs")) (.add (.var "kc") (.lit 1)),   -- 29
      .assign "oc" (.add (.var "kc") (.lit 1)),   -- 30
      .assign "b" (.add (.var "kc") (.lit 1)),   -- 31
      .prim "preempt_disable",   -- 32
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 33
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 34
      .br (.ne (.var "sv") (.var "tk")) 39,   -- 35
      .prim "pause",   -- 36
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 37
      .jmp 35,   -- 38
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 1),   -- 39
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 40
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 46,   -- 41
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 42
      .prim "preempt_enable",   -- 43
      .jmp 244,   -- 44
      .jmp 243,   -- 45
      .load "self" (Ref.at "current" .cpu),   -- 46
      .xchg "_" (Ref.at "on" (.var "self")) (.var "l"),   -- 47
      .fetchAdd "_" (Ref.at "ep" (.var "self")) (.lit 1),   -- 48
      .assign "ts" (.var "l"),   -- 49
      .assign "t" (.var "self"),   -- 50
      .load "i" (Ref.at "inh" (.var "ts")),   -- 51
      .br (.ne (.var "i") (.var "t")) 55,   -- 52
      .jmp 59,   -- 53
      .jmp 55,   -- 54
      .load "e" (Ref.at "tepri" (.var "ts")),   -- 55
      .xchg "_" (Ref.at "inh" (.var "ts")) (.sym "THREAD_NONE" 0),   -- 56
      .fetchAdd "_" (Ref.at "back" (.add (.mul (.var "t") (.lit 4)) (.var "e"))) (.lit 1),   -- 57
      .prim "lend_changed",   -- 58
      .load "b" (Ref.at "base" (.var "self")),   -- 59
      .assign "q" (.lit 0),   -- 60
      .br (.lt (.var "q") (.var "b")) 70,   -- 61
      .load "bk" (Ref.at "back" (.add (.mul (.var "t") (.lit 4)) (.var "q"))),   -- 62
      .load "ln" (Ref.at "lent" (.add (.mul (.var "t") (.lit 4)) (.var "q"))),   -- 63
      .br (.ne (.var "bk") (.var "ln")) 68,   -- 64
      .assign "r" (.var "q"),   -- 65
      .jmp 71,   -- 66
      .jmp 68,   -- 67
      .assign "q" (.add (.var "q") (.lit 1)),   -- 68
      .jmp 61,   -- 69
      .assign "r" (.var "b"),   -- 70
      .assign "p" (.var "r"),   -- 71
      .load "tq" (Ref.at "lts" (.var "l")),   -- 72
      .br (.eq (.var "tq") (.sym "TURNSTILE_NONE" 0)) 78,   -- 73
      .load "tq" (Ref.at "ts" (.var "self")),   -- 74
      .store (Ref.at "lts" (.var "l")) (.var "tq"),   -- 75
      .store (Ref.at "sobj" (.var "tq")) (.var "l"),   -- 76
      .jmp 78,   -- 77
      .store (Ref.at "tnext" (.var "self")) (.sym "THREAD_NONE" 0),   -- 78
      .load "tl" (Ref.at "tail" (.add (.mul (.var "tq") (.lit 4)) (.var "p"))),   -- 79
      .store (Ref.at "tprev" (.var "self")) (.var "tl"),   -- 80
      .br (.eq (.var "tl") (.sym "THREAD_NONE" 0)) 84,   -- 81
      .store (Ref.at "head" (.add (.mul (.var "tq") (.lit 4)) (.var "p"))) (.var "self"),   -- 82
      .jmp 85,   -- 83
      .store (Ref.at "tnext" (.var "tl")) (.var "self"),   -- 84
      .store (Ref.at "tail" (.add (.mul (.var "tq") (.lit 4)) (.var "p"))) (.var "self"),   -- 85
      .store (Ref.at "tpri" (.var "self")) (.var "p"),   -- 86
      .load "c" (Ref.at "cnt" (.var "tq")),   -- 87
      .store (Ref.at "cnt" (.var "tq")) (.add (.var "c") (.lit 1)),   -- 88
      .prim "turnstile_count",   -- 89
      .assign "x" (.var "l"),   -- 90
      .assign "ch" (.lit 0),   -- 91
      .br .tt 232,   -- 92
      .load "o" (Ref.at "owner" (.var "x")),   -- 93
      .br (.eq (.var "o") (.sym "THREAD_NONE" 0)) 97,   -- 94
      .load "o" (Ref.at "inh" (.var "x")),   -- 95
      .jmp 97,   -- 96
      .br (.eq (.var "o") (.sym "THREAD_NONE" 0)) 104,   -- 97
      .br (.ne (.var "ch") (.lit 0)) 102,   -- 98
      .fetchAdd "_" (Ref.at "lk_owner" (.var "ch")) (.lit 1),   -- 99
      .prim "preempt_enable",   -- 100
      .jmp 102,   -- 101
      .jmp 232,   -- 102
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
      .br (.ne (.var "ch") (.lit 0)) 173,   -- 169
      .fetchAdd "_" (Ref.at "lk_owner" (.var "ch")) (.lit 1),   -- 170
      .prim "preempt_enable",   -- 171
      .jmp 173,   -- 172
      .br (.eq (.var "l2") (.sym "ADAPTIVE_NONE" 0)) 176,   -- 173
      .jmp 232,   -- 174
      .jmp 176,   -- 175
      .load "sc" (Ref.at "tchain" (.var "o")),   -- 176
      .load "kc" (Ref.at "cls" (.var "l")),   -- 177
      .assign "mc" (.add (.var "kc") (.lit 1)),   -- 178
      .br (.and (.lt (.var "mc") (.var "sc")) (.lt (.var "sc") (.sym "ADAPTIVE_CHAIN_END" 4))) 182,   -- 179
      .assign "ch" (.var "sc"),   -- 180
      .jmp 183,   -- 181
      .assign "ch" (.lit 0),   -- 182
      .br (.eq (.var "ch") (.lit 0)) 186,   -- 183
      .jmp 232,   -- 184
      .jmp 186,   -- 185
      .prim "preempt_disable",   -- 186
      .fetchAdd "tk" (Ref.at "lk_next" (.var "ch")) (.lit 1),   -- 187
      .load "sv" (Ref.at "lk_owner" (.var "ch")),   -- 188
      .br (.ne (.var "sv") (.var "tk")) 193,   -- 189
      .prim "pause",   -- 190
      .load "sv" (Ref.at "lk_owner" (.var "ch")),   -- 191
      .jmp 189,   -- 192
      .load "ml" (Ref.at "on" (.var "o")),   -- 193
      .load "e1" (Ref.at "ep" (.var "o")),   -- 194
      .br (.or (.ne (.var "e1") (.var "e0")) (.ne (.var "ml") (.var "l2"))) 200,   -- 195
      .fetchAdd "_" (Ref.at "lk_owner" (.var "ch")) (.lit 1),   -- 196
      .prim "preempt_enable",   -- 197
      .jmp 232,   -- 198
      .jmp 200,   -- 199
      .load "q" (Ref.at "tpri" (.var "o")),   -- 200
      .br (.lt (.var "p") (.var "q")) 203,   -- 201
      .jmp 206,   -- 202
      .fetchAdd "_" (Ref.at "lk_owner" (.var "ch")) (.lit 1),   -- 203
      .prim "preempt_enable",   -- 204
      .jmp 232,   -- 205
      .load "tq" (Ref.at "lts" (.var "l2")),   -- 206
      .load "q" (Ref.at "tpri" (.var "o")),   -- 207
      .br (.eq (.var "q") (.var "p")) 211,   -- 208
      .jmp 230,   -- 209
      .jmp 211,   -- 210
      .load "n" (Ref.at "tnext" (.var "o")),   -- 211
      .load "pv" (Ref.at "tprev" (.var "o")),   -- 212
      .br (.eq (.var "pv") (.sym "THREAD_NONE" 0)) 216,   -- 213
      .store (Ref.at "head" (.add (.mul (.var "tq") (.lit 4)) (.var "q"))) (.var "n"),   -- 214
      .jmp 217,   -- 215
      .store (Ref.at "tnext" (.var "pv")) (.var "n"),   -- 216
      .br (.eq (.var "n") (.sym "THREAD_NONE" 0)) 220,   -- 217
      .store (Ref.at "tail" (.add (.mul (.var "tq") (.lit 4)) (.var "q"))) (.var "pv"),   -- 218
      .jmp 221,   -- 219
      .store (Ref.at "tprev" (.var "n")) (.var "pv"),   -- 220
      .store (Ref.at "tnext" (.var "o")) (.sym "THREAD_NONE" 0),   -- 221
      .load "tl" (Ref.at "tail" (.add (.mul (.var "tq") (.lit 4)) (.var "p"))),   -- 222
      .store (Ref.at "tprev" (.var "o")) (.var "tl"),   -- 223
      .br (.eq (.var "tl") (.sym "THREAD_NONE" 0)) 227,   -- 224
      .store (Ref.at "head" (.add (.mul (.var "tq") (.lit 4)) (.var "p"))) (.var "o"),   -- 225
      .jmp 228,   -- 226
      .store (Ref.at "tnext" (.var "tl")) (.var "o"),   -- 227
      .store (Ref.at "tail" (.add (.mul (.var "tq") (.lit 4)) (.var "p"))) (.var "o"),   -- 228
      .store (Ref.at "tpri" (.var "o")) (.var "p"),   -- 229
      .assign "x" (.var "l2"),   -- 230
      .jmp 92,   -- 231
      .load "kc" (Ref.at "cls" (.var "l")),   -- 232
      .assign "ch" (.add (.var "kc") (.lit 1)),   -- 233
      .store (Ref.at "blk" .cpu) (.var "ch"),   -- 234
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 0),   -- 235
      .fetchAdd "_" (Ref.at "lk_owner" (.var "ch")) (.lit 1),   -- 236
      .load "st2" (Ref.at "state" (.var "self")),   -- 237
      .br (.eq (.var "st2") (.lit 0)) 242,   -- 238
      .prim "pause",   -- 239
      .load "st2" (Ref.at "state" (.var "self")),   -- 240
      .jmp 238,   -- 241
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 242
      .jmp 17,   -- 243
      .xchg "_" (Ref.at "below" (.var "l")) (.var "top"),   -- 244
      .assign "top" (.var "l"),   -- 245
      .assign "tc" (.var "nc"),   -- 246
      .jmp 249,   -- 247
      .fetchAdd "_" (Ref.at "puts" (.var "l")) (.lit 2),   -- 248
      .jmp 250,   -- 249
      .jmp 411,   -- 250
      .br (.eq (.var "op") (.lit 1)) 379,   -- 251
      .br (.eq (.var "top") (.lit 0)) 254,   -- 252
      .jmp 378,   -- 253
      .assign "l" (.var "top"),   -- 254
      .load "nb" (Ref.at "below" (.var "l")),   -- 255
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 256
      .load "w" (Ref.at "waiters" (.var "l")),   -- 257
      .br (.eq (.var "w") (.lit 0)) 261,   -- 258
      .jmp 371,   -- 259
      .jmp 261,   -- 260
      .load "cs" (Ref.at "current" .cpu),   -- 261
      .fetchAdd "_" (Ref.at "ep" (.var "cs")) (.lit 1),   -- 262
      .load "kc" (Ref.at "cls" (.var "l")),   -- 263
      .store (Ref.at "tchain" (.var "cs")) (.add (.var "kc") (.lit 1)),   -- 264
      .assign "oc" (.add (.var "kc") (.lit 1)),   -- 265
      .assign "b" (.add (.var "kc") (.lit 1)),   -- 266
      .prim "preempt_disable",   -- 267
      .fetchAdd "tk" (Ref.at "lk_next" (.var "b")) (.lit 1),   -- 268
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 269
      .br (.ne (.var "sv") (.var "tk")) 274,   -- 270
      .prim "pause",   -- 271
      .load "sv" (Ref.at "lk_owner" (.var "b")),   -- 272
      .jmp 270,   -- 273
      .load "self" (Ref.at "current" .cpu),   -- 274
      .assign "ts" (.var "l"),   -- 275
      .assign "t" (.var "self"),   -- 276
      .load "i" (Ref.at "inh" (.var "ts")),   -- 277
      .br (.ne (.var "i") (.var "t")) 281,   -- 278
      .jmp 285,   -- 279
      .jmp 281,   -- 280
      .load "e" (Ref.at "tepri" (.var "ts")),   -- 281
      .xchg "_" (Ref.at "inh" (.var "ts")) (.sym "THREAD_NONE" 0),   -- 282
      .fetchAdd "_" (Ref.at "back" (.add (.mul (.var "t") (.lit 4)) (.var "e"))) (.lit 1),   -- 283
      .prim "lend_changed",   -- 284
      .load "tq" (Ref.at "lts" (.var "l")),   -- 285
      .br (.eq (.var "tq") (.sym "TURNSTILE_NONE" 0)) 289,   -- 286
      .assign "more" (.lit 0),   -- 287
      .jmp 362,   -- 288
      .assign "q" (.lit 0),   -- 289
      .load "t" (Ref.at "head" (.add (.mul (.var "tq") (.lit 4)) (.var "q"))),   -- 290
      .br (.eq (.var "t") (.sym "THREAD_NONE" 0)) 295,   -- 291
      .assign "q" (.add (.var "q") (.lit 1)),   -- 292
      .load "t" (Ref.at "head" (.add (.mul (.var "tq") (.lit 4)) (.var "q"))),   -- 293
      .jmp 291,   -- 294
      .load "n" (Ref.at "tnext" (.var "t")),   -- 295
      .load "pv" (Ref.at "tprev" (.var "t")),   -- 296
      .br (.eq (.var "pv") (.sym "THREAD_NONE" 0)) 300,   -- 297
      .store (Ref.at "head" (.add (.mul (.var "tq") (.lit 4)) (.var "q"))) (.var "n"),   -- 298
      .jmp 301,   -- 299
      .store (Ref.at "tnext" (.var "pv")) (.var "n"),   -- 300
      .br (.eq (.var "n") (.sym "THREAD_NONE" 0)) 304,   -- 301
      .store (Ref.at "tail" (.add (.mul (.var "tq") (.lit 4)) (.var "q"))) (.var "pv"),   -- 302
      .jmp 305,   -- 303
      .store (Ref.at "tprev" (.var "n")) (.var "pv"),   -- 304
      .xchg "_" (Ref.at "on" (.var "t")) (.sym "ADAPTIVE_NONE" 0),   -- 305
      .load "c" (Ref.at "cnt" (.var "tq")),   -- 306
      .store (Ref.at "cnt" (.var "tq")) (.sub (.var "c") (.lit 1)),   -- 307
      .br (.eq (.var "c") (.lit 1)) 313,   -- 308
      .store (Ref.at "lts" (.var "l")) (.sym "TURNSTILE_NONE" 0),   -- 309
      .store (Ref.at "sobj" (.var "tq")) (.sym "NULL" 0),   -- 310
      .assign "more" (.lit 0),   -- 311
      .jmp 361,   -- 312
      .load "m" (Ref.at "ts" (.var "t")),   -- 313
      .br (.eq (.var "m") (.var "tq")) 326,   -- 314
      .assign "wk" (.var "t"),   -- 315
      .load "t" (Ref.at "head" (.add (.mul (.var "tq") (.lit 4)) (.var "q"))),   -- 316
      .br (.eq (.var "t") (.sym "THREAD_NONE" 0)) 321,   -- 317
      .assign "q" (.add (.var "q") (.lit 1)),   -- 318
      .load "t" (Ref.at "head" (.add (.mul (.var "tq") (.lit 4)) (.var "q"))),   -- 319
      .jmp 317,   -- 320
      .load "m" (Ref.at "ts" (.var "t")),   -- 321
      .store (Ref.at "ts" (.var "wk")) (.var "m"),   -- 322
      .store (Ref.at "ts" (.var "t")) (.var "tq"),   -- 323
      .assign "t" (.var "wk"),   -- 324
      .jmp 326,   -- 325
      .assign "more" (.lit 1),   -- 326
      .assign "p" (.sym "NPRIO" 4),   -- 327
      .load "tq" (Ref.at "lts" (.var "l")),   -- 328
      .br (.eq (.var "tq") (.sym "TURNSTILE_NONE" 0)) 332,   -- 329
      .jmp 341,   -- 330
      .jmp 332,   -- 331
      .assign "q" (.lit 0),   -- 332
      .br (.lt (.var "q") (.var "p")) 341,   -- 333
      .load "h" (Ref.at "head" (.add (.mul (.var "tq") (.lit 4)) (.var "q"))),   -- 334
      .br (.ne (.var "h") (.sym "THREAD_NONE" 0)) 339,   -- 335
      .assign "p" (.var "q"),   -- 336
      .jmp 341,   -- 337
      .jmp 339,   -- 338
      .assign "q" (.add (.var "q") (.lit 1)),   -- 339
      .jmp 333,   -- 340
      .br (.lt (.var "p") (.sym "NPRIO" 4)) 361,   -- 341
      .load "i" (Ref.at "inh" (.var "ts")),   -- 342
      .br (.and (.ne (.var "i") (.sym "THREAD_NONE" 0)) (.ne (.var "i") (.var "t"))) 347,   -- 343
      .assign "ok" (.lit 0),   -- 344
      .jmp 360,   -- 345
      .jmp 347,   -- 346
      .br (.eq (.var "i") (.sym "THREAD_NONE" 0)) 352,   -- 347
      .fetchAdd "_" (Ref.at "lent" (.add (.mul (.var "t") (.lit 4)) (.var "p"))) (.lit 1),   -- 348
      .xchg "_" (Ref.at "tepri" (.var "ts")) (.var "p"),   -- 349
      .xchg "_" (Ref.at "inh" (.var "ts")) (.var "t"),   -- 350
      .jmp 358,   -- 351
      .load "e" (Ref.at "tepri" (.var "ts")),   -- 352
      .br (.lt (.var "p") (.var "e")) 358,   -- 353
      .fetchAdd "_" (Ref.at "lent" (.add (.mul (.var "t") (.lit 4)) (.var "p"))) (.lit 1),   -- 354
      .xchg "_" (Ref.at "tepri" (.var "ts")) (.var "p"),   -- 355
      .fetchAdd "_" (Ref.at "back" (.add (.mul (.var "t") (.lit 4)) (.var "e"))) (.lit 1),   -- 356
      .jmp 358,   -- 357
      .prim "lend_changed",   -- 358
      .assign "ok" (.lit 1),   -- 359
      .jmp 361,   -- 360
      .cas "wo" (Ref.at "state" (.var "t")) (.lit 0) (.lit 3),   -- 361
      .load "i" (Ref.at "inh" (.var "ts")),   -- 362
      .br (.ne (.var "i") (.sym "THREAD_NONE" 0)) 366,   -- 363
      .assign "more" (.lit 1),   -- 364
      .jmp 366,   -- 365
      .br (.eq (.var "more") (.lit 0)) 369,   -- 366
      .xchg "_" (Ref.at "waiters" (.var "l")) (.lit 0),   -- 367
      .jmp 369,   -- 368
      .fetchAdd "_" (Ref.at "lk_owner" (.var "b")) (.lit 1),   -- 369
      .prim "preempt_enable",   -- 370
      .fetchAdd "_" (Ref.at "puts" (.var "l")) (.lit 2),   -- 371
      .assign "top" (.var "nb"),   -- 372
      .br (.eq (.var "nb") (.lit 0)) 376,   -- 373
      .assign "tc" (.lit 0),   -- 374
      .jmp 378,   -- 375
      .load "kc" (Ref.at "cls" (.var "nb")),   -- 376
      .assign "tc" (.add (.var "kc") (.lit 1)),   -- 377
      .jmp 411,   -- 378
      .br (.eq (.var "op") (.lit 2)) 384,   -- 379
      .load "self" (Ref.at "current" .cpu),   -- 380
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 2),   -- 381
      .xchg "_" (Ref.at "state" (.var "self")) (.lit 1),   -- 382
      .jmp 411,   -- 383
      .br (.eq (.var "op") (.lit 3)) 398,   -- 384
      .br (.eq (.var "top") (.lit 0)) 397,   -- 385
      .load "self" (Ref.at "current" .cpu),   -- 386
      .xchg "_" (Ref.at "tchain" (.var "self")) (.lit 0),   -- 387
      .assign "q" (.lit 0),   -- 388
      .br (.lt (.var "q") (.lit 4)) 394,   -- 389
      .xchg "_" (Ref.at "lent" (.add (.mul (.var "self") (.lit 4)) (.var "q"))) (.lit 0),   -- 390
      .xchg "_" (Ref.at "back" (.add (.mul (.var "self") (.lit 4)) (.var "q"))) (.lit 0),   -- 391
      .assign "q" (.add (.var "q") (.lit 1)),   -- 392
      .jmp 389,   -- 393
      .choose "p" (.lit 4),   -- 394
      .xchg "_" (Ref.at "base" (.var "self")) (.var "p"),   -- 395
      .jmp 397,   -- 396
      .jmp 411,   -- 397
      .choose "rl" (.lit 3),   -- 398
      .assign "rl" (.add (.var "rl") (.lit 1)),   -- 399
      .load "rp" (Ref.at "puts" (.var "rl")),   -- 400
      .cas "rg" (Ref.at "gets" (.var "rl")) (.var "rp") (.add (.var "rp") (.lit 1)),   -- 401
      .br (.eq (.var "rg") (.var "rp")) 411,   -- 402
      .choose "hv" (.lit 6),   -- 403
      .xchg "_" (Ref.at "cls" (.var "rl")) (.var "hv"),   -- 404
      .xchg "_" (Ref.at "inh" (.var "rl")) (.sym "THREAD_NONE" 0),   -- 405
      .xchg "_" (Ref.at "waiters" (.var "rl")) (.lit 0),   -- 406
      .choose "hv" (.lit 3),   -- 407
      .xchg "_" (Ref.at "cls" (.var "rl")) (.var "hv"),   -- 408
      .xchg "_" (Ref.at "gets" (.var "rl")) (.var "rp"),   -- 409
      .jmp 411,   -- 410
      .jmp 5   -- 411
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
