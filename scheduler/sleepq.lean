-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Lang
import model.Sem
import model.Chain
import model.Tactics
import model.Count
import concurrency.corelock

/-!
# scheduler/sleepq.lean

Sleep queues (scheduler/sleepq.h; concurrency/INVARIANTS.md, "Sleep
queue"; PLAN.md, "Blocking across CPUs", decisions 12 and 15): the
program, emitted as scheduler/sleepq.c by sleepq_gen.lean, and its
invariant. One doubly linked list per sleepq lock (`nxt`, `prv`, the
head and tail words), each thread carrying its channel (`wca`, `wcb`),
its lock index (`sqi`) and its mark; the core lock is
concurrency/corelock.lean's, inlined by `call`.

The model's abstractions: the channel hash (`sleepq_index`, sleepq.h)
is one function of the channel into the locks, the first word modulo
the test's NQ; `sched_wake` is its BLOCKED-to-WAKING compare-and-swap;
the block (`sleepq_block`, sleepq_prims.h) publishes BLOCKED, serves
the lock, as the switch's finish does, and spins until the state leaves
BLOCKED; the callout's arm and cancel are prims, its function being a
kick (the test's kicks stand for it and for a signal's sender); the
user word's read through the non-faulting site may fail, and the
signal test may answer either way (`choose`).

The invariant (below): each CPU's own facts by pc (`LocOK`), what it
reads of the shared words (`GlobOK`), the lock holder's view of its
list mid-helper (`HoldOK`), and the shared clauses (`Cross`: the lists,
the threads on and off them, the tickets), stated over each CPU's
`view`, the values other CPUs' clauses read of it. The step theorem is
in scheduler/sleepq_frame.lean, sleepq_list.lean, sleepq_step.lean and
sleepq_w1..3.lean, the theorems in sleepq_inv.lean;
scheduler/sleepq_sim.py checks the same clauses on executions.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Scheduler.Sleepq
open Model

/-! ## Constants and words -/

def BLOCKED : Nat := 0
def RUNNING : Nat := 1
def WAKING  : Nat := 3
/-- Threads are 1..NTH in the test, one per CPU. -/
def NTH : Nat := 4
/-- Locks are 1..NQ in the test (NSLEEPQ in the C). -/
def NQ : Nat := 2

def NONE : Expr := .sym "THREAD_NONE" 0
def WOKEN : Expr := .sym "SLEEPQ_WOKEN" 1
def TIMEOUT : Nat := 2
def INTR : Expr := .sym "SLEEPQ_INTR" 3
def AGAIN : Expr := .sym "SLEEPQ_AGAIN" 4
def FAULT : Expr := .sym "SLEEPQ_FAULT" 5

def v (x : String) : Expr := .var x

def headOf (q : Expr) : Ref := Ref.at "head" q
def tailOf (q : Expr) : Ref := Ref.at "tail" q
def nxtOf (t : Expr) : Ref := Ref.at "nxt" t
def prvOf (t : Expr) : Ref := Ref.at "prv" t
def wcaOf (t : Expr) : Ref := Ref.at "wca" t
def wcbOf (t : Expr) : Ref := Ref.at "wcb" t
def sqiOf (t : Expr) : Ref := Ref.at "sqi" t
def markOf (t : Expr) : Ref := Ref.at "mark" t
def stateOf (t : Expr) : Ref := Ref.at "state" t
def curOf (c : Expr) : Ref := Ref.at "current" c
def blkOf (c : Expr) : Ref := Ref.at "blk" c
def lkNext (q : Expr) : Ref := Ref.at "lk_next" q
def lkOwner (q : Expr) : Ref := Ref.at "lk_owner" q
/-- A kernel word a waiter compares, and a user word. -/
def kwOf (w : Expr) : Ref := Ref.at "kw" w
def uwOf (w : Expr) : Ref := Ref.at "uw" w

/-- A statement list as a sequence. -/
def seqs : List Stmt → Stmt
  | [] => .skip
  | [s] => s
  | s :: r => .seq s (seqs r)

/-! ## The program -/

/-- The sleep-queue lock `q`, concurrency/corelock.lean inlined. -/
def lockAcq (q tk sv : String) : Stmt :=
  .call s!"corelock_acquire(SQ_LOCK({q}))" (Concurrency.CoreLock.acquire (lkNext (v q)) (lkOwner (v q)) tk sv)
def lockRel (q : String) : Stmt :=
  .call s!"corelock_release(SQ_LOCK({q}))" (Concurrency.CoreLock.release (lkOwner (v q)))

/-- `q = sleepq_index(c)`, sleepq.h's hash, trusted: a function of the
channel into 1..NSLEEPQ. The model's is the first word modulo NQ, which
is one such function; the proofs use only that it is one. -/
def index (q c : String) : Stmt :=
  .call s!"{q} = sleepq_index({c})" (.assign q (.add (.mod (v s!"{c}.a") (.lit NQ)) (.lit 1)))

/-- `enqueue(eq, et)`: under lock `eq`, append `et`. -/
def enqueue : Stmt := seqs [
  .store (nxtOf (v "et")) NONE,
  .load "tl" (tailOf (v "eq")),
  .store (prvOf (v "et")) (v "tl"),
  .ite (.eq (v "tl") NONE)
    (.store (headOf (v "eq")) (v "et"))
    (.store (nxtOf (v "tl")) (v "et")),
  .store (tailOf (v "eq")) (v "et")]

def callEnqueue (q t : String) : Stmt :=
  .seq (.ghost (.seq (.assign "eq" (v q)) (.assign "et" (v t)))) (.call s!"enqueue({q}, {t})" enqueue)

/-- `unlink(uq, ut)`: under lock `uq`, take `ut`, which is on the list,
off it. -/
def unlink : Stmt := seqs [
  .load "p" (prvOf (v "ut")),
  .load "nx" (nxtOf (v "ut")),
  .ite (.eq (v "p") NONE)
    (.store (headOf (v "uq")) (v "nx"))
    (.store (nxtOf (v "p")) (v "nx")),
  .ite (.eq (v "nx") NONE)
    (.store (tailOf (v "uq")) (v "p"))
    (.store (prvOf (v "nx")) (v "p")),
  .store (nxtOf (v "ut")) NONE,
  .store (prvOf (v "ut")) NONE]

def callUnlink (q t : String) : Stmt :=
  .seq (.ghost (.seq (.assign "uq" (v q)) (.assign "ut" (v t)))) (.call s!"unlink({q}, {t})" unlink)

/-- Return the first eligible waiter under the bucket lock. The
mask test may answer either way in the safety proof. Zero disables
filtering for kernel wakes and both shares of requeue. -/
def nextOn : Stmt := .block (seqs [
  .load "nc" (headOf (v "nq")),
  .«while» (.ne (v "nc") NONE) (seqs [
    .load "wa" (wcaOf (v "nc")),
    .load "wb" (wcbOf (v "nc")),
    .call "eligible = mask == 0 || (nc->futex_bitset & mask) != 0" (.choose "eligible" (.lit 2)),
    .ite (.and (.eq (v "wa") (v "c.a"))
               (.and (.eq (v "wb") (v "c.b")) (.ne (v "eligible") (.lit 0))))
      .ret
      (.load "nc" (nxtOf (v "nc")))])])

def callNextOn (q mask : String) : Stmt :=
  .seq (.ghost (.assign "nq" (v q))) (.call s!"nc = next_on({q}, c, {mask})" nextOn)

/-- `sched_wake(dt)`, abstracted as in concurrency/turnstile.lean: the
BLOCKED -> WAKING exchange. -/
def schedWake (t : String) : Stmt := .call s!"sched_wake({t})" (.cas "wo" (stateOf (v t)) (.lit BLOCKED) (.lit WAKING))

/-- `dequeue_wake(dq, dt, reason)`: under lock `dq`, take `dt` off with
the reason and make it runnable. -/
def dequeueWake : Stmt := seqs [
  callUnlink "dq" "dt",
  .store (markOf (v "dt")) (v "reason"),
  .xchg "_" (sqiOf (v "dt")) (.lit 0),
  schedWake "dt"]

def callDequeueWake (q t : String) : Stmt :=
  .seq (.ghost (.seq (.assign "dq" (v q)) (.seq (.assign "dt" (v t)) (.assign "reason" WOKEN))))
    (.call s!"dequeue_wake({q}, {t}, SLEEPQ_WOKEN)" dequeueWake)

/-- The same with the reason the thread's mark already holds: a
requeue's end of a wait that a kick in flight has marked (PLAN.md,
X12a (ii)). The store of the mark writes the value read under the
lock, which no other CPU changes while the thread is on the list. -/
def callDequeueWakeMk (q t : String) : Stmt :=
  .seq (.ghost (.seq (.assign "dq" (v q)) (.seq (.assign "dt" (v t)) (.assign "reason" (v "mk")))))
    (.call s!"dequeue_wake({q}, {t}, mk)" dequeueWake)

/-- `schedule(SCHED_BLOCK)` with the queue's lock held and recorded,
abstracted as in concurrency/turnstile.lean: publish BLOCKED, serve the
lock (the thread switched to does, scheduler/loop.lean's finish), sleep
until a waker moves the state off BLOCKED, run again. -/
def schedBlock : Stmt := seqs [
  .xchg "_" (stateOf (v "t")) (.lit BLOCKED),
  .fetchAdd "_" (lkOwner (v "i")) (.lit 1),
  .load "st2" (stateOf (v "t")),
  .«while» (.eq (v "st2") (.lit BLOCKED))
    (.seq (.prim "pause") (.load "st2" (stateOf (v "t")))),
  .xchg "_" (stateOf (v "t")) (.lit RUNNING)]

/-- `r = sleepq_wait_any(c, word, uaddr, expected, ticks, flags)`: block
the calling thread on channel `c` unless the kernel word (or the user
word, read through the non-faulting site) differs from `expected`, a
mark is already set, or (interruptible) a signal is pending. -/
def wait : Stmt := .block (seqs [
  .load "t" (curOf .cpu),
  index "i" "c",
  .store (markOf (v "t")) (.lit 0),
  .ite (.lt (.lit 0) (v "ticks")) (.prim "sleepq_arm") .skip,
  lockAcq "i" "tk" "sv",
  .assign "r" (.lit 0),
  .ite (.ne (v "word") (.sym "NULL" 0))
    (.seq (.load "kv" (kwOf (v "word")))
          (.ite (.ne (v "kv") (v "expected")) (.assign "r" AGAIN) .skip))
    (.ite (.ne (v "uaddr") (.lit 0))
      (.seq (.call "fault = sleepq_sample(&uv, uaddr, check)"
               (.seq (.choose "fault" (.lit 2))
                     (.ite (.eq (v "fault") (.lit 0)) (.load "uv" (uwOf (v "uaddr"))) .skip)))
            (.ite (.ne (v "fault") (.lit 0)) (.assign "r" FAULT)
              (.ite (.ne (v "uv") (v "expected")) (.assign "r" AGAIN) .skip)))
      .skip),
  .ite (.eq (v "r") (.lit 0))
    (seqs [
      .store (wcaOf (v "t")) (v "c.a"),
      .store (wcbOf (v "t")) (v "c.b"),
      .xchg "_" (sqiOf (v "t")) (v "i"),
      .load "mark" (markOf (v "t")),
      .assign "sig" (.lit 0),
      .ite (.and (.eq (v "mark") (.lit 0)) (.eq (v "flags") (.lit 0)))
        (.call "sig = proc_signal_ready()" (.choose "sig" (.lit 2)))
        .skip,
      .ite (.or (.ne (v "mark") (.lit 0)) (.ne (v "sig") (.lit 0)))
        (.seq (.xchg "_" (sqiOf (v "t")) (.lit 0))
              (.ite (.ne (v "mark") (.lit 0)) (.assign "r" (v "mark")) (.assign "r" INTR)))
        .skip])
    .skip,
  .ite (.ne (v "r") (.lit 0))
    (seqs [lockRel "i", .ite (.lt (.lit 0) (v "ticks")) (.prim "sleepq_disarm") .skip, .ret])
    .skip,
  callEnqueue "i" "t",
  .store (blkOf .cpu) (v "i"),
  .call "sleepq_block()" schedBlock,
  .ite (.lt (.lit 0) (v "ticks")) (.prim "sleepq_disarm") .skip,
  .load "r" (markOf (v "t"))])

/-- `woken = sleepq_wake_mask_locked(c, n, mask)`: under c's lock, wake up to `n`
threads waiting on `c`, oldest first. -/
def wakeLocked : Stmt := seqs [
  index "i" "c",
  .assign "woken" (.lit 0),
  .assign "more" (.lit 1),
  .«while» (.ne (v "more") (.lit 0)) (seqs [
    .assign "nc" NONE,
    .ite (.lt (v "woken") (v "n")) (callNextOn "i" "mask") .skip,
    .ite (.ne (v "nc") NONE)
      (.seq (callDequeueWake "i" "nc") (.assign "woken" (.add (v "woken") (.lit 1))))
      (.assign "more" (.lit 0))])]

/-- `sleepq_acquire(c)` and `sleepq_release(c)`: c's lock. -/
def sqAcquire : Stmt := .seq (index "i" "c") (lockAcq "i" "tk" "sv")
def sqRelease : Stmt := .seq (index "i" "c") (lockRel "i")

/-- `woken = sleepq_wake_mask(c, n, mask)`. -/
def wake : Stmt := seqs [
  .call "sleepq_acquire(c)" sqAcquire,
  .call "woken = sleepq_wake_mask_locked(c, n, mask)" wakeLocked,
  .call "sleepq_release(c)" sqRelease]

/-- The move share between distinct channels, after the wake share. -/
def moveWaiters : Stmt := seqs [
  .assign "more" (.lit 1),
  .«while» (.ne (v "more") (.lit 0)) (seqs [
    .assign "nc" NONE,
    .ite (.lt (.lit 0) (v "nmove")) (callNextOn "i" "0") .skip,
    .ite (.ne (v "nc") NONE)
      (seqs [
        .fence,
        .load "mk" (markOf (v "nc")),
        .ite (.ne (v "mk") (.lit 0))
          (callDequeueWakeMk "i" "nc")
          (seqs [
            .ite (.ne (v "i") (v "j"))
              (seqs [callUnlink "i" "nc", callEnqueue "j" "nc", .xchg "_" (sqiOf (v "nc")) (v "j")])
              .skip,
            .call "sleepq_move_key(nc, d, batch)" (.store (wcaOf (v "nc")) (v "d.a")),
            .store (wcbOf (v "nc")) (v "d.b")]),
        .assign "nmove" (.sub (v "nmove") (.lit 1)),
        .assign "done" (.add (v "done") (.lit 1))])
      (.assign "more" (.lit 0))])]

/-- The move share of a requeue from a channel to itself: called with
the source lock held after the wake share, it counts the waiters left
on the channel, up to `nmove`, and moves none. Each matching waiter
stays where it is, one whose kick is in flight included. It writes no
shared word. -/
def countMore : Cond := .and (.ne (v "nc") NONE) (.lt (v "moved") (v "nmove"))

def countOne : Stmt := seqs [
  .load "wa" (wcaOf (v "nc")),
  .load "wb" (wcbOf (v "nc")),
  .ite (.and (.eq (v "wa") (v "c.a")) (.eq (v "wb") (v "c.b")))
    (.assign "moved" (.add (v "moved") (.lit 1))) .skip,
  .load "nc" (nxtOf (v "nc"))]

def countSame : Stmt := seqs [
  .load "nc" (headOf (v "i")),
  .assign "moved" (.lit 0),
  .«while» countMore countOne,
  .assign "done" (.add (v "done") (v "moved"))]

/-- `done = sleepq_requeue(c, d, nwake, nmove)`: under both locks, in
index order, wake up to `nwake` threads waiting on `c`, then the move
share (`move`): up to `nmove` more. -/
def requeueBody (move : Stmt) : Stmt := seqs [
  .ghost (.assign "n" (v "nwake")),
  .call "done = sleepq_wake_mask_locked(c, nwake, 0)" wakeLocked,
  .ghost (.assign "done" (v "woken")),
  move]

def withBuckets (body : Stmt) : Stmt := seqs [
  index "i" "c",
  index "j" "d",
  .ite (.lt (v "i") (v "j"))
    (.seq (.assign "lo" (v "i")) (.assign "hi" (v "j")))
    (.seq (.assign "lo" (v "j")) (.assign "hi" (v "i"))),
  lockAcq "lo" "tk" "sv",
  .ite (.ne (v "hi") (v "lo")) (lockAcq "hi" "tk2" "sv2") .skip,
  body,
  .ite (.ne (v "hi") (v "lo")) (lockRel "hi") .skip,
  lockRel "lo"]

def requeueWith (move : Stmt) : Stmt := withBuckets (requeueBody move)

/-- The requeue the kernel runs, the one term the test below calls
and sleepq_gen.lean prints. The move share is by the full channel
key, both words, since different channels can share a lock: to the
same channel the count (`countSame`), to another the move
(`moveWaiters`). Between distinct channels a thread whose mark is
set is not moved
(2026-11-15; PLAN.md, X12a (ii); X11c's (3)(a)): a kick is in flight
for it, a timeout's or a signal's, and the requeue ends its wait with
the mark it has, counting it as one of the `nmove`. So once a
thread's mark is set its index changes only by its own publication,
by one requeue that read the mark before the kick set it, and by a
dequeue, and the kick's loop goes round at most twice
(scheduler/sleepq_kick_sim.py). The mark is read after a fence: the
loop goes round with the last move's channel stores pending, and a
kick's compare-and-swap writes the mark under no lock, so the read
is made with nothing pending (scheduler/sleepq_tso.lean). -/
def movement : Stmt :=
  .ite (.and (.eq (v "c.a") (v "d.a")) (.eq (v "c.b") (v "d.b"))) countSame moveWaiters

def requeue : Stmt := requeueWith movement

/-- Failed checks unlock without entering either list operation.
    The successful branch is exactly the ordinary critical section. -/
def conditional : Stmt := withBuckets (seqs [
  .call "done = sleepq_compare(batch)" (.choose "done" (.lit (2^64))),
  .ite (.eq (v "done") (.lit 0)) (requeueBody movement) .skip])

def conditionalProg : List Instr := compile conditional 0

/-- `sleepq_kick(kt, reason)`: end `kt`'s wait, if it is in one: set the
mark, then look for it under the lock its `sq_idx` names, again if a
requeue moved it between the read and the lock. Found there with no
mark, it is in a later wait, which cleared the mark when it began: the
kick was for a wait that has ended, and it leaves this one alone. -/
def kick : Stmt := .block (seqs [
  .cas "old" (markOf (v "kt")) (.lit 0) (v "kr"),
  .load "i" (sqiOf (v "kt")),
  .«while» (.ne (v "i") (.lit 0)) (seqs [
    lockAcq "i" "tk" "sv",
    .load "i2" (sqiOf (v "kt")),
    .ite (.eq (v "i2") (v "i"))
      (seqs [.load "mk" (markOf (v "kt")),
             .ite (.ne (v "mk") (.lit 0))
               (seqs [callUnlink "i" "kt", .xchg "_" (sqiOf (v "kt")) (.lit 0), schedWake "kt"])
               .skip,
             lockRel "i", .ret])
      .skip,
    lockRel "i",
    .load "i" (sqiOf (v "kt"))])])

/-- The once-per-CPU prologue: this CPU runs thread cpu + 1. -/
def initCpu : Stmt :=
  .seq (.xchg "_" (curOf .cpu) (.add .cpu (.lit 1)))
       (.xchg "_" (stateOf (.add .cpu (.lit 1))) (.lit RUNNING))

/-- What every CPU in the proof runs, forever: wait on a channel, by a
kernel word, a user word or neither; wake one; requeue from one to
another; or kick a thread, as a callout's timeout or a signal's sender
does. Channels are (a, b) with a, b in 0..1; the kernel and user words
are 1..2. -/
def test : Stmt :=
  .seq initCpu
  (.«while» .tt (seqs [
    .choose "op" (.lit 4),
    .choose "c.a" (.lit 2), .choose "c.b" (.lit 2),
    .ite (.eq (v "op") (.lit 0))
      (seqs [.choose "word" (.lit 3), .choose "uaddr" (.lit 3), .choose "expected" (.lit 2),
             .choose "ticks" (.lit 2), .choose "flags" (.lit 2),
             .call "r = sleepq_wait_any(c, word, uaddr, expected, ticks, flags)" wait])
      (.ite (.eq (v "op") (.lit 1))
        (seqs [.choose "n" (.lit 3), .call "woken = sleepq_wake_mask(c, n, mask)" wake])
        (.ite (.eq (v "op") (.lit 2))
          (seqs [.choose "d.a" (.lit 2), .choose "d.b" (.lit 2), .choose "nwake" (.lit 2),
                 .choose "nmove" (.lit 2), .call "done = sleepq_requeue(c, d, nwake, nmove)" requeue])
          (seqs [.choose "kt" (.lit NTH), .assign "kt" (.add (v "kt") (.lit 1)), .choose "kr" (.lit 2),
                 .assign "kr" (.add (v "kr") (.lit TIMEOUT)), .call "sleepq_kick(kt, kr)" kick])))]))

def prog : List Instr := compile test 0

/-- The program as a literal. -/
def progL : List Instr :=
[
    .xchg "_" (Ref.at "current" .cpu) (.add .cpu (.lit 1)),   -- 0
    .xchg "_" (Ref.at "state" (.add .cpu (.lit 1))) (.lit 1),   -- 1
    .br .tt 363,   -- 2
    .choose "op" (.lit 4),   -- 3
    .choose "c.a" (.lit 2),   -- 4
    .choose "c.b" (.lit 2),   -- 5
    .br (.eq (.var "op") (.lit 0)) 93,   -- 6
    .choose "word" (.lit 3),   -- 7
    .choose "uaddr" (.lit 3),   -- 8
    .choose "expected" (.lit 2),   -- 9
    .choose "ticks" (.lit 2),   -- 10
    .choose "flags" (.lit 2),   -- 11
    .load "t" (Ref.at "current" .cpu),   -- 12
    .assign "i" (.add (.mod (.var "c.a") (.lit 2)) (.lit 1)),   -- 13
    .store (Ref.at "mark" (.var "t")) (.lit 0),   -- 14
    .br (.lt (.lit 0) (.var "ticks")) 18,   -- 15
    .prim "sleepq_arm",   -- 16
    .jmp 18,   -- 17
    .prim "preempt_disable",   -- 18
    .fetchAdd "tk" (Ref.at "lk_next" (.var "i")) (.lit 1),   -- 19
    .load "sv" (Ref.at "lk_owner" (.var "i")),   -- 20
    .br (.ne (.var "sv") (.var "tk")) 25,   -- 21
    .prim "pause",   -- 22
    .load "sv" (Ref.at "lk_owner" (.var "i")),   -- 23
    .jmp 21,   -- 24
    .assign "r" (.lit 0),   -- 25
    .br (.ne (.var "word") (.sym "NULL" 0)) 32,   -- 26
    .load "kv" (Ref.at "kw" (.var "word")),   -- 27
    .br (.ne (.var "kv") (.var "expected")) 31,   -- 28
    .assign "r" (.sym "SLEEPQ_AGAIN" 4),   -- 29
    .jmp 31,   -- 30
    .jmp 44,   -- 31
    .br (.ne (.var "uaddr") (.lit 0)) 44,   -- 32
    .choose "fault" (.lit 2),   -- 33
    .br (.eq (.var "fault") (.lit 0)) 37,   -- 34
    .load "uv" (Ref.at "uw" (.var "uaddr")),   -- 35
    .jmp 37,   -- 36
    .br (.ne (.var "fault") (.lit 0)) 40,   -- 37
    .assign "r" (.sym "SLEEPQ_FAULT" 5),   -- 38
    .jmp 43,   -- 39
    .br (.ne (.var "uv") (.var "expected")) 43,   -- 40
    .assign "r" (.sym "SLEEPQ_AGAIN" 4),   -- 41
    .jmp 43,   -- 42
    .jmp 44,   -- 43
    .br (.eq (.var "r") (.lit 0)) 61,   -- 44
    .store (Ref.at "wca" (.var "t")) (.var "c.a"),   -- 45
    .store (Ref.at "wcb" (.var "t")) (.var "c.b"),   -- 46
    .xchg "_" (Ref.at "sqi" (.var "t")) (.var "i"),   -- 47
    .load "mark" (Ref.at "mark" (.var "t")),   -- 48
    .assign "sig" (.lit 0),   -- 49
    .br (.and (.eq (.var "mark") (.lit 0)) (.eq (.var "flags") (.lit 0))) 53,   -- 50
    .choose "sig" (.lit 2),   -- 51
    .jmp 53,   -- 52
    .br (.or (.ne (.var "mark") (.lit 0)) (.ne (.var "sig") (.lit 0))) 60,   -- 53
    .xchg "_" (Ref.at "sqi" (.var "t")) (.lit 0),   -- 54
    .br (.ne (.var "mark") (.lit 0)) 58,   -- 55
    .assign "r" (.var "mark"),   -- 56
    .jmp 59,   -- 57
    .assign "r" (.sym "SLEEPQ_INTR" 3),   -- 58
    .jmp 60,   -- 59
    .jmp 61,   -- 60
    .br (.ne (.var "r") (.lit 0)) 69,   -- 61
    .fetchAdd "_" (Ref.at "lk_owner" (.var "i")) (.lit 1),   -- 62
    .prim "preempt_enable",   -- 63
    .br (.lt (.lit 0) (.var "ticks")) 67,   -- 64
    .prim "sleepq_disarm",   -- 65
    .jmp 67,   -- 66
    .jmp 92,   -- 67
    .jmp 69,   -- 68
    .assign "eq" (.var "i"),   -- 69
    .assign "et" (.var "t"),   -- 70
    .store (Ref.at "nxt" (.var "et")) (.sym "THREAD_NONE" 0),   -- 71
    .load "tl" (Ref.at "tail" (.var "eq")),   -- 72
    .store (Ref.at "prv" (.var "et")) (.var "tl"),   -- 73
    .br (.eq (.var "tl") (.sym "THREAD_NONE" 0)) 77,   -- 74
    .store (Ref.at "head" (.var "eq")) (.var "et"),   -- 75
    .jmp 78,   -- 76
    .store (Ref.at "nxt" (.var "tl")) (.var "et"),   -- 77
    .store (Ref.at "tail" (.var "eq")) (.var "et"),   -- 78
    .store (Ref.at "blk" .cpu) (.var "i"),   -- 79
    .xchg "_" (Ref.at "state" (.var "t")) (.lit 0),   -- 80
    .fetchAdd "_" (Ref.at "lk_owner" (.var "i")) (.lit 1),   -- 81
    .load "st2" (Ref.at "state" (.var "t")),   -- 82
    .br (.eq (.var "st2") (.lit 0)) 87,   -- 83
    .prim "pause",   -- 84
    .load "st2" (Ref.at "state" (.var "t")),   -- 85
    .jmp 83,   -- 86
    .xchg "_" (Ref.at "state" (.var "t")) (.lit 1),   -- 87
    .br (.lt (.lit 0) (.var "ticks")) 91,   -- 88
    .prim "sleepq_disarm",   -- 89
    .jmp 91,   -- 90
    .load "r" (Ref.at "mark" (.var "t")),   -- 91
    .jmp 362,   -- 92
    .br (.eq (.var "op") (.lit 1)) 150,   -- 93
    .choose "n" (.lit 3),   -- 94
    .assign "i" (.add (.mod (.var "c.a") (.lit 2)) (.lit 1)),   -- 95
    .prim "preempt_disable",   -- 96
    .fetchAdd "tk" (Ref.at "lk_next" (.var "i")) (.lit 1),   -- 97
    .load "sv" (Ref.at "lk_owner" (.var "i")),   -- 98
    .br (.ne (.var "sv") (.var "tk")) 103,   -- 99
    .prim "pause",   -- 100
    .load "sv" (Ref.at "lk_owner" (.var "i")),   -- 101
    .jmp 99,   -- 102
    .assign "i" (.add (.mod (.var "c.a") (.lit 2)) (.lit 1)),   -- 103
    .assign "woken" (.lit 0),   -- 104
    .assign "more" (.lit 1),   -- 105
    .br (.ne (.var "more") (.lit 0)) 146,   -- 106
    .assign "nc" (.sym "THREAD_NONE" 0),   -- 107
    .br (.lt (.var "woken") (.var "n")) 121,   -- 108
    .assign "nq" (.var "i"),   -- 109
    .load "nc" (Ref.at "head" (.var "nq")),   -- 110
    .br (.ne (.var "nc") (.sym "THREAD_NONE" 0)) 120,   -- 111
    .load "wa" (Ref.at "wca" (.var "nc")),   -- 112
    .load "wb" (Ref.at "wcb" (.var "nc")),   -- 113
    .choose "eligible" (.lit 2),   -- 114
    .br (.and (.eq (.var "wa") (.var "c.a")) (.and (.eq (.var "wb") (.var "c.b")) (.ne (.var "eligible") (.lit 0)))) 118,   -- 115
    .jmp 120,   -- 116
    .jmp 119,   -- 117
    .load "nc" (Ref.at "nxt" (.var "nc")),   -- 118
    .jmp 111,   -- 119
    .jmp 121,   -- 120
    .br (.ne (.var "nc") (.sym "THREAD_NONE" 0)) 144,   -- 121
    .assign "dq" (.var "i"),   -- 122
    .assign "dt" (.var "nc"),   -- 123
    .assign "reason" (.sym "SLEEPQ_WOKEN" 1),   -- 124
    .assign "uq" (.var "dq"),   -- 125
    .assign "ut" (.var "dt"),   -- 126
    .load "p" (Ref.at "prv" (.var "ut")),   -- 127
    .load "nx" (Ref.at "nxt" (.var "ut")),   -- 128
    .br (.eq (.var "p") (.sym "THREAD_NONE" 0)) 132,   -- 129
    .store (Ref.at "head" (.var "uq")) (.var "nx"),   -- 130
    .jmp 133,   -- 131
    .store (Ref.at "nxt" (.var "p")) (.var "nx"),   -- 132
    .br (.eq (.var "nx") (.sym "THREAD_NONE" 0)) 136,   -- 133
    .store (Ref.at "tail" (.var "uq")) (.var "p"),   -- 134
    .jmp 137,   -- 135
    .store (Ref.at "prv" (.var "nx")) (.var "p"),   -- 136
    .store (Ref.at "nxt" (.var "ut")) (.sym "THREAD_NONE" 0),   -- 137
    .store (Ref.at "prv" (.var "ut")) (.sym "THREAD_NONE" 0),   -- 138
    .store (Ref.at "mark" (.var "dt")) (.var "reason"),   -- 139
    .xchg "_" (Ref.at "sqi" (.var "dt")) (.lit 0),   -- 140
    .cas "wo" (Ref.at "state" (.var "dt")) (.lit 0) (.lit 3),   -- 141
    .assign "woken" (.add (.var "woken") (.lit 1)),   -- 142
    .jmp 145,   -- 143
    .assign "more" (.lit 0),   -- 144
    .jmp 106,   -- 145
    .assign "i" (.add (.mod (.var "c.a") (.lit 2)) (.lit 1)),   -- 146
    .fetchAdd "_" (Ref.at "lk_owner" (.var "i")) (.lit 1),   -- 147
    .prim "preempt_enable",   -- 148
    .jmp 362,   -- 149
    .br (.eq (.var "op") (.lit 2)) 319,   -- 150
    .choose "d.a" (.lit 2),   -- 151
    .choose "d.b" (.lit 2),   -- 152
    .choose "nwake" (.lit 2),   -- 153
    .choose "nmove" (.lit 2),   -- 154
    .assign "i" (.add (.mod (.var "c.a") (.lit 2)) (.lit 1)),   -- 155
    .assign "j" (.add (.mod (.var "d.a") (.lit 2)) (.lit 1)),   -- 156
    .br (.lt (.var "i") (.var "j")) 161,   -- 157
    .assign "lo" (.var "i"),   -- 158
    .assign "hi" (.var "j"),   -- 159
    .jmp 163,   -- 160
    .assign "lo" (.var "j"),   -- 161
    .assign "hi" (.var "i"),   -- 162
    .prim "preempt_disable",   -- 163
    .fetchAdd "tk" (Ref.at "lk_next" (.var "lo")) (.lit 1),   -- 164
    .load "sv" (Ref.at "lk_owner" (.var "lo")),   -- 165
    .br (.ne (.var "sv") (.var "tk")) 170,   -- 166
    .prim "pause",   -- 167
    .load "sv" (Ref.at "lk_owner" (.var "lo")),   -- 168
    .jmp 166,   -- 169
    .br (.ne (.var "hi") (.var "lo")) 179,   -- 170
    .prim "preempt_disable",   -- 171
    .fetchAdd "tk2" (Ref.at "lk_next" (.var "hi")) (.lit 1),   -- 172
    .load "sv2" (Ref.at "lk_owner" (.var "hi")),   -- 173
    .br (.ne (.var "sv2") (.var "tk2")) 178,   -- 174
    .prim "pause",   -- 175
    .load "sv2" (Ref.at "lk_owner" (.var "hi")),   -- 176
    .jmp 174,   -- 177
    .jmp 179,   -- 178
    .assign "n" (.var "nwake"),   -- 179
    .assign "i" (.add (.mod (.var "c.a") (.lit 2)) (.lit 1)),   -- 180
    .assign "woken" (.lit 0),   -- 181
    .assign "more" (.lit 1),   -- 182
    .br (.ne (.var "more") (.lit 0)) 223,   -- 183
    .assign "nc" (.sym "THREAD_NONE" 0),   -- 184
    .br (.lt (.var "woken") (.var "n")) 198,   -- 185
    .assign "nq" (.var "i"),   -- 186
    .load "nc" (Ref.at "head" (.var "nq")),   -- 187
    .br (.ne (.var "nc") (.sym "THREAD_NONE" 0)) 197,   -- 188
    .load "wa" (Ref.at "wca" (.var "nc")),   -- 189
    .load "wb" (Ref.at "wcb" (.var "nc")),   -- 190
    .choose "eligible" (.lit 2),   -- 191
    .br (.and (.eq (.var "wa") (.var "c.a")) (.and (.eq (.var "wb") (.var "c.b")) (.ne (.var "eligible") (.lit 0)))) 195,   -- 192
    .jmp 197,   -- 193
    .jmp 196,   -- 194
    .load "nc" (Ref.at "nxt" (.var "nc")),   -- 195
    .jmp 188,   -- 196
    .jmp 198,   -- 197
    .br (.ne (.var "nc") (.sym "THREAD_NONE" 0)) 221,   -- 198
    .assign "dq" (.var "i"),   -- 199
    .assign "dt" (.var "nc"),   -- 200
    .assign "reason" (.sym "SLEEPQ_WOKEN" 1),   -- 201
    .assign "uq" (.var "dq"),   -- 202
    .assign "ut" (.var "dt"),   -- 203
    .load "p" (Ref.at "prv" (.var "ut")),   -- 204
    .load "nx" (Ref.at "nxt" (.var "ut")),   -- 205
    .br (.eq (.var "p") (.sym "THREAD_NONE" 0)) 209,   -- 206
    .store (Ref.at "head" (.var "uq")) (.var "nx"),   -- 207
    .jmp 210,   -- 208
    .store (Ref.at "nxt" (.var "p")) (.var "nx"),   -- 209
    .br (.eq (.var "nx") (.sym "THREAD_NONE" 0)) 213,   -- 210
    .store (Ref.at "tail" (.var "uq")) (.var "p"),   -- 211
    .jmp 214,   -- 212
    .store (Ref.at "prv" (.var "nx")) (.var "p"),   -- 213
    .store (Ref.at "nxt" (.var "ut")) (.sym "THREAD_NONE" 0),   -- 214
    .store (Ref.at "prv" (.var "ut")) (.sym "THREAD_NONE" 0),   -- 215
    .store (Ref.at "mark" (.var "dt")) (.var "reason"),   -- 216
    .xchg "_" (Ref.at "sqi" (.var "dt")) (.lit 0),   -- 217
    .cas "wo" (Ref.at "state" (.var "dt")) (.lit 0) (.lit 3),   -- 218
    .assign "woken" (.add (.var "woken") (.lit 1)),   -- 219
    .jmp 222,   -- 220
    .assign "more" (.lit 0),   -- 221
    .jmp 183,   -- 222
    .assign "done" (.var "woken"),   -- 223
    .br (.and (.eq (.var "c.a") (.var "d.a")) (.eq (.var "c.b") (.var "d.b"))) 237,   -- 224
    .load "nc" (Ref.at "head" (.var "i")),   -- 225
    .assign "moved" (.lit 0),   -- 226
    .br (.and (.ne (.var "nc") (.sym "THREAD_NONE" 0)) (.lt (.var "moved") (.var "nmove"))) 235,   -- 227
    .load "wa" (Ref.at "wca" (.var "nc")),   -- 228
    .load "wb" (Ref.at "wcb" (.var "nc")),   -- 229
    .br (.and (.eq (.var "wa") (.var "c.a")) (.eq (.var "wb") (.var "c.b"))) 233,   -- 230
    .assign "moved" (.add (.var "moved") (.lit 1)),   -- 231
    .jmp 233,   -- 232
    .load "nc" (Ref.at "nxt" (.var "nc")),   -- 233
    .jmp 227,   -- 234
    .assign "done" (.add (.var "done") (.var "moved")),   -- 235
    .jmp 312,   -- 236
    .assign "more" (.lit 1),   -- 237
    .br (.ne (.var "more") (.lit 0)) 312,   -- 238
    .assign "nc" (.sym "THREAD_NONE" 0),   -- 239
    .br (.lt (.lit 0) (.var "nmove")) 253,   -- 240
    .assign "nq" (.var "i"),   -- 241
    .load "nc" (Ref.at "head" (.var "nq")),   -- 242
    .br (.ne (.var "nc") (.sym "THREAD_NONE" 0)) 252,   -- 243
    .load "wa" (Ref.at "wca" (.var "nc")),   -- 244
    .load "wb" (Ref.at "wcb" (.var "nc")),   -- 245
    .choose "eligible" (.lit 2),   -- 246
    .br (.and (.eq (.var "wa") (.var "c.a")) (.and (.eq (.var "wb") (.var "c.b")) (.ne (.var "eligible") (.lit 0)))) 250,   -- 247
    .jmp 252,   -- 248
    .jmp 251,   -- 249
    .load "nc" (Ref.at "nxt" (.var "nc")),   -- 250
    .jmp 243,   -- 251
    .jmp 253,   -- 252
    .br (.ne (.var "nc") (.sym "THREAD_NONE" 0)) 310,   -- 253
    .fence,   -- 254
    .load "mk" (Ref.at "mark" (.var "nc")),   -- 255
    .br (.ne (.var "mk") (.lit 0)) 278,   -- 256
    .assign "dq" (.var "i"),   -- 257
    .assign "dt" (.var "nc"),   -- 258
    .assign "reason" (.var "mk"),   -- 259
    .assign "uq" (.var "dq"),   -- 260
    .assign "ut" (.var "dt"),   -- 261
    .load "p" (Ref.at "prv" (.var "ut")),   -- 262
    .load "nx" (Ref.at "nxt" (.var "ut")),   -- 263
    .br (.eq (.var "p") (.sym "THREAD_NONE" 0)) 267,   -- 264
    .store (Ref.at "head" (.var "uq")) (.var "nx"),   -- 265
    .jmp 268,   -- 266
    .store (Ref.at "nxt" (.var "p")) (.var "nx"),   -- 267
    .br (.eq (.var "nx") (.sym "THREAD_NONE" 0)) 271,   -- 268
    .store (Ref.at "tail" (.var "uq")) (.var "p"),   -- 269
    .jmp 272,   -- 270
    .store (Ref.at "prv" (.var "nx")) (.var "p"),   -- 271
    .store (Ref.at "nxt" (.var "ut")) (.sym "THREAD_NONE" 0),   -- 272
    .store (Ref.at "prv" (.var "ut")) (.sym "THREAD_NONE" 0),   -- 273
    .store (Ref.at "mark" (.var "dt")) (.var "reason"),   -- 274
    .xchg "_" (Ref.at "sqi" (.var "dt")) (.lit 0),   -- 275
    .cas "wo" (Ref.at "state" (.var "dt")) (.lit 0) (.lit 3),   -- 276
    .jmp 307,   -- 277
    .br (.ne (.var "i") (.var "j")) 305,   -- 278
    .assign "uq" (.var "i"),   -- 279
    .assign "ut" (.var "nc"),   -- 280
    .load "p" (Ref.at "prv" (.var "ut")),   -- 281
    .load "nx" (Ref.at "nxt" (.var "ut")),   -- 282
    .br (.eq (.var "p") (.sym "THREAD_NONE" 0)) 286,   -- 283
    .store (Ref.at "head" (.var "uq")) (.var "nx"),   -- 284
    .jmp 287,   -- 285
    .store (Ref.at "nxt" (.var "p")) (.var "nx"),   -- 286
    .br (.eq (.var "nx") (.sym "THREAD_NONE" 0)) 290,   -- 287
    .store (Ref.at "tail" (.var "uq")) (.var "p"),   -- 288
    .jmp 291,   -- 289
    .store (Ref.at "prv" (.var "nx")) (.var "p"),   -- 290
    .store (Ref.at "nxt" (.var "ut")) (.sym "THREAD_NONE" 0),   -- 291
    .store (Ref.at "prv" (.var "ut")) (.sym "THREAD_NONE" 0),   -- 292
    .assign "eq" (.var "j"),   -- 293
    .assign "et" (.var "nc"),   -- 294
    .store (Ref.at "nxt" (.var "et")) (.sym "THREAD_NONE" 0),   -- 295
    .load "tl" (Ref.at "tail" (.var "eq")),   -- 296
    .store (Ref.at "prv" (.var "et")) (.var "tl"),   -- 297
    .br (.eq (.var "tl") (.sym "THREAD_NONE" 0)) 301,   -- 298
    .store (Ref.at "head" (.var "eq")) (.var "et"),   -- 299
    .jmp 302,   -- 300
    .store (Ref.at "nxt" (.var "tl")) (.var "et"),   -- 301
    .store (Ref.at "tail" (.var "eq")) (.var "et"),   -- 302
    .xchg "_" (Ref.at "sqi" (.var "nc")) (.var "j"),   -- 303
    .jmp 305,   -- 304
    .store (Ref.at "wca" (.var "nc")) (.var "d.a"),   -- 305
    .store (Ref.at "wcb" (.var "nc")) (.var "d.b"),   -- 306
    .assign "nmove" (.sub (.var "nmove") (.lit 1)),   -- 307
    .assign "done" (.add (.var "done") (.lit 1)),   -- 308
    .jmp 311,   -- 309
    .assign "more" (.lit 0),   -- 310
    .jmp 238,   -- 311
    .br (.ne (.var "hi") (.var "lo")) 316,   -- 312
    .fetchAdd "_" (Ref.at "lk_owner" (.var "hi")) (.lit 1),   -- 313
    .prim "preempt_enable",   -- 314
    .jmp 316,   -- 315
    .fetchAdd "_" (Ref.at "lk_owner" (.var "lo")) (.lit 1),   -- 316
    .prim "preempt_enable",   -- 317
    .jmp 362,   -- 318
    .choose "kt" (.lit 4),   -- 319
    .assign "kt" (.add (.var "kt") (.lit 1)),   -- 320
    .choose "kr" (.lit 2),   -- 321
    .assign "kr" (.add (.var "kr") (.lit 2)),   -- 322
    .cas "old" (Ref.at "mark" (.var "kt")) (.lit 0) (.var "kr"),   -- 323
    .load "i" (Ref.at "sqi" (.var "kt")),   -- 324
    .br (.ne (.var "i") (.lit 0)) 362,   -- 325
    .prim "preempt_disable",   -- 326
    .fetchAdd "tk" (Ref.at "lk_next" (.var "i")) (.lit 1),   -- 327
    .load "sv" (Ref.at "lk_owner" (.var "i")),   -- 328
    .br (.ne (.var "sv") (.var "tk")) 333,   -- 329
    .prim "pause",   -- 330
    .load "sv" (Ref.at "lk_owner" (.var "i")),   -- 331
    .jmp 329,   -- 332
    .load "i2" (Ref.at "sqi" (.var "kt")),   -- 333
    .br (.eq (.var "i2") (.var "i")) 358,   -- 334
    .load "mk" (Ref.at "mark" (.var "kt")),   -- 335
    .br (.ne (.var "mk") (.lit 0)) 354,   -- 336
    .assign "uq" (.var "i"),   -- 337
    .assign "ut" (.var "kt"),   -- 338
    .load "p" (Ref.at "prv" (.var "ut")),   -- 339
    .load "nx" (Ref.at "nxt" (.var "ut")),   -- 340
    .br (.eq (.var "p") (.sym "THREAD_NONE" 0)) 344,   -- 341
    .store (Ref.at "head" (.var "uq")) (.var "nx"),   -- 342
    .jmp 345,   -- 343
    .store (Ref.at "nxt" (.var "p")) (.var "nx"),   -- 344
    .br (.eq (.var "nx") (.sym "THREAD_NONE" 0)) 348,   -- 345
    .store (Ref.at "tail" (.var "uq")) (.var "p"),   -- 346
    .jmp 349,   -- 347
    .store (Ref.at "prv" (.var "nx")) (.var "p"),   -- 348
    .store (Ref.at "nxt" (.var "ut")) (.sym "THREAD_NONE" 0),   -- 349
    .store (Ref.at "prv" (.var "ut")) (.sym "THREAD_NONE" 0),   -- 350
    .xchg "_" (Ref.at "sqi" (.var "kt")) (.lit 0),   -- 351
    .cas "wo" (Ref.at "state" (.var "kt")) (.lit 0) (.lit 3),   -- 352
    .jmp 354,   -- 353
    .fetchAdd "_" (Ref.at "lk_owner" (.var "i")) (.lit 1),   -- 354
    .prim "preempt_enable",   -- 355
    .jmp 362,   -- 356
    .jmp 358,   -- 357
    .fetchAdd "_" (Ref.at "lk_owner" (.var "i")) (.lit 1),   -- 358
    .prim "preempt_enable",   -- 359
    .load "i" (Ref.at "sqi" (.var "kt")),   -- 360
    .jmp 325,   -- 361
    .jmp 2   -- 362
  ]

set_option maxRecDepth 16000 in
theorem prog_eq : prog = progL := by decide

/-! ## Roles by pc

The unlink sites (`load p` at 127: wake; 204: requeue's wake share; 262:
requeue's end of a marked thread's wait; 281: requeue's move; 339: kick) and the enqueue sites (the first store at 71:
wait; 295: requeue's move), at a step `k` of their bodies. -/

def unlAt (c : Cpu) (k : Nat) : Prop :=
  c.pc = 127 + k ∨ c.pc = 204 + k ∨ c.pc = 262 + k ∨ c.pc = 281 + k ∨ c.pc = 339 + k
def enqAt (c : Cpu) (k : Nat) : Prop := c.pc = 71 + k ∨ c.pc = 295 + k

/-- The thread `ut` is still on `uq`'s list. -/
def unlPre (c : Cpu) : Prop := unlAt c 0 ∨ unlAt c 1 ∨ unlAt c 2 ∨ unlAt c 3 ∨ unlAt c 5
/-- `ut` is off the chain; the tail or the next node's back link may
still name it. -/
def unlMid (c : Cpu) : Prop := unlAt c 4 ∨ unlAt c 6 ∨ unlAt c 7 ∨ unlAt c 9
/-- `ut` is off, the list whole again. -/
def unlDone (c : Cpu) : Prop := unlAt c 8 ∨ unlAt c 10 ∨ unlAt c 11
/-- `et` is not yet on `eq`'s list. -/
def enqPre (c : Cpu) : Prop := enqAt c 0 ∨ enqAt c 1 ∨ enqAt c 2 ∨ enqAt c 3 ∨ enqAt c 4 ∨ enqAt c 6
/-- `et` is the last node; the tail word is the old last. -/
def enqPost (c : Cpu) : Prop := enqAt c 5 ∨ enqAt c 7

/-- A dequeuer between taking `ut` off the list and the wake: wake's,
requeue's two (its wake share's, and its end of a marked thread's
wait), kick's. -/
def pending (c : Cpu) : Prop :=
  c.pc = 131 ∨ (133 ≤ c.pc ∧ c.pc ≤ 141) ∨ c.pc = 208 ∨ (210 ≤ c.pc ∧ c.pc ≤ 218) ∨
  c.pc = 266 ∨ (268 ≤ c.pc ∧ c.pc ≤ 276) ∨ c.pc = 343 ∨ (345 ≤ c.pc ∧ c.pc ≤ 352)
/-- A requeue between taking `nc` off `i`'s list and linking it on `j`'s. -/
def transit (c : Cpu) : Prop := c.pc = 285 ∨ (287 ≤ c.pc ∧ c.pc ≤ 299) ∨ c.pc = 301
/-- A requeue's moved thread on `j`'s list, its `sq_idx` still `i`. -/
def sqiLag (c : Cpu) : Prop := c.pc = 300 ∨ c.pc = 302 ∨ c.pc = 303
/-- A next_on's scan, and its result before the dequeue or move takes
it: `nc` is on the list or none. -/
def scanning (c : Cpu) : Prop :=
  (110 ≤ c.pc ∧ c.pc ≤ 126) ∨ (187 ≤ c.pc ∧ c.pc ≤ 203) ∨ (242 ≤ c.pc ∧ c.pc ≤ 261) ∨
  (278 ≤ c.pc ∧ c.pc ≤ 280)

/-- The ticket slots. Slot 1: the one lock of wait, wake and kick, and
requeue's lower one; slot 2: requeue's higher one when they differ. -/
def lk1 (c : Cpu) : Nat := if 163 ≤ c.pc ∧ c.pc ≤ 318 then c.l "lo" else c.l "i"
def held1 (c : Cpu) : Prop :=
  (20 ≤ c.pc ∧ c.pc ≤ 62) ∨ (69 ≤ c.pc ∧ c.pc ≤ 81) ∨ (98 ≤ c.pc ∧ c.pc ≤ 147) ∨
  (165 ≤ c.pc ∧ c.pc ≤ 316) ∨ (328 ≤ c.pc ∧ c.pc ≤ 354) ∨ c.pc = 358
def crit1 (c : Cpu) : Prop :=
  (25 ≤ c.pc ∧ c.pc ≤ 62) ∨ (69 ≤ c.pc ∧ c.pc ≤ 81) ∨ (103 ≤ c.pc ∧ c.pc ≤ 147) ∨
  (170 ≤ c.pc ∧ c.pc ≤ 316) ∨ (333 ≤ c.pc ∧ c.pc ≤ 354) ∨ c.pc = 358
/-- The spin's test with the owner word just read. -/
def fresh1 (c : Cpu) : Prop :=
  c.pc = 21 ∨ c.pc = 24 ∨ c.pc = 99 ∨ c.pc = 102 ∨ c.pc = 166 ∨ c.pc = 169 ∨ c.pc = 329 ∨ c.pc = 332
def held2 (c : Cpu) : Prop := (173 ≤ c.pc ∧ c.pc ≤ 313) ∧ c.l "hi" ≠ c.l "lo"
def crit2 (c : Cpu) : Prop := (178 ≤ c.pc ∧ c.pc ≤ 313) ∧ c.l "hi" ≠ c.l "lo"
def fresh2 (c : Cpu) : Prop := c.pc = 174 ∨ c.pc = 177

/-- The waiter's section in which its `sq_idx` names its lock and it is
not yet on the list. -/
def sqWin (c : Cpu) : Prop :=
  (48 ≤ c.pc ∧ c.pc ≤ 54) ∨ ((c.pc = 60 ∨ c.pc = 61) ∧ c.l "r" = 0) ∨ (69 ≤ c.pc ∧ c.pc ≤ 75) ∨ c.pc = 77
/-- A dequeuer's or mover's section from `ut` off its list to its
`sq_idx` written. -/
def utWin (c : Cpu) : Prop := unlMid c ∨ unlDone c ∨ pending c ∨ transit c ∨ sqiLag c
/-- The waiter has read no mark and will sleep unless a signal stops it
first: from here a kick must find it. -/
def ph1 (c : Cpu) : Prop :=
  (49 ≤ c.pc ∧ c.pc ≤ 53 ∧ c.l "mark" = 0) ∨ ((c.pc = 60 ∨ c.pc = 61) ∧ c.l "r" = 0) ∨
  (69 ≤ c.pc ∧ c.pc ≤ 75) ∨ c.pc = 77
/-- A kick that will look for its thread under a lock: before its read
of `sq_idx`, with a lock index to take, or holding it with a mark seen. -/
def kicking (c : Cpu) : Prop :=
  ((324 ≤ c.pc ∧ c.pc ≤ 352) ∨ (358 ≤ c.pc ∧ c.pc ≤ 361)) ∧
  (c.pc = 325 ∨ c.pc = 361 → c.l "i" ≠ 0) ∧ (c.pc = 336 → c.l "mk" ≠ 0)

instance (c : Cpu) (k : Nat) : Decidable (unlAt c k) := by unfold unlAt; infer_instance
instance (c : Cpu) (k : Nat) : Decidable (enqAt c k) := by unfold enqAt; infer_instance
instance (c : Cpu) : Decidable (unlPre c) := by unfold unlPre; infer_instance
instance (c : Cpu) : Decidable (unlMid c) := by unfold unlMid; infer_instance
instance (c : Cpu) : Decidable (unlDone c) := by unfold unlDone; infer_instance
instance (c : Cpu) : Decidable (enqPre c) := by unfold enqPre; infer_instance
instance (c : Cpu) : Decidable (enqPost c) := by unfold enqPost; infer_instance
instance (c : Cpu) : Decidable (pending c) := by unfold pending; infer_instance
instance (c : Cpu) : Decidable (transit c) := by unfold transit; infer_instance
instance (c : Cpu) : Decidable (sqiLag c) := by unfold sqiLag; infer_instance
instance (c : Cpu) : Decidable (scanning c) := by unfold scanning; infer_instance
instance (c : Cpu) : Decidable (held1 c) := by unfold held1; infer_instance
instance (c : Cpu) : Decidable (crit1 c) := by unfold crit1; infer_instance
instance (c : Cpu) : Decidable (fresh1 c) := by unfold fresh1; infer_instance
instance (c : Cpu) : Decidable (held2 c) := by unfold held2; infer_instance
instance (c : Cpu) : Decidable (crit2 c) := by unfold crit2; infer_instance
instance (c : Cpu) : Decidable (fresh2 c) := by unfold fresh2; infer_instance
instance (c : Cpu) : Decidable (sqWin c) := by unfold sqWin; infer_instance
instance (c : Cpu) : Decidable (utWin c) := by unfold utWin; infer_instance
instance (c : Cpu) : Decidable (ph1 c) := by unfold ph1; infer_instance
instance (c : Cpu) : Decidable (kicking c) := by unfold kicking; infer_instance

/-! ## What other CPUs' clauses see of a CPU

Each field is the one value the shared clauses read, masked to 0 outside
the section that gives it meaning (a thread, a lock and a ticket are
never 0 where they are read), so a step that moves a CPU within its
section leaves its view, and every clause about other CPUs, alone. -/

structure View where
  /-- The lock whose tail word lags: an enqueue linked and not yet
  stored, an unlink of the last node relinked and not yet stored. -/
  tl : Nat
  /-- The node whose back link lags: an unlink relinked before it. -/
  pv : Nat
  /-- The thread taken off a list: pending its wake, or in transit. -/
  off : Nat
  /-- The thread in transit between two lists. -/
  trn : Nat
  /-- The moved thread whose `sq_idx` still names its old lock, and its
  new lock. -/
  lag : Nat
  lagJ : Nat
  /-- The thread whose `sq_idx` this CPU's section accounts for, and
  that lock. -/
  wv : Nat
  wq : Nat
  /-- This CPU's thread's phase in its wait: 1 committed and not yet
  linked; 2 linked, the lock held; 3 BLOCKED published, the lock held;
  4 asleep; 0 none of these. And its lock in phases 1 to 3. -/
  ph : Nat
  phQ : Nat
  /-- The thread a kick in flight is for. -/
  kk : Nat
  /-- The tickets: slot 1's lock and ticket, slot 2's. -/
  h1q : Nat
  h1t : Nat
  h2q : Nat
  h2t : Nat

def view (c : Cpu) : View where
  tl := if enqPost c then c.l "eq" else if unlMid c ∧ c.l "nx" = 0 then c.l "uq" else 0
  pv := if unlMid c then c.l "nx" else 0
  off := if pending c ∨ transit c then c.l "ut" else 0
  trn := if transit c then c.l "ut" else 0
  lag := if sqiLag c then c.l "ut" else 0
  lagJ := if sqiLag c then c.l "j" else 0
  wv := if sqWin c then c.l "t" else if utWin c then c.l "ut" else 0
  wq := if sqWin c then c.l "i" else if utWin c then c.l "uq" else 0
  ph := if ph1 c then 1 else if c.pc = 76 ∨ (78 ≤ c.pc ∧ c.pc ≤ 80) then 2 else if c.pc = 81 then 3
        else if 82 ≤ c.pc ∧ c.pc ≤ 86 then 4 else 0
  phQ := if ph1 c ∨ c.pc = 76 ∨ (78 ≤ c.pc ∧ c.pc ≤ 81) then c.l "i" else 0
  kk := if kicking c then c.l "kt" else 0
  h1q := if held1 c then lk1 c else 0
  h1t := if held1 c then c.l "tk" else 0
  h2q := if held2 c then c.l "hi" else 0
  h2t := if held2 c then c.l "tk2" else 0

/-! ## The invariant -/

/-- The per-CPU facts about its own locals, by pc. -/
structure LocOK (c : Cpu) : Prop where
  pcMax : c.pc ≤ 362
  dead : c.pc ≠ 68 ∧ c.pc ≠ 357
  /-- The channels are the test's. -/
  chanA : 5 ≤ c.pc → c.l "c.a" < 2
  chanB : 6 ≤ c.pc → c.l "c.b" < 2
  chanDa : 152 ≤ c.pc ∧ c.pc ≤ 318 → c.l "d.a" < 2
  chanDb : 153 ≤ c.pc ∧ c.pc ≤ 318 → c.l "d.b" < 2
  /-- The waiter is its CPU's thread, its lock the channel's. -/
  wT : 13 ≤ c.pc ∧ c.pc ≤ 92 → c.l "t" = c.id + 1
  wI : 14 ≤ c.pc ∧ c.pc ≤ 92 → c.l "i" = c.l "c.a" % 2 + 1
  kI : 96 ≤ c.pc ∧ c.pc ≤ 149 → c.l "i" = c.l "c.a" % 2 + 1
  rI : 156 ≤ c.pc ∧ c.pc ≤ 318 → c.l "i" = c.l "c.a" % 2 + 1
  rJ : 157 ≤ c.pc ∧ c.pc ≤ 318 → c.l "j" = c.l "d.a" % 2 + 1
  rLoHi : c.pc = 160 ∨ (163 ≤ c.pc ∧ c.pc ≤ 318) →
    (c.l "lo" = c.l "i" ∧ c.l "hi" = c.l "j" ∧ c.l "i" < c.l "j") ∨
    (c.l "lo" = c.l "j" ∧ c.l "hi" = c.l "i" ∧ ¬ c.l "i" < c.l "j")
  rLo1 : c.pc = 159 → c.l "lo" = c.l "i" ∧ c.l "i" < c.l "j"
  rLo2 : c.pc = 162 → c.l "lo" = c.l "j" ∧ ¬ c.l "i" < c.l "j"
  rLt : c.pc = 158 → c.l "i" < c.l "j"
  rGe : c.pc = 161 → ¬ c.l "i" < c.l "j"
  hl2 : (171 ≤ c.pc ∧ c.pc ≤ 178) ∨ c.pc = 313 → c.l "hi" ≠ c.l "lo"
  /-- The helpers' parameters. -/
  eW1 : 70 ≤ c.pc ∧ c.pc ≤ 78 → c.l "eq" = c.l "i"
  eW2 : 71 ≤ c.pc ∧ c.pc ≤ 78 → c.l "et" = c.l "t"
  eM1 : 294 ≤ c.pc ∧ c.pc ≤ 302 → c.l "eq" = c.l "j"
  eM2 : 295 ≤ c.pc ∧ c.pc ≤ 302 → c.l "et" = c.l "nc"
  uD1a : 126 ≤ c.pc ∧ c.pc ≤ 141 → c.l "uq" = c.l "i"
  uD1b : 127 ≤ c.pc ∧ c.pc ≤ 141 → c.l "ut" = c.l "nc"
  uD2a : 203 ≤ c.pc ∧ c.pc ≤ 218 → c.l "uq" = c.l "i"
  uD2b : 204 ≤ c.pc ∧ c.pc ≤ 218 → c.l "ut" = c.l "nc"
  uMa : 280 ≤ c.pc ∧ c.pc ≤ 303 → c.l "uq" = c.l "i"
  uMb : 281 ≤ c.pc ∧ c.pc ≤ 303 → c.l "ut" = c.l "nc"
  uD3a : 261 ≤ c.pc ∧ c.pc ≤ 276 → c.l "uq" = c.l "i"
  uD3b : 262 ≤ c.pc ∧ c.pc ≤ 276 → c.l "ut" = c.l "nc"
  dD3a : 258 ≤ c.pc ∧ c.pc ≤ 276 → c.l "dq" = c.l "i"
  dD3b : 259 ≤ c.pc ∧ c.pc ≤ 276 → c.l "dt" = c.l "nc"
  /-- The requeue's reason is the mark it read, and that was set. -/
  rs3 : 260 ≤ c.pc ∧ c.pc ≤ 274 → c.l "reason" = c.l "mk"
  mkNZ : 257 ≤ c.pc ∧ c.pc ≤ 274 → c.l "mk" ≠ 0
  /-- A requeue moves a thread only having read its mark clear. -/
  mk0 : 278 ≤ c.pc ∧ c.pc ≤ 306 → c.l "mk" = 0
  uKa : 338 ≤ c.pc ∧ c.pc ≤ 352 → c.l "uq" = c.l "i"
  uKb : 339 ≤ c.pc ∧ c.pc ≤ 352 → c.l "ut" = c.l "kt"
  dD1a : 123 ≤ c.pc ∧ c.pc ≤ 141 → c.l "dq" = c.l "i"
  dD1b : 124 ≤ c.pc ∧ c.pc ≤ 141 → c.l "dt" = c.l "nc"
  rs1 : 125 ≤ c.pc ∧ c.pc ≤ 139 → c.l "reason" = 1
  dD2a : 200 ≤ c.pc ∧ c.pc ≤ 218 → c.l "dq" = c.l "i"
  dD2b : 201 ≤ c.pc ∧ c.pc ≤ 218 → c.l "dt" = c.l "nc"
  rs2 : 202 ≤ c.pc ∧ c.pc ≤ 216 → c.l "reason" = 1
  nq : (110 ≤ c.pc ∧ c.pc ≤ 120) ∨ (187 ≤ c.pc ∧ c.pc ≤ 197) ∨ (242 ≤ c.pc ∧ c.pc ≤ 252) → c.l "nq" = c.l "i"
  ncZ : c.pc = 108 ∨ c.pc = 109 ∨ c.pc = 185 ∨ c.pc = 186 ∨ c.pc = 240 ∨ c.pc = 241 → c.l "nc" = 0
  scanNZ : (112 ≤ c.pc ∧ c.pc ≤ 118) ∨ (189 ≤ c.pc ∧ c.pc ≤ 195) ∨ (244 ≤ c.pc ∧ c.pc ≤ 250) → c.l "nc" ≠ 0
  ncNZ : (122 ≤ c.pc ∧ c.pc ≤ 141) ∨ (199 ≤ c.pc ∧ c.pc ≤ 218) ∨ (254 ≤ c.pc ∧ c.pc ≤ 306) → c.l "nc" ≠ 0
  rIJ : 279 ≤ c.pc ∧ c.pc ≤ 303 → c.l "i" ≠ c.l "j"
  /-- The kick's target, reason and lock. -/
  kT : 321 ≤ c.pc ∧ c.pc ≤ 361 → 1 ≤ c.l "kt" ∧ c.l "kt" ≤ NTH
  kTc : c.pc = 320 → c.l "kt" < NTH
  kR : 323 ≤ c.pc ∧ c.pc ≤ 361 → c.l "kr" ≠ 0
  kNZ : (326 ≤ c.pc ∧ c.pc ≤ 354) ∨ c.pc = 358 → c.l "i" ≠ 0
  kQ : (325 ≤ c.pc ∧ c.pc ≤ 354) ∨ (358 ≤ c.pc ∧ c.pc ≤ 361) → c.l "i" ≤ NQ
  kI2 : 335 ≤ c.pc ∧ c.pc ≤ 353 → c.l "i2" = c.l "i"
  /-- What a wait returns is a reason; none yet while it may block. -/
  rRet : c.pc = 57 ∨ c.pc = 59 ∨ (62 ≤ c.pc ∧ c.pc ≤ 67) ∨ c.pc = 92 → c.l "r" ≠ 0
  mk56 : c.pc = 56 → c.l "mark" ≠ 0
  r0 : 45 ≤ c.pc ∧ c.pc ≤ 55 → c.l "r" = 0
  /-- The branches the list helpers took. -/
  uP0 : unlAt c 3 ∨ unlAt c 4 → c.l "p" = 0
  uP1 : unlAt c 5 → c.l "p" ≠ 0
  uN0 : unlAt c 7 ∨ unlAt c 8 → c.l "nx" = 0
  uN1 : unlAt c 9 → c.l "nx" ≠ 0
  eT0 : enqAt c 4 ∨ enqAt c 5 → c.l "tl" = 0
  eT1 : enqAt c 6 → c.l "tl" ≠ 0

/-- What a CPU's facts read of the shared words: its `current`, its own
thread's words, what it read under its lock, its tickets. -/
structure GlobOK (g : Store) (c : Cpu) : Prop where
  cur : 1 ≤ c.pc → g "current" c.id = c.id + 1
  /-- The waiter's `sq_idx`, which only it writes until it is queued and
  asleep. -/
  wSqi : sqWin c ∨ c.pc = 76 ∨ (78 ≤ c.pc ∧ c.pc ≤ 81) → g "sqi" (c.l "t") = c.l "i"
  sqiRun : c.pc ≤ 47 ∨ (55 ≤ c.pc ∧ c.pc ≤ 59) ∨ (60 ≤ c.pc ∧ c.pc ≤ 67 ∧ c.l "r" ≠ 0) ∨ 87 ≤ c.pc →
    g "sqi" (c.id + 1) = 0
  /-- The thread's state, outside its sleep and on its way out. -/
  running : 2 ≤ c.pc → (c.pc ≤ 80 ∨ 88 ≤ c.pc) → g "state" (c.id + 1) = RUNNING
  awake : c.pc = 87 → g "state" (c.id + 1) = WAKING
  st2 : (c.pc = 83 ∨ c.pc = 86) → c.l "st2" ≠ BLOCKED → g "state" (c.id + 1) = WAKING
  /-- A woken thread's mark is its reason. -/
  markW : 87 ≤ c.pc ∧ c.pc ≤ 91 → g "mark" (c.id + 1) ≠ 0
  /-- The kick's check under the lock. -/
  kChk : c.pc = 334 → c.l "i2" = c.l "i" → g "sqi" (c.l "kt") = c.l "i"
  /-- The mark a dequeuer and a kick leave before the wake. -/
  markD : (140 ≤ c.pc ∧ c.pc ≤ 141) ∨ (217 ≤ c.pc ∧ c.pc ≤ 218) ∨ (275 ≤ c.pc ∧ c.pc ≤ 276) →
    g "mark" (c.l "dt") ≠ 0
  markK : (c.pc = 336 ∧ c.l "mk" ≠ 0) ∨ (337 ≤ c.pc ∧ c.pc ≤ 352) → g "mark" (c.l "kt") ≠ 0
  /-- The tickets: a holder's is between the owner and the next; in the
  section it is the owner; a fresh read of the owner is at most it. -/
  tk1 : held1 c → g "lk_owner" (lk1 c) ≤ c.l "tk" ∧ c.l "tk" < g "lk_next" (lk1 c)
  cr1 : crit1 c → c.l "tk" = g "lk_owner" (lk1 c)
  fr1 : fresh1 c → c.l "sv" ≤ g "lk_owner" (lk1 c)
  tk2 : held2 c → g "lk_owner" (c.l "hi") ≤ c.l "tk2" ∧ c.l "tk2" < g "lk_next" (c.l "hi")
  cr2 : crit2 c → c.l "tk2" = g "lk_owner" (c.l "hi")
  fr2 : fresh2 c → c.l "sv2" ≤ g "lk_owner" (c.l "hi")
  /-- A dequeuer at its wake has cleared the thread's lock index. -/
  sqiZ : (c.pc = 141 ∨ c.pc = 218 ∨ c.pc = 276 → g "sqi" (c.l "dt") = 0) ∧
    (c.pc = 352 → g "sqi" (c.l "kt") = 0)
  /-- A moved thread names the mover's old lock until its exchange. -/
  mvSqi : c.pc = 285 ∨ (287 ≤ c.pc ∧ c.pc ≤ 303) → g "sqi" (c.l "nc") = c.l "i"

/-- Consecutive in a list. -/
def Adj (L : List Nat) (a b : Nat) : Prop := ∃ pre post, L = pre ++ a :: b :: post

def Nxt (g : Store) (a b : Nat) : Prop := g "nxt" a = b

/-- The lock holder's view of its list, `L` the lists, by the step of
the helper it is in. -/
structure HoldOK (g : Store) (L : Nat → List Nat) (c : Cpu) : Prop where
  enqB : enqPre c → ¬ enqAt c 0 → g "nxt" (c.l "et") = 0
  enqC : (enqAt c 2 ∨ enqAt c 3 ∨ enqAt c 4 ∨ enqAt c 6) → c.l "tl" = g "tail" (c.l "eq")
  enqD : (enqAt c 3 ∨ enqAt c 4 ∨ enqAt c 6) → g "prv" (c.l "et") = c.l "tl"
  enqE : enqPost c → (L (c.l "eq")).getLast? = some (c.l "et") ∧ g "tail" (c.l "eq") = c.l "tl" ∧
    g "nxt" (c.l "et") = 0
  unlA : unlPre c → c.l "ut" ∈ L (c.l "uq")
  unlB : unlPre c → ¬ unlAt c 0 → c.l "p" = g "prv" (c.l "ut")
  unlC : (unlAt c 2 ∨ unlAt c 3 ∨ unlAt c 5) → c.l "nx" = g "nxt" (c.l "ut")
  unlE : unlMid c → c.l "p" = 0 → (L (c.l "uq")).head? = (if c.l "nx" = 0 then none else some (c.l "nx"))
  unlF : unlMid c → c.l "p" ≠ 0 → c.l "p" ∈ L (c.l "uq")
  unlG : unlMid c → c.l "nx" = 0 → (L (c.l "uq")).getLastD 0 = c.l "p" ∧ g "tail" (c.l "uq") = c.l "ut"
  unlH : unlMid c → c.l "nx" ≠ 0 →
    (c.l "p" ≠ 0 → Adj (L (c.l "uq")) (c.l "p") (c.l "nx")) ∧ g "prv" (c.l "nx") = c.l "ut"
  scan : scanning c → c.l "nc" = 0 ∨ c.l "nc" ∈ L (c.l "i")
  kOn : 335 ≤ c.pc ∧ c.pc ≤ 338 → c.l "kt" ∈ L (c.l "i")
  /-- The waiter linked, holding its lock. -/
  wLink : c.pc = 76 ∨ (78 ≤ c.pc ∧ c.pc ≤ 81) → c.l "t" ∈ L (c.l "i")
  /-- The requeue's thread while its channel is rewritten: on the new
  lock's list, moved there or found there (the two locks one). What
  keeps every other CPU off the two words (sleepq_tso.lean). -/
  mvOn : 304 ≤ c.pc ∧ c.pc ≤ 306 → c.l "nc" ∈ L (c.l "j")

variable {n : Nat}

/-- The lists, `L q` lock `q`'s, and how their words say it, but for
the words a lock holder's views (`V`) say lag. -/
structure CL (g : Store) (L : Nat → List Nat) (V : Fin n → View) : Prop where
  chain : ∀ q, 1 ≤ q → q ≤ NQ → Chain (Nxt g) (g "head" q) (L q)
  nodup : ∀ q, (L q).Nodup
  empty : ∀ q, (q = 0 ∨ NQ < q) → L q = []
  disj : ∀ q q' τ, τ ∈ L q → τ ∈ L q' → q = q'
  tail : ∀ q, 1 ≤ q → q ≤ NQ → (∀ c, (V c).tl ≠ q) → g "tail" q = (L q).getLastD 0
  prv : ∀ q a b, Adj (L q) a b → (∀ c, (V c).pv ≠ b) → g "prv" b = a
  prvHead : ∀ q h, (L q).head? = some h → (∀ c, (V c).pv ≠ h) → g "prv" h = 0

/-- The threads on and off the lists: their state, mark and lock index,
and what the CPUs' views say of them. -/
structure CM (g : Store) (L : Nat → List Nat) (V : Fin n → View) : Prop where
  /-- Who is on a list: a sleeping thread, linked by itself or moved. -/
  member : ∀ q τ, τ ∈ L q → ∃ w : Fin n, w.val + 1 = τ ∧ 2 ≤ (V w).ph ∧ (V w).ph ≤ 4 ∧
    ((V w).ph ≤ 3 → (V w).phQ = q) ∧ (3 ≤ (V w).ph → g "state" τ = BLOCKED)
  /-- A thread off a list is a sleeper of one dequeuer or mover. -/
  offNot : ∀ c q, (V c).off ≠ 0 → (V c).off ∉ L q
  pendSt : ∀ c, (V c).off ≠ 0 → ∃ w : Fin n, w.val + 1 = (V c).off ∧ (V w).ph = 4 ∧
    g "state" (V c).off = BLOCKED
  pendU : ∀ c c', c ≠ c' → (V c).off ≠ 0 → (V c).off ≠ (V c').off
  /-- A thread on a list names it, but for a move between its link and
  its exchange. -/
  sqiOn : ∀ q τ, τ ∈ L q → g "sqi" τ = q ∨ ∃ c, (V c).lag = τ ∧ (V c).lagJ = q
  /-- A thread's lock index names its list, or a section of that lock's
  holder accounts for it. -/
  sqiOff : ∀ τ, g "sqi" τ ≠ 0 → τ ∈ L (g "sqi" τ) ∨ ∃ c, (V c).wv = τ ∧ (V c).wq = g "sqi" τ
  sqiLe : ∀ τ, g "sqi" τ ≤ NQ
  /-- A thread in transit still names its old lock; a moved thread whose
  index lags is on its new list; a thread off a list names its old lock
  or none. -/
  trnSqi : ∀ c, (V c).trn ≠ 0 → g "sqi" (V c).trn ≠ 0
  lagSqi : ∀ c, (V c).lag ≠ 0 → g "sqi" (V c).lag ≠ 0
  lagOn : ∀ c, (V c).lag ≠ 0 → (V c).lag ∈ L (V c).lagJ
  offSqi : ∀ c, (V c).off ≠ 0 → g "sqi" (V c).off = 0 ∨ g "sqi" (V c).off = (V c).wq
  /-- A thread's sleep, from its own CPU. -/
  asleep : ∀ w : Fin n, ((V w).ph = 3 ∨ (V w).ph = 4) →
    (g "state" (w.val + 1) = BLOCKED ∧ ((∃ q, w.val + 1 ∈ L q) ∨ ∃ c, (V c).off = w.val + 1)) ∨
    ((V w).ph = 4 ∧ g "state" (w.val + 1) = WAKING ∧ g "mark" (w.val + 1) ≠ 0 ∧ g "sqi" (w.val + 1) = 0)
  /-- A thread committed to its sleep whose mark is set has a kick in
  flight for it. -/
  kickOK : ∀ τ, τ ≠ 0 →
    ((∃ q, τ ∈ L q) ∨ (∃ c, (V c).trn = τ) ∨ ∃ w : Fin n, w.val + 1 = τ ∧ (V w).ph = 1) →
    g "mark" τ ≠ 0 → ∃ c, (V c).kk = τ

/-- The locks' tickets. -/
structure CT (g : Store) (V : Fin n → View) : Prop where
  lkLe : ∀ q, g "lk_owner" q ≤ g "lk_next" q
  dist11 : ∀ c c', c ≠ c' → (V c).h1q ≠ 0 → (V c).h1q = (V c').h1q → (V c).h1t ≠ (V c').h1t
  dist12 : ∀ c c', (V c).h1q ≠ 0 → (V c).h1q = (V c').h2q → (V c).h1t ≠ (V c').h2t
  dist22 : ∀ c c', c ≠ c' → (V c).h2q ≠ 0 → (V c).h2q = (V c').h2q → (V c).h2t ≠ (V c').h2t

structure Cross (g : Store) (L : Nat → List Nat) (V : Fin n → View) : Prop where
  ls : CL g L V
  th : CM g L V
  tx : CT g V

structure Inv (s : Sys n) : Prop where
  ids : ∀ c, (s.cpu c).id = c.val
  small : n ≤ NTH
  loc : ∀ c, LocOK (s.cpu c)
  glob : ∀ c, GlobOK s.g (s.cpu c)
  lists : ∃ L, Cross s.g L (fun c => view (s.cpu c)) ∧ ∀ c, HoldOK s.g L (s.cpu c)

/-! ## The initial state -/

theorem inv_init (hn : n ≤ NTH) : Inv (init n) := by
  refine ⟨fun _ => rfl, hn, fun c => ?_, fun c => ?_, ⟨fun _ => [], ⟨?_, ?_, ?_⟩, fun c => ?_⟩⟩
  · constructor <;> simp [init, unlAt, enqAt]
  · constructor <;> simp [init, held1, crit1, fresh1, held2, crit2, fresh2, sqWin]
  · constructor <;> simp [init, view, Chain.nil, Adj, unlMid, unlAt, enqPost, enqAt]
  · constructor <;> simp [init, view, ph1, kicking, pending, transit, sqiLag, sqWin, utWin, unlMid, unlDone,
      unlAt]
  · constructor <;> simp [init, view, held1, held2]
  · constructor <;> simp [init, enqPre, enqPost, enqAt, unlPre, unlMid, unlAt, scanning]

end Scheduler.Sleepq
