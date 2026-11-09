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
program and its invariant. A draft: not yet a lakefile root, its step
theorem and sleepq_gen.lean still to come, so scheduler/sleepq.c is
still trusted C (PLAN.md, Status). It checks by
`lake env lean scheduler/sleepq.lean`.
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

/-- `nc = next_on(nq, c)`: under lock `nq`, the oldest thread waiting on
channel `c`, or none. -/
def nextOn : Stmt := seqs [
  .load "nc" (headOf (v "nq")),
  .assign "m" (.lit 0),
  .«while» (.and (.ne (v "nc") NONE) (.eq (v "m") (.lit 0))) (seqs [
    .load "wa" (wcaOf (v "nc")),
    .load "wb" (wcbOf (v "nc")),
    .ite (.and (.eq (v "wa") (v "c.a")) (.eq (v "wb") (v "c.b")))
      (.assign "m" (.lit 1))
      (.load "nc" (nxtOf (v "nc")))])]

def callNextOn (q : String) : Stmt :=
  .seq (.ghost (.assign "nq" (v q))) (.call s!"nc = next_on({q}, c)" nextOn)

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
      (.seq (.call "fault = uaccess_copy_in(&uv, (const void *)uaddr, sizeof uv)"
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
  .call "schedule(SCHED_BLOCK)" schedBlock,
  .ite (.lt (.lit 0) (v "ticks")) (.prim "sleepq_disarm") .skip,
  .load "r" (markOf (v "t"))])

/-- `woken = sleepq_wake_locked(c, n)`: under c's lock, wake up to `n`
threads waiting on `c`, oldest first. -/
def wakeLocked : Stmt := seqs [
  index "i" "c",
  .assign "woken" (.lit 0),
  .assign "more" (.lit 1),
  .«while» (.ne (v "more") (.lit 0)) (seqs [
    .assign "nc" NONE,
    .ite (.lt (v "woken") (v "n")) (callNextOn "i") .skip,
    .ite (.ne (v "nc") NONE)
      (.seq (callDequeueWake "i" "nc") (.assign "woken" (.add (v "woken") (.lit 1))))
      (.assign "more" (.lit 0))])]

/-- `sleepq_acquire(c)` and `sleepq_release(c)`: c's lock. -/
def sqAcquire : Stmt := .seq (index "i" "c") (lockAcq "i" "tk" "sv")
def sqRelease : Stmt := .seq (index "i" "c") (lockRel "i")

/-- `woken = sleepq_wake(c, n)`. -/
def wake : Stmt := seqs [
  .call "sleepq_acquire(c)" sqAcquire,
  .call "woken = sleepq_wake_locked(c, n)" wakeLocked,
  .call "sleepq_release(c)" sqRelease]

/-- `done = sleepq_requeue(c, d, nwake, nmove)`: under both locks, in
index order, wake up to `nwake` threads waiting on `c` and move up to
`nmove` more to `d`. -/
def requeue : Stmt := seqs [
  index "i" "c",
  index "j" "d",
  .ite (.lt (v "i") (v "j"))
    (.seq (.assign "lo" (v "i")) (.assign "hi" (v "j")))
    (.seq (.assign "lo" (v "j")) (.assign "hi" (v "i"))),
  lockAcq "lo" "tk" "sv",
  .ite (.ne (v "hi") (v "lo")) (lockAcq "hi" "tk2" "sv2") .skip,
  .ghost (.assign "n" (v "nwake")),
  .call "done = sleepq_wake_locked(c, nwake)" wakeLocked,
  .ghost (.assign "done" (v "woken")),
  .assign "more" (.lit 1),
  .«while» (.ne (v "more") (.lit 0)) (seqs [
    .assign "nc" NONE,
    .ite (.lt (.lit 0) (v "nmove")) (callNextOn "i") .skip,
    .ite (.ne (v "nc") NONE)
      (seqs [
        .ite (.ne (v "i") (v "j"))
          (seqs [callUnlink "i" "nc", callEnqueue "j" "nc", .xchg "_" (sqiOf (v "nc")) (v "j")])
          .skip,
        .store (wcaOf (v "nc")) (v "d.a"),
        .store (wcbOf (v "nc")) (v "d.b"),
        .assign "nmove" (.sub (v "nmove") (.lit 1)),
        .assign "done" (.add (v "done") (.lit 1))])
      (.assign "more" (.lit 0))]),
  .ite (.ne (v "hi") (v "lo")) (lockRel "hi") .skip,
  lockRel "lo"]

/-- `sleepq_kick(kt, reason)`: end `kt`'s wait, if it is in one: set the
mark, then look for it under the lock its `sq_idx` names, again if a
requeue moved it between the read and the lock. -/
def kick : Stmt := .block (seqs [
  .cas "old" (markOf (v "kt")) (.lit 0) (v "kr"),
  .load "i" (sqiOf (v "kt")),
  .«while» (.ne (v "i") (.lit 0)) (seqs [
    lockAcq "i" "tk" "sv",
    .load "i2" (sqiOf (v "kt")),
    .ite (.eq (v "i2") (v "i"))
      (seqs [callUnlink "i" "kt", .xchg "_" (sqiOf (v "kt")) (.lit 0), schedWake "kt", lockRel "i", .ret])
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
        (seqs [.choose "n" (.lit 3), .call "woken = sleepq_wake(c, n)" wake])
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
    .br .tt 323,   -- 2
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
    .jmp 322,   -- 92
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
    .assign "m" (.lit 0),   -- 111
    .br (.and (.ne (.var "nc") (.sym "THREAD_NONE" 0)) (.eq (.var "m") (.lit 0))) 120,   -- 112
    .load "wa" (Ref.at "wca" (.var "nc")),   -- 113
    .load "wb" (Ref.at "wcb" (.var "nc")),   -- 114
    .br (.and (.eq (.var "wa") (.var "c.a")) (.eq (.var "wb") (.var "c.b"))) 118,   -- 115
    .assign "m" (.lit 1),   -- 116
    .jmp 119,   -- 117
    .load "nc" (Ref.at "nxt" (.var "nc")),   -- 118
    .jmp 112,   -- 119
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
    .jmp 322,   -- 149
    .br (.eq (.var "op") (.lit 2)) 282,   -- 150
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
    .assign "m" (.lit 0),   -- 188
    .br (.and (.ne (.var "nc") (.sym "THREAD_NONE" 0)) (.eq (.var "m") (.lit 0))) 197,   -- 189
    .load "wa" (Ref.at "wca" (.var "nc")),   -- 190
    .load "wb" (Ref.at "wcb" (.var "nc")),   -- 191
    .br (.and (.eq (.var "wa") (.var "c.a")) (.eq (.var "wb") (.var "c.b"))) 195,   -- 192
    .assign "m" (.lit 1),   -- 193
    .jmp 196,   -- 194
    .load "nc" (Ref.at "nxt" (.var "nc")),   -- 195
    .jmp 189,   -- 196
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
    .assign "more" (.lit 1),   -- 224
    .br (.ne (.var "more") (.lit 0)) 275,   -- 225
    .assign "nc" (.sym "THREAD_NONE" 0),   -- 226
    .br (.lt (.lit 0) (.var "nmove")) 240,   -- 227
    .assign "nq" (.var "i"),   -- 228
    .load "nc" (Ref.at "head" (.var "nq")),   -- 229
    .assign "m" (.lit 0),   -- 230
    .br (.and (.ne (.var "nc") (.sym "THREAD_NONE" 0)) (.eq (.var "m") (.lit 0))) 239,   -- 231
    .load "wa" (Ref.at "wca" (.var "nc")),   -- 232
    .load "wb" (Ref.at "wcb" (.var "nc")),   -- 233
    .br (.and (.eq (.var "wa") (.var "c.a")) (.eq (.var "wb") (.var "c.b"))) 237,   -- 234
    .assign "m" (.lit 1),   -- 235
    .jmp 238,   -- 236
    .load "nc" (Ref.at "nxt" (.var "nc")),   -- 237
    .jmp 231,   -- 238
    .jmp 240,   -- 239
    .br (.ne (.var "nc") (.sym "THREAD_NONE" 0)) 273,   -- 240
    .br (.ne (.var "i") (.var "j")) 268,   -- 241
    .assign "uq" (.var "i"),   -- 242
    .assign "ut" (.var "nc"),   -- 243
    .load "p" (Ref.at "prv" (.var "ut")),   -- 244
    .load "nx" (Ref.at "nxt" (.var "ut")),   -- 245
    .br (.eq (.var "p") (.sym "THREAD_NONE" 0)) 249,   -- 246
    .store (Ref.at "head" (.var "uq")) (.var "nx"),   -- 247
    .jmp 250,   -- 248
    .store (Ref.at "nxt" (.var "p")) (.var "nx"),   -- 249
    .br (.eq (.var "nx") (.sym "THREAD_NONE" 0)) 253,   -- 250
    .store (Ref.at "tail" (.var "uq")) (.var "p"),   -- 251
    .jmp 254,   -- 252
    .store (Ref.at "prv" (.var "nx")) (.var "p"),   -- 253
    .store (Ref.at "nxt" (.var "ut")) (.sym "THREAD_NONE" 0),   -- 254
    .store (Ref.at "prv" (.var "ut")) (.sym "THREAD_NONE" 0),   -- 255
    .assign "eq" (.var "j"),   -- 256
    .assign "et" (.var "nc"),   -- 257
    .store (Ref.at "nxt" (.var "et")) (.sym "THREAD_NONE" 0),   -- 258
    .load "tl" (Ref.at "tail" (.var "eq")),   -- 259
    .store (Ref.at "prv" (.var "et")) (.var "tl"),   -- 260
    .br (.eq (.var "tl") (.sym "THREAD_NONE" 0)) 264,   -- 261
    .store (Ref.at "head" (.var "eq")) (.var "et"),   -- 262
    .jmp 265,   -- 263
    .store (Ref.at "nxt" (.var "tl")) (.var "et"),   -- 264
    .store (Ref.at "tail" (.var "eq")) (.var "et"),   -- 265
    .xchg "_" (Ref.at "sqi" (.var "nc")) (.var "j"),   -- 266
    .jmp 268,   -- 267
    .store (Ref.at "wca" (.var "nc")) (.var "d.a"),   -- 268
    .store (Ref.at "wcb" (.var "nc")) (.var "d.b"),   -- 269
    .assign "nmove" (.sub (.var "nmove") (.lit 1)),   -- 270
    .assign "done" (.add (.var "done") (.lit 1)),   -- 271
    .jmp 274,   -- 272
    .assign "more" (.lit 0),   -- 273
    .jmp 225,   -- 274
    .br (.ne (.var "hi") (.var "lo")) 279,   -- 275
    .fetchAdd "_" (Ref.at "lk_owner" (.var "hi")) (.lit 1),   -- 276
    .prim "preempt_enable",   -- 277
    .jmp 279,   -- 278
    .fetchAdd "_" (Ref.at "lk_owner" (.var "lo")) (.lit 1),   -- 279
    .prim "preempt_enable",   -- 280
    .jmp 322,   -- 281
    .choose "kt" (.lit 4),   -- 282
    .assign "kt" (.add (.var "kt") (.lit 1)),   -- 283
    .choose "kr" (.lit 2),   -- 284
    .assign "kr" (.add (.var "kr") (.lit 2)),   -- 285
    .cas "old" (Ref.at "mark" (.var "kt")) (.lit 0) (.var "kr"),   -- 286
    .load "i" (Ref.at "sqi" (.var "kt")),   -- 287
    .br (.ne (.var "i") (.lit 0)) 322,   -- 288
    .prim "preempt_disable",   -- 289
    .fetchAdd "tk" (Ref.at "lk_next" (.var "i")) (.lit 1),   -- 290
    .load "sv" (Ref.at "lk_owner" (.var "i")),   -- 291
    .br (.ne (.var "sv") (.var "tk")) 296,   -- 292
    .prim "pause",   -- 293
    .load "sv" (Ref.at "lk_owner" (.var "i")),   -- 294
    .jmp 292,   -- 295
    .load "i2" (Ref.at "sqi" (.var "kt")),   -- 296
    .br (.eq (.var "i2") (.var "i")) 318,   -- 297
    .assign "uq" (.var "i"),   -- 298
    .assign "ut" (.var "kt"),   -- 299
    .load "p" (Ref.at "prv" (.var "ut")),   -- 300
    .load "nx" (Ref.at "nxt" (.var "ut")),   -- 301
    .br (.eq (.var "p") (.sym "THREAD_NONE" 0)) 305,   -- 302
    .store (Ref.at "head" (.var "uq")) (.var "nx"),   -- 303
    .jmp 306,   -- 304
    .store (Ref.at "nxt" (.var "p")) (.var "nx"),   -- 305
    .br (.eq (.var "nx") (.sym "THREAD_NONE" 0)) 309,   -- 306
    .store (Ref.at "tail" (.var "uq")) (.var "p"),   -- 307
    .jmp 310,   -- 308
    .store (Ref.at "prv" (.var "nx")) (.var "p"),   -- 309
    .store (Ref.at "nxt" (.var "ut")) (.sym "THREAD_NONE" 0),   -- 310
    .store (Ref.at "prv" (.var "ut")) (.sym "THREAD_NONE" 0),   -- 311
    .xchg "_" (Ref.at "sqi" (.var "kt")) (.lit 0),   -- 312
    .cas "wo" (Ref.at "state" (.var "kt")) (.lit 0) (.lit 3),   -- 313
    .fetchAdd "_" (Ref.at "lk_owner" (.var "i")) (.lit 1),   -- 314
    .prim "preempt_enable",   -- 315
    .jmp 322,   -- 316
    .jmp 318,   -- 317
    .fetchAdd "_" (Ref.at "lk_owner" (.var "i")) (.lit 1),   -- 318
    .prim "preempt_enable",   -- 319
    .load "i" (Ref.at "sqi" (.var "kt")),   -- 320
    .jmp 288,   -- 321
    .jmp 2   -- 322
  ]

set_option maxRecDepth 16000 in
theorem prog_eq : prog = progL := by decide

/-! ## Roles by pc

The unlink sites (`load p` at 127: wake; 204: requeue's wake share; 244:
requeue's move; 300: kick) and the enqueue sites (the first store at 71:
wait; 258: requeue's move), at a step `k` of their bodies. -/

def unlAt (c : Cpu) (k : Nat) : Prop := c.pc = 127 + k ∨ c.pc = 204 + k ∨ c.pc = 244 + k ∨ c.pc = 300 + k
def enqAt (c : Cpu) (k : Nat) : Prop := c.pc = 71 + k ∨ c.pc = 258 + k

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
requeue's wake share's, kick's. -/
def pending (c : Cpu) : Prop :=
  c.pc = 131 ∨ (133 ≤ c.pc ∧ c.pc ≤ 141) ∨ c.pc = 208 ∨ (210 ≤ c.pc ∧ c.pc ≤ 218) ∨
  c.pc = 304 ∨ (306 ≤ c.pc ∧ c.pc ≤ 313)
/-- A requeue between taking `nc` off `i`'s list and linking it on `j`'s. -/
def transit (c : Cpu) : Prop := c.pc = 248 ∨ (250 ≤ c.pc ∧ c.pc ≤ 262) ∨ c.pc = 264
/-- A requeue's moved thread on `j`'s list, its `sq_idx` still `i`. -/
def sqiLag (c : Cpu) : Prop := c.pc = 263 ∨ c.pc = 265 ∨ c.pc = 266
/-- A next_on's scan, and its result before the dequeue or move takes
it: `nc` is on the list or none. -/
def scanning (c : Cpu) : Prop :=
  (110 ≤ c.pc ∧ c.pc ≤ 126) ∨ (187 ≤ c.pc ∧ c.pc ≤ 203) ∨ (229 ≤ c.pc ∧ c.pc ≤ 243)

/-- The ticket slots. Slot 1: the one lock of wait, wake and kick, and
requeue's lower one; slot 2: requeue's higher one when they differ. -/
def lk1 (c : Cpu) : Nat := if 163 ≤ c.pc ∧ c.pc ≤ 281 then c.l "lo" else c.l "i"
def held1 (c : Cpu) : Prop :=
  (20 ≤ c.pc ∧ c.pc ≤ 62) ∨ (69 ≤ c.pc ∧ c.pc ≤ 81) ∨ (98 ≤ c.pc ∧ c.pc ≤ 147) ∨
  (165 ≤ c.pc ∧ c.pc ≤ 279) ∨ (291 ≤ c.pc ∧ c.pc ≤ 314) ∨ c.pc = 318
def crit1 (c : Cpu) : Prop :=
  (25 ≤ c.pc ∧ c.pc ≤ 62) ∨ (69 ≤ c.pc ∧ c.pc ≤ 81) ∨ (103 ≤ c.pc ∧ c.pc ≤ 147) ∨
  (170 ≤ c.pc ∧ c.pc ≤ 279) ∨ (296 ≤ c.pc ∧ c.pc ≤ 314) ∨ c.pc = 318
/-- The spin's test with the owner word just read. -/
def fresh1 (c : Cpu) : Prop :=
  c.pc = 21 ∨ c.pc = 24 ∨ c.pc = 99 ∨ c.pc = 102 ∨ c.pc = 166 ∨ c.pc = 169 ∨ c.pc = 292 ∨ c.pc = 295
def held2 (c : Cpu) : Prop := (173 ≤ c.pc ∧ c.pc ≤ 276) ∧ c.l "hi" ≠ c.l "lo"
def crit2 (c : Cpu) : Prop := (179 ≤ c.pc ∧ c.pc ≤ 276) ∧ c.l "hi" ≠ c.l "lo"
def fresh2 (c : Cpu) : Prop := c.pc = 174 ∨ c.pc = 177

/-- In a lock section of lock `q`, by either slot. -/
def owns (c : Cpu) (q : Nat) : Prop :=
  (crit1 c ∧ lk1 c = q) ∨ (crit2 c ∧ c.l "hi" = q) ∨
  (fresh1 c ∧ c.l "sv" = c.l "tk" ∧ lk1 c = q) ∨ (fresh2 c ∧ c.l "sv2" = c.l "tk2" ∧ c.l "hi" = q)

/-! ## The invariant -/

/-- The per-CPU facts about its own locals, by pc. -/
structure LocOK (c : Cpu) : Prop where
  pcMax : c.pc ≤ 322
  dead : c.pc ≠ 68 ∧ c.pc ≠ 317
  /-- The channels are the test's. -/
  chan : 6 ≤ c.pc → c.l "c.a" < 2 ∧ c.l "c.b" < 2
  chanD : 153 ≤ c.pc ∧ c.pc ≤ 281 → c.l "d.a" < 2 ∧ c.l "d.b" < 2
  /-- The waiter is its CPU's thread, its lock the channel's. -/
  wT : 13 ≤ c.pc ∧ c.pc ≤ 92 → c.l "t" = c.id + 1
  wI : 14 ≤ c.pc ∧ c.pc ≤ 92 → c.l "i" = c.l "c.a" % 2 + 1
  kI : (96 ≤ c.pc ∧ c.pc ≤ 102) ∨ (104 ≤ c.pc ∧ c.pc ≤ 145) ∨ (147 ≤ c.pc ∧ c.pc ≤ 149) →
    c.l "i" = c.l "c.a" % 2 + 1
  rI : 156 ≤ c.pc ∧ c.pc ≤ 281 → c.l "i" = c.l "c.a" % 2 + 1
  rJ : 157 ≤ c.pc ∧ c.pc ≤ 281 → c.l "j" = c.l "d.a" % 2 + 1
  rLoHi : 163 ≤ c.pc ∧ c.pc ≤ 281 →
    (c.l "i" < c.l "j" ∧ c.l "lo" = c.l "i" ∧ c.l "hi" = c.l "j") ∨
    (¬ c.l "i" < c.l "j" ∧ c.l "lo" = c.l "j" ∧ c.l "hi" = c.l "i")
  rLo1 : c.pc = 159 → c.l "lo" = c.l "i"
  rLo2 : c.pc = 162 → c.l "lo" = c.l "j"
  rLt : c.pc = 158 ∨ c.pc = 159 → c.l "i" < c.l "j"
  rGe : c.pc = 161 ∨ c.pc = 162 → ¬ c.l "i" < c.l "j"
  /-- The helpers' parameters. -/
  eW : 70 ≤ c.pc ∧ c.pc ≤ 78 → c.l "eq" = c.l "i" ∧ c.l "et" = c.l "t"
  eM : 257 ≤ c.pc ∧ c.pc ≤ 265 → c.l "eq" = c.l "j" ∧ c.l "et" = c.l "nc"
  uD1 : 126 ≤ c.pc ∧ c.pc ≤ 141 → c.l "uq" = c.l "i" ∧ c.l "ut" = c.l "nc"
  uD2 : 203 ≤ c.pc ∧ c.pc ≤ 218 → c.l "uq" = c.l "i" ∧ c.l "ut" = c.l "nc"
  uM : 243 ≤ c.pc ∧ c.pc ≤ 266 → c.l "uq" = c.l "i" ∧ c.l "ut" = c.l "nc"
  uK : 299 ≤ c.pc ∧ c.pc ≤ 313 → c.l "uq" = c.l "i" ∧ c.l "ut" = c.l "kt"
  dD1 : 123 ≤ c.pc ∧ c.pc ≤ 141 → c.l "dt" = c.l "nc" ∧ (124 ≤ c.pc → c.l "dq" = c.l "i")
  dD2 : 200 ≤ c.pc ∧ c.pc ≤ 218 → c.l "dt" = c.l "nc" ∧ (201 ≤ c.pc → c.l "dq" = c.l "i")
  nq : (110 ≤ c.pc ∧ c.pc ≤ 120) ∨ (187 ≤ c.pc ∧ c.pc ≤ 197) ∨ (229 ≤ c.pc ∧ c.pc ≤ 239) → c.l "nq" = c.l "i"
  ncNZ : (122 ≤ c.pc ∧ c.pc ≤ 141) ∨ (199 ≤ c.pc ∧ c.pc ≤ 218) ∨ (241 ≤ c.pc ∧ c.pc ≤ 269) → c.l "nc" ≠ 0
  rIJ : 242 ≤ c.pc ∧ c.pc ≤ 266 → c.l "i" ≠ c.l "j"
  /-- The kick's target and reason. -/
  kT : 284 ≤ c.pc ∧ c.pc ≤ 321 → 1 ≤ c.l "kt" ∧ c.l "kt" ≤ NTH
  kTc : c.pc = 283 → c.l "kt" < NTH
  kNZ : (289 ≤ c.pc ∧ c.pc ≤ 314) ∨ c.pc = 318 → c.l "i" ≠ 0
  kI2 : 298 ≤ c.pc ∧ c.pc ≤ 313 → c.l "i2" = c.l "i"

/-- What a CPU's facts read of the shared words: its `current`, what it
read under its lock, its tickets. -/
structure GlobOK (g : Store) (c : Cpu) : Prop where
  cur : 1 ≤ c.pc → g "current" c.id = c.id + 1
  /-- The waiter's `sq_idx`, which only it writes before it is queued. -/
  wSqi : 48 ≤ c.pc ∧ c.pc ≤ 54 → g "sqi" (c.l "t") = c.l "i"
  wSqi0 : 55 ≤ c.pc ∧ c.pc ≤ 60 → g "sqi" (c.l "t") = 0
  /-- The spin's read of the state. -/
  st2 : (c.pc = 83 ∨ c.pc = 86) → c.l "st2" ≠ BLOCKED → g "state" (c.l "t") = WAKING
  /-- The kick's check under the lock. -/
  kChk : c.pc = 297 → c.l "i2" = g "sqi" (c.l "kt")
  /-- The tickets: a holder's is between the owner and the next; in the
  section it is the owner; a fresh read of the owner is at most it. -/
  tk1 : held1 c → g "lk_owner" (lk1 c) ≤ c.l "tk" ∧ c.l "tk" < g "lk_next" (lk1 c)
  cr1 : crit1 c → c.l "tk" = g "lk_owner" (lk1 c)
  fr1 : fresh1 c → c.l "sv" ≤ g "lk_owner" (lk1 c)
  tk2 : held2 c → g "lk_owner" (c.l "hi") ≤ c.l "tk2" ∧ c.l "tk2" < g "lk_next" (c.l "hi")
  cr2 : crit2 c → c.l "tk2" = g "lk_owner" (c.l "hi")
  fr2 : fresh2 c → c.l "sv2" ≤ g "lk_owner" (c.l "hi")

/-- Consecutive in a list. -/
def Adj (L : List Nat) (a b : Nat) : Prop := ∃ pre post, L = pre ++ a :: b :: post

def Nxt (g : Store) (a b : Nat) : Prop := g "nxt" a = b

/-- The tail word lags: an enqueue linked and not yet stored, an unlink
of the last node relinked and not yet stored. -/
def tailStale (c : Cpu) (q : Nat) : Prop :=
  (enqPost c ∧ c.l "eq" = q) ∨ (unlMid c ∧ c.l "uq" = q ∧ c.l "nx" = 0)
/-- The back link of `b` lags: an unlink relinked before `b` and not
yet stored. -/
def prvStale (c : Cpu) (b : Nat) : Prop := unlMid c ∧ c.l "nx" = b ∧ b ≠ 0

/-- The lock holder's view of its list, `L` the lists, by the step of
the helper it is in. -/
structure HoldOK (g : Store) (L : Nat → List Nat) (c : Cpu) : Prop where
  enqA : enqPre c → ∀ q, c.l "et" ∉ L q
  enqB : enqPre c → ¬ enqAt c 0 → g "nxt" (c.l "et") = 0
  enqC : (enqAt c 2 ∨ enqAt c 3 ∨ enqAt c 4 ∨ enqAt c 6) → c.l "tl" = g "tail" (c.l "eq")
  enqD : (enqAt c 3 ∨ enqAt c 4 ∨ enqAt c 6) → g "prv" (c.l "et") = c.l "tl"
  enqE : enqPost c → (L (c.l "eq")).getLast? = some (c.l "et") ∧ g "tail" (c.l "eq") = c.l "tl" ∧
    g "nxt" (c.l "et") = 0
  unlA : unlPre c → c.l "ut" ∈ L (c.l "uq")
  unlB : unlPre c → ¬ unlAt c 0 → c.l "p" = g "prv" (c.l "ut")
  unlC : (unlAt c 2 ∨ unlAt c 3 ∨ unlAt c 5) → c.l "nx" = g "nxt" (c.l "ut")
  unlD : unlMid c → ∀ q, c.l "ut" ∉ L q
  unlE : unlMid c → c.l "p" = 0 → (L (c.l "uq")).head? = (if c.l "nx" = 0 then none else some (c.l "nx"))
  unlF : unlMid c → c.l "p" ≠ 0 → c.l "p" ∈ L (c.l "uq")
  unlG : unlMid c → c.l "nx" = 0 → (L (c.l "uq")).getLastD 0 = c.l "p" ∧ g "tail" (c.l "uq") = c.l "ut"
  unlH : unlMid c → c.l "nx" ≠ 0 →
    (c.l "p" ≠ 0 → Adj (L (c.l "uq")) (c.l "p") (c.l "nx")) ∧ g "prv" (c.l "nx") = c.l "ut"
  off : (unlDone c ∨ pending c ∨ transit c) → ∀ q, c.l "ut" ∉ L q
  scan : scanning c → c.l "nc" = 0 ∨ c.l "nc" ∈ L (c.l "i")

/-- The lists, `L q` lock `q`'s, and how their words say it. -/
structure ListsOK (s : Sys n) (L : Nat → List Nat) : Prop where
  chain : ∀ q, 1 ≤ q → q ≤ NQ → Chain (Nxt s.g) (s.g "head" q) (L q)
  nodup : ∀ q, (L q).Nodup
  empty : ∀ q, (q = 0 ∨ NQ < q) → L q = []
  disj : ∀ q q' τ, τ ∈ L q → τ ∈ L q' → q = q'
  tail : ∀ q, 1 ≤ q → q ≤ NQ → (∀ c, ¬ tailStale (s.cpu c) q) → s.g "tail" q = (L q).getLastD 0
  prv : ∀ q a b, Adj (L q) a b → (∀ c, ¬ prvStale (s.cpu c) b) → s.g "prv" b = a
  prvHead : ∀ q h, (L q).head? = some h → (∀ c, ¬ prvStale (s.cpu c) h) → s.g "prv" h = 0
  hold : ∀ c, HoldOK s.g L (s.cpu c)
  /-- Who is on a list: a sleeping thread, linked by itself or moved. -/
  member : ∀ q τ, τ ∈ L q → ∃ w : Fin n, w.val + 1 = τ ∧
    ((s.cpu w).pc = 76 ∨ (78 ≤ (s.cpu w).pc ∧ (s.cpu w).pc ≤ 86)) ∧
    ((s.cpu w).pc ≤ 81 → (s.cpu w).l "i" = q) ∧
    (81 ≤ (s.cpu w).pc → s.g "state" τ = BLOCKED)
  /-- A thread on a list names it, but for a move between its link and
  its exchange. -/
  sqiOn : ∀ q τ, τ ∈ L q → s.g "sqi" τ = q ∨
    ∃ c, sqiLag (s.cpu c) ∧ (s.cpu c).l "ut" = τ ∧ (s.cpu c).l "j" = q
  /-- A thread off a list is a sleeper of one dequeuer or mover. -/
  pendSt : ∀ c, (pending (s.cpu c) ∨ transit (s.cpu c)) → ∃ w : Fin n, w.val + 1 = (s.cpu c).l "ut" ∧
    82 ≤ (s.cpu w).pc ∧ (s.cpu w).pc ≤ 86 ∧ s.g "state" ((s.cpu c).l "ut") = BLOCKED
  pendU : ∀ c c', c ≠ c' → (pending (s.cpu c) ∨ transit (s.cpu c)) → (pending (s.cpu c') ∨ transit (s.cpu c')) →
    (s.cpu c).l "ut" ≠ (s.cpu c').l "ut"
  /-- A thread's lock index names its list, or a CPU holding that lock
  is in the window that moves it. -/
  sqiOff : ∀ τ, s.g "sqi" τ ≠ 0 → τ ∈ L (s.g "sqi" τ) ∨
    ∃ c, owns (s.cpu c) (s.g "sqi" τ) ∧
      (((s.cpu c).l "t" = τ ∧ ((48 ≤ (s.cpu c).pc ∧ (s.cpu c).pc ≤ 75) ∨ (s.cpu c).pc = 77)) ∨
       ((s.cpu c).l "ut" = τ ∧ (unlMid (s.cpu c) ∨ unlDone (s.cpu c) ∨ pending (s.cpu c) ∨ transit (s.cpu c))))
  /-- A thread's sleep, from its own CPU. -/
  asleep : ∀ w : Fin n, 81 ≤ (s.cpu w).pc ∧ (s.cpu w).pc ≤ 86 →
    (s.g "state" (w.val + 1) = BLOCKED ∧
      ((∃ q, w.val + 1 ∈ L q) ∨ ∃ c, (pending (s.cpu c) ∨ transit (s.cpu c)) ∧ (s.cpu c).l "ut" = w.val + 1)) ∨
    (82 ≤ (s.cpu w).pc ∧ s.g "state" (w.val + 1) = WAKING)
  awake : ∀ w : Fin n, (s.cpu w).pc = 87 → s.g "state" (w.val + 1) = WAKING
  running : ∀ w : Fin n, 2 ≤ (s.cpu w).pc → ((s.cpu w).pc ≤ 80 ∨ 88 ≤ (s.cpu w).pc) →
    s.g "state" (w.val + 1) = RUNNING

structure Inv (s : Sys n) : Prop where
  ids : ∀ c, (s.cpu c).id = c.val
  small : n ≤ NTH
  loc : ∀ c, LocOK (s.cpu c)
  glob : ∀ c, GlobOK s.g (s.cpu c)
  lkLe : ∀ q, s.g "lk_owner" q ≤ s.g "lk_next" q
  /-- Tickets of one lock are distinct. -/
  dist11 : ∀ c c', c ≠ c' → held1 (s.cpu c) → held1 (s.cpu c') → lk1 (s.cpu c) = lk1 (s.cpu c') →
    (s.cpu c).l "tk" ≠ (s.cpu c').l "tk"
  dist12 : ∀ c c', held1 (s.cpu c) → held2 (s.cpu c') → lk1 (s.cpu c) = (s.cpu c').l "hi" →
    (s.cpu c).l "tk" ≠ (s.cpu c').l "tk2"
  dist22 : ∀ c c', c ≠ c' → held2 (s.cpu c) → held2 (s.cpu c') → (s.cpu c).l "hi" = (s.cpu c').l "hi" →
    (s.cpu c).l "tk2" ≠ (s.cpu c').l "tk2"
  lists : ∃ L, ListsOK s L

end Scheduler.Sleepq
