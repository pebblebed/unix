-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Refine
import model.Tactics
import concurrency.adaptive_spec

/-!
# files/pipe.lean

Pipes (files/INVARIANTS.md, "file_ops", pipe; PLAN.md, decision 16,
slice 2, and Status, "Further assignments"): the program. A CHECKPOINT
(HACKING.md, "Working in parallel"): this module is the pipe's
operations written in model/Lang.lean with their flat form
(`prog_eq`), and files/pipe_sim.py runs that flat form on random
interleavings and checks the invariant and the theorems that are to be
proved of it. Nothing is proved here yet beyond the program's text,
and nothing is emitted: files/pipe.c is still the trusted C, and
PLAN.md says what is owed.

A pipe is a ring of PIPE_SIZE bytes under one adaptive lock, counts of
open read ends and write ends, and two wait channels on the sleep
queue with a sequence word each. The model's words, per pipe `p`
(pipes are 1..NP in the test): `ring` at `p * PIPE_SIZE + i`, `head`,
`len`, `readers`, `writers`, `closed`, `rseq`, `wseq`, and `plive`
(the allocator's view: 1 while allocated). A caller's buffer is its own:
`rbuf` and `wbuf` at `cpu * CHUNK + i`.

Three words are the proof's and have no C (`ghost`): `wtot`, the
bytes ever written to the pipe, `rtot`, the bytes ever read from it,
and `hist` at `k * (NP + 1) + p`, the `k`-th byte written. They are
what "the bytes read are the bytes written, in order, each once" is
stated with.

## What differs from the trusted C, and why

* An end is a reference to the pipe, and the pipe is freed outside
  its lock by the second end to let go (`closed`, an atomic count of
  the ends gone: PLAN.md, p4). A closer counts its end down under
  the lock, releases the lock, wakes the other side, and only then
  counts `closed` up; the one that finds it 1 frees. So no thread is
  inside a call of the pipe's lock, or about to touch a word of the
  pipe, when the memory goes (`lock_outlives` in files/pipe_safe.lean,
  concurrency/adaptive_outlive.lean's hypothesis discharged). Two
  earlier shapes did not have this. The C before 2026-11-12 freed the
  pipe under a closer that had released the lock and not yet woken
  the other side. Its mend, to 2026-11-16, decided the free under the
  pipe's own lock, with a count of closers pinned across their wake:
  the last closer could free while the other was still inside
  adaptive_release, whose instructions after the exchange of the
  owner word read the lock's other words (files/pipe_sim.py, `pinned`,
  has the schedule). A pipe has two ends, one of each kind, each
  closed once (files/pipe_alloc.c makes them), which is what "the
  second" relies on.
* A write of at most PIPE_BUF bytes goes in whole or not at all: it
  waits for room for all of it, as Linux's does. The C puts in what
  fits and sleeps for the rest, so two writers' bytes interleave.
  (The file layer hands a pipe chunks of at most SYS_WRITE_MAX, 256;
  a write longer than that is several calls of this function and is
  atomic per chunk only, whatever this module does. That is the file
  layer's, files/rw.lean's, and is said in PLAN.md.)
* The sequence words are read by an atomic load and counted up by an
  atomic add: the waiter reads its channel's word under the pipe's
  lock and the waker counts it up under the sleep queue's, which are
  different locks.

## The calls the module makes and does not emit

`adaptive_acquire` and `adaptive_release`, through the lock's
specification (concurrency/adaptive_spec.lean). `sleepq_wait(c, word,
seq, 0, 0)` (scheduler/sleepq.h), to this module: it returns
SLEEPQ_INTR, or it returns once the word is no longer `seq`
(`waitBody`: a thread that is blocked is one that is still in that
loop). `pipe_wake(c, word)` (the C's `wake_all`): the word counted up
under the channel's sleep-queue lock, everyone on the channel woken,
poll notified (`wakeBody`: the count). That a thread asleep on a
channel is woken by a wake of it is scheduler/sleepq_inv.lean's; what
this module owes is that a wake is made whenever a sleeper's
condition comes true, which is `no_lost_wakeup` below (to be proved).
`pipe_alloc` and `pipe_free` (to be files/pipe_alloc.c, trusted: the
record and the ring's frame; `allocBody`, an exchange on `plive`).

## The test

Every CPU, forever: makes a pipe when it holds no end; passes an end
it holds to another CPU through a box, or takes one; reads, writes,
polls or closes an end it holds. An end is one open file, so a pipe
has at most one read end and one write end here, each held by one CPU
at a time, which is what a call in flight has: a reference to its
open file.
-/

set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Files.Pipe
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec

/-! ## Constants and words -/

/-- Pipes are 1..NP in the test. -/
def NP : Nat := 2
/-- `PIPE_SIZE`, the ring's bytes, and `PIPE_BUF`, the longest write
that is atomic: one frame each, the C's values. -/
def PSIZE : Nat := 4096
def PBUF : Nat := 4096
/-- The stride of a caller's buffer in the model: more than any count
the test passes. -/
def CHUNK : Nat := 8192

def pSize : Expr := .sym "PIPE_SIZE" PSIZE
def pBuf : Expr := .sym "PIPE_BUF" PBUF
def NONE : Expr := .sym "NULL" 0
def errEAGAIN : Expr := .sym "ERR(EAGAIN)" (2 ^ 64 - 11)
def errEPIPE : Expr := .sym "ERR(EPIPE)" (2 ^ 64 - 32)
def errRESTART : Expr := .sym "ERR(ERESTARTSYS)" (2 ^ 64 - 512)
def sqWOKEN : Expr := .sym "SLEEPQ_WOKEN" 1
def sqINTR : Expr := .sym "SLEEPQ_INTR" 3
def pollIN : Expr := .sym "POLLIN" 1
def pollOUT : Expr := .sym "POLLOUT" 4
def pollERR : Expr := .sym "POLLERR" 8
def pollHUP : Expr := .sym "POLLHUP" 16

def v (x : String) : Expr := .var x

def ringOf (p i : Expr) : Ref := Ref.at "ring" (.add (.mul p pSize) i)
def headOf (p : Expr) : Ref := Ref.at "head" p
def lenOf (p : Expr) : Ref := Ref.at "len" p
def readersOf (p : Expr) : Ref := Ref.at "readers" p
def writersOf (p : Expr) : Ref := Ref.at "writers" p
/-- The ends gone: counted up, atomically and outside the lock, by a
closer when it is done with the pipe. -/
def closedOf (p : Expr) : Ref := Ref.at "closed" p
def rseqOf (p : Expr) : Ref := Ref.at "rseq" p
def wseqOf (p : Expr) : Ref := Ref.at "wseq" p
/-- The allocator's view of a pipe: 1 while it is allocated. -/
def pliveOf (p : Expr) : Ref := Ref.at "plive" p
/-- A caller's buffers, its own. -/
def rbufOf (i : Expr) : Ref := Ref.at "rbuf" (.add (.mul .cpu (.lit CHUNK)) i)
def wbufOf (i : Expr) : Ref := Ref.at "wbuf" (.add (.mul .cpu (.lit CHUNK)) i)
/-- The proof's words: the bytes ever read and written, and the
`k`-th byte written. -/
def rtotOf (p : Expr) : Ref := Ref.at "rtot" p
def wtotOf (p : Expr) : Ref := Ref.at "wtot" p
def histOf (p k : Expr) : Ref := Ref.at "hist" (.add (.mul k (.lit (NP + 1))) p)
/-- The test's mailboxes, through which an end passes between CPUs. -/
def boxR : Ref := Ref.scalar "boxr"
def boxW : Ref := Ref.scalar "boxw"

/-- A statement list as a sequence. -/
def seqs : List Stmt → Stmt
  | [] => .skip
  | [s] => s
  | s :: r => .seq s (seqs r)

/-! ## The program -/

/-- Take pipe `p`'s lock: the model's lock index `l` is the pipe (a
ghost assignment: the C names the lock by its address). -/
def lockP (acq : Stmt) : Stmt :=
  .seq (.ghost (.assign "l" (v "p"))) (.call "adaptive_acquire(&p->lock)" acq)
def unlockP (rel : Stmt) : Stmt := .call "adaptive_release(&p->lock)" rel

/-- `ws = sleepq_wait(c, word, sq, 0, 0)`: interrupted, or back once
the word is no longer `sq`. -/
def waitBody (seq : Ref) : Stmt := seqs [
  .assign "ws" sqWOKEN,
  .load "cs" seq,
  .«while» (.and (.eq (v "cs") (v "sq")) (.ne (v "ws") sqINTR)) (seqs [
    .choose "sg" (.lit 2),
    .ite (.ne (v "sg") (.lit 0)) (.assign "ws" sqINTR) .skip,
    .load "cs" seq])]

def waitR : Stmt := .call "ws = sleepq_wait(pipe_rchan(p), &p->rseq, sq, 0, 0)" (waitBody (rseqOf (v "p")))
def waitW : Stmt := .call "ws = sleepq_wait(pipe_wchan(p), &p->wseq, sq, 0, 0)" (waitBody (wseqOf (v "p")))

/-- `pipe_wake(c, word)`: the channel's word counted up and everyone
on the channel woken. -/
def wakeR : Stmt := .call "pipe_wake(pipe_rchan(p), &p->rseq)" (.fetchAdd "_" (rseqOf (v "p")) (.lit 1))
def wakeW : Stmt := .call "pipe_wake(pipe_wchan(p), &p->wseq)" (.fetchAdd "_" (wseqOf (v "p")) (.lit 1))

/-- `r = pipe_read(p, buf, n, nb)`: at most `n` bytes of what the ring
holds; with the ring empty, 0 at the end of the file, EAGAIN on a
non-blocking end, and otherwise a sleep until a writer or the last
writer's close. -/
def read (acq rel : Stmt) : Stmt := .block (
  .«while» .tt (seqs [
    lockP acq,
    .load "ln" (lenOf (v "p")),
    .ite (.ne (v "ln") (.lit 0))
      (seqs [
        .assign "got" (v "n"),
        .ite (.lt (v "ln") (v "n")) (.assign "got" (v "ln")) .skip,
        .load "hd" (headOf (v "p")),
        .ghost (.load "gt" (rtotOf (v "p"))),
        .assign "i" (.lit 0),
        .«while» (.lt (v "i") (v "got")) (seqs [
          .load "c" (ringOf (v "p") (.mod (.add (v "hd") (v "i")) pSize)),
          .store (rbufOf (v "i")) (v "c"),
          .assign "i" (.add (v "i") (.lit 1))]),
        .store (headOf (v "p")) (.mod (.add (v "hd") (v "got")) pSize),
        .store (lenOf (v "p")) (.sub (v "ln") (v "got")),
        .ghost (.store (rtotOf (v "p")) (.add (v "gt") (v "got"))),
        unlockP rel,
        wakeW,
        .assign "r" (v "got"),
        .ret])
      .skip,
    .load "wr" (writersOf (v "p")),
    .ite (.eq (v "wr") (.lit 0)) (seqs [unlockP rel, .assign "r" (.lit 0), .ret]) .skip,
    .ite (.ne (v "nb") (.lit 0)) (seqs [unlockP rel, .assign "r" errEAGAIN, .ret]) .skip,
    .load "sq" (rseqOf (v "p")),
    unlockP rel,
    waitR,
    .ite (.eq (v "ws") sqINTR) (seqs [.assign "r" errRESTART, .ret]) .skip]))

/-- `r = pipe_write(p, buf, n, nb)`: all `n` bytes, sleeping for room
as it goes; a write of at most PIPE_BUF goes in whole (`need`). With
no read end open, SIGPIPE to the caller's group and EPIPE, or the
count so far. -/
def write (acq rel : Stmt) : Stmt := .block (seqs [
  .assign "done" (.lit 0),
  .«while» (.lt (v "done") (v "n")) (seqs [
    lockP acq,
    .load "rd" (readersOf (v "p")),
    .ite (.eq (v "rd") (.lit 0))
      (seqs [
        unlockP rel,
        .ite (.ne (v "done") (.lit 0)) (seqs [.assign "r" (v "done"), .ret]) .skip,
        .prim "pipe_sigpipe",
        .assign "r" errEPIPE,
        .ret])
      .skip,
    .load "ln" (lenOf (v "p")),
    .assign "room" (.sub pSize (v "ln")),
    .assign "need" (.lit 1),
    .ite (.lt (v "n") (.add pBuf (.lit 1))) (.assign "need" (v "n")) .skip,
    .ite (.lt (v "room") (v "need"))
      (seqs [
        .ite (.ne (v "nb") (.lit 0))
          (seqs [
            unlockP rel,
            .ite (.ne (v "done") (.lit 0)) (.assign "r" (v "done")) (.assign "r" errEAGAIN),
            .ret])
          .skip,
        .load "sq" (wseqOf (v "p")),
        unlockP rel,
        waitW,
        .ite (.eq (v "ws") sqINTR)
          (seqs [
            .ite (.ne (v "done") (.lit 0)) (.assign "r" (v "done")) (.assign "r" errRESTART),
            .ret])
          .skip])
      (seqs [
        .assign "k" (.sub (v "n") (v "done")),
        .ite (.lt (v "room") (v "k")) (.assign "k" (v "room")) .skip,
        .load "hd" (headOf (v "p")),
        .ghost (.load "gt" (wtotOf (v "p"))),
        .assign "i" (.lit 0),
        .«while» (.lt (v "i") (v "k")) (seqs [
          .load "c" (wbufOf (.add (v "done") (v "i"))),
          .store (ringOf (v "p") (.mod (.add (.add (v "hd") (v "ln")) (v "i")) pSize)) (v "c"),
          .ghost (.store (histOf (v "p") (.add (v "gt") (v "i"))) (v "c")),
          .assign "i" (.add (v "i") (.lit 1))]),
        .store (lenOf (v "p")) (.add (v "ln") (v "k")),
        .ghost (.store (wtotOf (v "p")) (.add (v "gt") (v "k"))),
        .assign "done" (.add (v "done") (v "k")),
        unlockP rel,
        wakeR])]),
  .assign "r" (v "done")])

/-- `pipe_end_release(p, rdr)`: an end closes. Its count goes down
under the lock; the lock released, the other side is woken; then the
end's reference goes, and the pipe is freed by the second of its two
ends to get here. -/
def release (acq rel : Stmt) : Stmt := seqs [
  lockP acq,
  .ite (.ne (v "rdr") (.lit 0))
    (seqs [.load "e" (readersOf (v "p")), .store (readersOf (v "p")) (.sub (v "e") (.lit 1))])
    (seqs [.load "e" (writersOf (v "p")), .store (writersOf (v "p")) (.sub (v "e") (.lit 1))]),
  unlockP rel,
  .ite (.ne (v "rdr") (.lit 0)) wakeW wakeR,
  .fetchAdd "o" (closedOf (v "p")) (.lit 1),
  .ite (.eq (v "o") (.lit 1)) (.call "pipe_free(p)" (.xchg "_" (pliveOf (v "p")) (.lit 0))) .skip]

/-- `ev = pipe_read_poll(p)`: readable with bytes, hung up with no
writer. -/
def readPoll (acq rel : Stmt) : Stmt := seqs [
  lockP acq,
  .load "ln" (lenOf (v "p")),
  .load "wr" (writersOf (v "p")),
  unlockP rel,
  .assign "ev" (.lit 0),
  .ite (.ne (v "ln") (.lit 0)) (.assign "ev" (.add (v "ev") pollIN)) .skip,
  .ite (.eq (v "wr") (.lit 0)) (.assign "ev" (.add (v "ev") pollHUP)) .skip]

/-- `ev = pipe_write_poll(p)`: writable with room, in error with no
reader. -/
def writePoll (acq rel : Stmt) : Stmt := seqs [
  lockP acq,
  .load "ln" (lenOf (v "p")),
  .load "rd" (readersOf (v "p")),
  unlockP rel,
  .assign "ev" (.lit 0),
  .ite (.lt (v "ln") pSize) (.assign "ev" (.add (v "ev") pollOUT)) .skip,
  .ite (.eq (v "rd") (.lit 0)) (.assign "ev" (.add (v "ev") pollERR)) .skip]

/-- `np = pipe_alloc()`, the trusted allocator: a pipe not allocated,
made live, empty, with one end of each kind and neither gone; or none. The
proof's count of bytes read starts where the count written stands. -/
def allocBody : Stmt := seqs [
  .choose "np" (.lit (NP + 1)),
  .ite (.ne (v "np") (.lit 0))
    (seqs [
      .cas "ok" (pliveOf (v "np")) (.lit 0) (.lit 1),
      .ite (.eq (v "ok") (.lit 0))
        (seqs [
          .store (headOf (v "np")) (.lit 0),
          .store (lenOf (v "np")) (.lit 0),
          .ghost (seqs [.load "gt" (wtotOf (v "np")), .store (rtotOf (v "np")) (v "gt")]),
          .store (readersOf (v "np")) (.lit 1),
          .store (writersOf (v "np")) (.lit 1),
          .xchg "_" (closedOf (v "np")) (.lit 0)])
        (.assign "np" (.lit 0))])
    .skip]

/-- An `if` chain on the test's operation. -/
def opChain : Nat → List Stmt → Stmt
  | _, [] => .skip
  | _, [s] => s
  | k, s :: r => .ite (.eq (v "op") (.lit k)) s (opChain (k + 1) r)

/-- What every CPU in the proof runs, forever. `re` and `we` are the
read end and the write end it holds (the pipe, or 0). -/
def test (acq rel : Stmt) : Stmt :=
  .seq initCpu
  (.«while» .tt (seqs [
    .choose "op" (.lit 11),
    opChain 0 [
      -- 0: make a pipe
      .ite (.and (.eq (v "re") (.lit 0)) (.eq (v "we") (.lit 0)))
        (seqs [.call "np = pipe_alloc()" allocBody, .assign "re" (v "np"), .assign "we" (v "np")])
        .skip,
      -- 1: offer the read end
      .ite (.ne (v "re") (.lit 0))
        (seqs [.cas "bx" boxR (.lit 0) (v "re"),
               .ite (.eq (v "bx") (.lit 0)) (.assign "re" (.lit 0)) .skip])
        .skip,
      -- 2: take one
      .ite (.eq (v "re") (.lit 0)) (.xchg "re" boxR (.lit 0)) .skip,
      -- 3: offer the write end
      .ite (.ne (v "we") (.lit 0))
        (seqs [.cas "bx" boxW (.lit 0) (v "we"),
               .ite (.eq (v "bx") (.lit 0)) (.assign "we" (.lit 0)) .skip])
        .skip,
      -- 4: take one
      .ite (.eq (v "we") (.lit 0)) (.xchg "we" boxW (.lit 0)) .skip,
      -- 5: read
      .ite (.ne (v "re") (.lit 0))
        (seqs [.assign "p" (v "re"),
               .choose "n" (.lit (PSIZE + 2)),
               .choose "nb" (.lit 2),
               .call "r = pipe_read(p, buf, n, nb)" (read acq rel)])
        .skip,
      -- 6: write, of bytes the caller chose
      .ite (.ne (v "we") (.lit 0))
        (seqs [.assign "p" (v "we"),
               .choose "n" (.lit (PSIZE + 2)),
               .choose "nb" (.lit 2),
               .assign "i" (.lit 0),
               .«while» (.lt (v "i") (v "n")) (seqs [
                 .choose "c" (.lit 256),
                 .store (wbufOf (v "i")) (v "c"),
                 .assign "i" (.add (v "i") (.lit 1))]),
               .call "r = pipe_write(p, buf, n, nb)" (write acq rel)])
        .skip,
      -- 7: close the read end
      .ite (.ne (v "re") (.lit 0))
        (seqs [.assign "p" (v "re"), .assign "re" (.lit 0), .assign "rdr" (.lit 1),
               .call "pipe_end_release(p, rdr)" (release acq rel)])
        .skip,
      -- 8: close the write end
      .ite (.ne (v "we") (.lit 0))
        (seqs [.assign "p" (v "we"), .assign "we" (.lit 0), .assign "rdr" (.lit 0),
               .call "pipe_end_release(p, rdr)" (release acq rel)])
        .skip,
      -- 9: poll the read end
      .ite (.ne (v "re") (.lit 0))
        (seqs [.assign "p" (v "re"), .call "ev = pipe_read_poll(p)" (readPoll acq rel)])
        .skip,
      -- 10: poll the write end
      .ite (.ne (v "we") (.lit 0))
        (seqs [.assign "p" (v "we"), .call "ev = pipe_write_poll(p)" (writePoll acq rel)])
        .skip]]))

/-- The program the proofs are to be about: the lock by its
specification. -/
def prog : List Instr := compile (test absAcquire absRelease) 0

set_option maxRecDepth 16000 in
/-- The flat form, so pcs can be named in the invariant
(`#eval IO.println (progEqSource prog)` prints it). -/
theorem prog_eq : prog =
    [
      .xchg "_" (Ref.at "current" .cpu) (.add .cpu (.lit 1)),   -- 0
      .xchg "_" (Ref.at "state" (.add .cpu (.lit 1))) (.lit 1),   -- 1
      .br .tt 314,   -- 2
      .choose "op" (.lit 11),   -- 3
      .br (.eq (.var "op") (.lit 0)) 24,   -- 4
      .br (.and (.eq (.var "re") (.lit 0)) (.eq (.var "we") (.lit 0))) 23,   -- 5
      .choose "np" (.lit 3),   -- 6
      .br (.ne (.var "np") (.lit 0)) 20,   -- 7
      .cas "ok" (Ref.at "plive" (.var "np")) (.lit 0) (.lit 1),   -- 8
      .br (.eq (.var "ok") (.lit 0)) 18,   -- 9
      .store (Ref.at "head" (.var "np")) (.lit 0),   -- 10
      .store (Ref.at "len" (.var "np")) (.lit 0),   -- 11
      .load "gt" (Ref.at "wtot" (.var "np")),   -- 12
      .store (Ref.at "rtot" (.var "np")) (.var "gt"),   -- 13
      .store (Ref.at "readers" (.var "np")) (.lit 1),   -- 14
      .store (Ref.at "writers" (.var "np")) (.lit 1),   -- 15
      .xchg "_" (Ref.at "closed" (.var "np")) (.lit 0),   -- 16
      .jmp 19,   -- 17
      .assign "np" (.lit 0),   -- 18
      .jmp 20,   -- 19
      .assign "re" (.var "np"),   -- 20
      .assign "we" (.var "np"),   -- 21
      .jmp 23,   -- 22
      .jmp 313,   -- 23
      .br (.eq (.var "op") (.lit 1)) 32,   -- 24
      .br (.ne (.var "re") (.lit 0)) 31,   -- 25
      .cas "bx" (Ref.scalar "boxr") (.lit 0) (.var "re"),   -- 26
      .br (.eq (.var "bx") (.lit 0)) 30,   -- 27
      .assign "re" (.lit 0),   -- 28
      .jmp 30,   -- 29
      .jmp 31,   -- 30
      .jmp 313,   -- 31
      .br (.eq (.var "op") (.lit 2)) 37,   -- 32
      .br (.eq (.var "re") (.lit 0)) 36,   -- 33
      .xchg "re" (Ref.scalar "boxr") (.lit 0),   -- 34
      .jmp 36,   -- 35
      .jmp 313,   -- 36
      .br (.eq (.var "op") (.lit 3)) 45,   -- 37
      .br (.ne (.var "we") (.lit 0)) 44,   -- 38
      .cas "bx" (Ref.scalar "boxw") (.lit 0) (.var "we"),   -- 39
      .br (.eq (.var "bx") (.lit 0)) 43,   -- 40
      .assign "we" (.lit 0),   -- 41
      .jmp 43,   -- 42
      .jmp 44,   -- 43
      .jmp 313,   -- 44
      .br (.eq (.var "op") (.lit 4)) 50,   -- 45
      .br (.eq (.var "we") (.lit 0)) 49,   -- 46
      .xchg "we" (Ref.scalar "boxw") (.lit 0),   -- 47
      .jmp 49,   -- 48
      .jmp 313,   -- 49
      .br (.eq (.var "op") (.lit 5)) 116,   -- 50
      .br (.ne (.var "re") (.lit 0)) 115,   -- 51
      .assign "p" (.var "re"),   -- 52
      .choose "n" (.lit 4098),   -- 53
      .choose "nb" (.lit 2),   -- 54
      .br .tt 114,   -- 55
      .assign "l" (.var "p"),   -- 56
      .assign "me" .cpu,   -- 57
      .load "self" (Ref.at "current" (.var "me")),   -- 58
      .br .tt 65,   -- 59
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 60
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 64,   -- 61
      .jmp 65,   -- 62
      .jmp 64,   -- 63
      .jmp 59,   -- 64
      .load "ln" (Ref.at "len" (.var "p")),   -- 65
      .br (.ne (.var "ln") (.lit 0)) 87,   -- 66
      .assign "got" (.var "n"),   -- 67
      .br (.lt (.var "ln") (.var "n")) 71,   -- 68
      .assign "got" (.var "ln"),   -- 69
      .jmp 71,   -- 70
      .load "hd" (Ref.at "head" (.var "p")),   -- 71
      .load "gt" (Ref.at "rtot" (.var "p")),   -- 72
      .assign "i" (.lit 0),   -- 73
      .br (.lt (.var "i") (.var "got")) 79,   -- 74
      .load "c" (Ref.at "ring" (.add (.mul (.var "p") (.sym "PIPE_SIZE" 4096)) (.mod (.add (.var "hd") (.var "i")) (.sym "PIPE_SIZE" 4096)))),   -- 75
      .store (Ref.at "rbuf" (.add (.mul .cpu (.lit 8192)) (.var "i"))) (.var "c"),   -- 76
      .assign "i" (.add (.var "i") (.lit 1)),   -- 77
      .jmp 74,   -- 78
      .store (Ref.at "head" (.var "p")) (.mod (.add (.var "hd") (.var "got")) (.sym "PIPE_SIZE" 4096)),   -- 79
      .store (Ref.at "len" (.var "p")) (.sub (.var "ln") (.var "got")),   -- 80
      .store (Ref.at "rtot" (.var "p")) (.add (.var "gt") (.var "got")),   -- 81
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 82
      .fetchAdd "_" (Ref.at "wseq" (.var "p")) (.lit 1),   -- 83
      .assign "r" (.var "got"),   -- 84
      .jmp 114,   -- 85
      .jmp 87,   -- 86
      .load "wr" (Ref.at "writers" (.var "p")),   -- 87
      .br (.eq (.var "wr") (.lit 0)) 93,   -- 88
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 89
      .assign "r" (.lit 0),   -- 90
      .jmp 114,   -- 91
      .jmp 93,   -- 92
      .br (.ne (.var "nb") (.lit 0)) 98,   -- 93
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 94
      .assign "r" (.sym "ERR(EAGAIN)" 18446744073709551605),   -- 95
      .jmp 114,   -- 96
      .jmp 98,   -- 97
      .load "sq" (Ref.at "rseq" (.var "p")),   -- 98
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 99
      .assign "ws" (.sym "SLEEPQ_WOKEN" 1),   -- 100
      .load "cs" (Ref.at "rseq" (.var "p")),   -- 101
      .br (.and (.eq (.var "cs") (.var "sq")) (.ne (.var "ws") (.sym "SLEEPQ_INTR" 3))) 109,   -- 102
      .choose "sg" (.lit 2),   -- 103
      .br (.ne (.var "sg") (.lit 0)) 107,   -- 104
      .assign "ws" (.sym "SLEEPQ_INTR" 3),   -- 105
      .jmp 107,   -- 106
      .load "cs" (Ref.at "rseq" (.var "p")),   -- 107
      .jmp 102,   -- 108
      .br (.eq (.var "ws") (.sym "SLEEPQ_INTR" 3)) 113,   -- 109
      .assign "r" (.sym "ERR(ERESTARTSYS)" 18446744073709551104),   -- 110
      .jmp 114,   -- 111
      .jmp 113,   -- 112
      .jmp 55,   -- 113
      .jmp 115,   -- 114
      .jmp 313,   -- 115
      .br (.eq (.var "op") (.lit 6)) 205,   -- 116
      .br (.ne (.var "we") (.lit 0)) 204,   -- 117
      .assign "p" (.var "we"),   -- 118
      .choose "n" (.lit 4098),   -- 119
      .choose "nb" (.lit 2),   -- 120
      .assign "i" (.lit 0),   -- 121
      .br (.lt (.var "i") (.var "n")) 127,   -- 122
      .choose "c" (.lit 256),   -- 123
      .store (Ref.at "wbuf" (.add (.mul .cpu (.lit 8192)) (.var "i"))) (.var "c"),   -- 124
      .assign "i" (.add (.var "i") (.lit 1)),   -- 125
      .jmp 122,   -- 126
      .assign "done" (.lit 0),   -- 127
      .br (.lt (.var "done") (.var "n")) 202,   -- 128
      .assign "l" (.var "p"),   -- 129
      .assign "me" .cpu,   -- 130
      .load "self" (Ref.at "current" (.var "me")),   -- 131
      .br .tt 138,   -- 132
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 133
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 137,   -- 134
      .jmp 138,   -- 135
      .jmp 137,   -- 136
      .jmp 132,   -- 137
      .load "rd" (Ref.at "readers" (.var "p")),   -- 138
      .br (.eq (.var "rd") (.lit 0)) 149,   -- 139
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 140
      .br (.ne (.var "done") (.lit 0)) 145,   -- 141
      .assign "r" (.var "done"),   -- 142
      .jmp 203,   -- 143
      .jmp 145,   -- 144
      .prim "pipe_sigpipe",   -- 145
      .assign "r" (.sym "ERR(EPIPE)" 18446744073709551584),   -- 146
      .jmp 203,   -- 147
      .jmp 149,   -- 148
      .load "ln" (Ref.at "len" (.var "p")),   -- 149
      .assign "room" (.sub (.sym "PIPE_SIZE" 4096) (.var "ln")),   -- 150
      .assign "need" (.lit 1),   -- 151
      .br (.lt (.var "n") (.add (.sym "PIPE_BUF" 4096) (.lit 1))) 155,   -- 152
      .assign "need" (.var "n"),   -- 153
      .jmp 155,   -- 154
      .br (.lt (.var "room") (.var "need")) 183,   -- 155
      .br (.ne (.var "nb") (.lit 0)) 164,   -- 156
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 157
      .br (.ne (.var "done") (.lit 0)) 161,   -- 158
      .assign "r" (.var "done"),   -- 159
      .jmp 162,   -- 160
      .assign "r" (.sym "ERR(EAGAIN)" 18446744073709551605),   -- 161
      .jmp 203,   -- 162
      .jmp 164,   -- 163
      .load "sq" (Ref.at "wseq" (.var "p")),   -- 164
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 165
      .assign "ws" (.sym "SLEEPQ_WOKEN" 1),   -- 166
      .load "cs" (Ref.at "wseq" (.var "p")),   -- 167
      .br (.and (.eq (.var "cs") (.var "sq")) (.ne (.var "ws") (.sym "SLEEPQ_INTR" 3))) 175,   -- 168
      .choose "sg" (.lit 2),   -- 169
      .br (.ne (.var "sg") (.lit 0)) 173,   -- 170
      .assign "ws" (.sym "SLEEPQ_INTR" 3),   -- 171
      .jmp 173,   -- 172
      .load "cs" (Ref.at "wseq" (.var "p")),   -- 173
      .jmp 168,   -- 174
      .br (.eq (.var "ws") (.sym "SLEEPQ_INTR" 3)) 182,   -- 175
      .br (.ne (.var "done") (.lit 0)) 179,   -- 176
      .assign "r" (.var "done"),   -- 177
      .jmp 180,   -- 178
      .assign "r" (.sym "ERR(ERESTARTSYS)" 18446744073709551104),   -- 179
      .jmp 203,   -- 180
      .jmp 182,   -- 181
      .jmp 201,   -- 182
      .assign "k" (.sub (.var "n") (.var "done")),   -- 183
      .br (.lt (.var "room") (.var "k")) 187,   -- 184
      .assign "k" (.var "room"),   -- 185
      .jmp 187,   -- 186
      .load "hd" (Ref.at "head" (.var "p")),   -- 187
      .load "gt" (Ref.at "wtot" (.var "p")),   -- 188
      .assign "i" (.lit 0),   -- 189
      .br (.lt (.var "i") (.var "k")) 196,   -- 190
      .load "c" (Ref.at "wbuf" (.add (.mul .cpu (.lit 8192)) (.add (.var "done") (.var "i")))),   -- 191
      .store (Ref.at "ring" (.add (.mul (.var "p") (.sym "PIPE_SIZE" 4096)) (.mod (.add (.add (.var "hd") (.var "ln")) (.var "i")) (.sym "PIPE_SIZE" 4096)))) (.var "c"),   -- 192
      .store (Ref.at "hist" (.add (.mul (.add (.var "gt") (.var "i")) (.lit 3)) (.var "p"))) (.var "c"),   -- 193
      .assign "i" (.add (.var "i") (.lit 1)),   -- 194
      .jmp 190,   -- 195
      .store (Ref.at "len" (.var "p")) (.add (.var "ln") (.var "k")),   -- 196
      .store (Ref.at "wtot" (.var "p")) (.add (.var "gt") (.var "k")),   -- 197
      .assign "done" (.add (.var "done") (.var "k")),   -- 198
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 199
      .fetchAdd "_" (Ref.at "rseq" (.var "p")) (.lit 1),   -- 200
      .jmp 128,   -- 201
      .assign "r" (.var "done"),   -- 202
      .jmp 204,   -- 203
      .jmp 313,   -- 204
      .br (.eq (.var "op") (.lit 7)) 236,   -- 205
      .br (.ne (.var "re") (.lit 0)) 235,   -- 206
      .assign "p" (.var "re"),   -- 207
      .assign "re" (.lit 0),   -- 208
      .assign "rdr" (.lit 1),   -- 209
      .assign "l" (.var "p"),   -- 210
      .assign "me" .cpu,   -- 211
      .load "self" (Ref.at "current" (.var "me")),   -- 212
      .br .tt 219,   -- 213
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 214
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 218,   -- 215
      .jmp 219,   -- 216
      .jmp 218,   -- 217
      .jmp 213,   -- 218
      .br (.ne (.var "rdr") (.lit 0)) 223,   -- 219
      .load "e" (Ref.at "readers" (.var "p")),   -- 220
      .store (Ref.at "readers" (.var "p")) (.sub (.var "e") (.lit 1)),   -- 221
      .jmp 225,   -- 222
      .load "e" (Ref.at "writers" (.var "p")),   -- 223
      .store (Ref.at "writers" (.var "p")) (.sub (.var "e") (.lit 1)),   -- 224
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 225
      .br (.ne (.var "rdr") (.lit 0)) 229,   -- 226
      .fetchAdd "_" (Ref.at "wseq" (.var "p")) (.lit 1),   -- 227
      .jmp 230,   -- 228
      .fetchAdd "_" (Ref.at "rseq" (.var "p")) (.lit 1),   -- 229
      .fetchAdd "o" (Ref.at "closed" (.var "p")) (.lit 1),   -- 230
      .br (.eq (.var "o") (.lit 1)) 234,   -- 231
      .xchg "_" (Ref.at "plive" (.var "p")) (.lit 0),   -- 232
      .jmp 234,   -- 233
      .jmp 235,   -- 234
      .jmp 313,   -- 235
      .br (.eq (.var "op") (.lit 8)) 267,   -- 236
      .br (.ne (.var "we") (.lit 0)) 266,   -- 237
      .assign "p" (.var "we"),   -- 238
      .assign "we" (.lit 0),   -- 239
      .assign "rdr" (.lit 0),   -- 240
      .assign "l" (.var "p"),   -- 241
      .assign "me" .cpu,   -- 242
      .load "self" (Ref.at "current" (.var "me")),   -- 243
      .br .tt 250,   -- 244
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 245
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 249,   -- 246
      .jmp 250,   -- 247
      .jmp 249,   -- 248
      .jmp 244,   -- 249
      .br (.ne (.var "rdr") (.lit 0)) 254,   -- 250
      .load "e" (Ref.at "readers" (.var "p")),   -- 251
      .store (Ref.at "readers" (.var "p")) (.sub (.var "e") (.lit 1)),   -- 252
      .jmp 256,   -- 253
      .load "e" (Ref.at "writers" (.var "p")),   -- 254
      .store (Ref.at "writers" (.var "p")) (.sub (.var "e") (.lit 1)),   -- 255
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 256
      .br (.ne (.var "rdr") (.lit 0)) 260,   -- 257
      .fetchAdd "_" (Ref.at "wseq" (.var "p")) (.lit 1),   -- 258
      .jmp 261,   -- 259
      .fetchAdd "_" (Ref.at "rseq" (.var "p")) (.lit 1),   -- 260
      .fetchAdd "o" (Ref.at "closed" (.var "p")) (.lit 1),   -- 261
      .br (.eq (.var "o") (.lit 1)) 265,   -- 262
      .xchg "_" (Ref.at "plive" (.var "p")) (.lit 0),   -- 263
      .jmp 265,   -- 264
      .jmp 266,   -- 265
      .jmp 313,   -- 266
      .br (.eq (.var "op") (.lit 9)) 291,   -- 267
      .br (.ne (.var "re") (.lit 0)) 290,   -- 268
      .assign "p" (.var "re"),   -- 269
      .assign "l" (.var "p"),   -- 270
      .assign "me" .cpu,   -- 271
      .load "self" (Ref.at "current" (.var "me")),   -- 272
      .br .tt 279,   -- 273
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 274
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 278,   -- 275
      .jmp 279,   -- 276
      .jmp 278,   -- 277
      .jmp 273,   -- 278
      .load "ln" (Ref.at "len" (.var "p")),   -- 279
      .load "wr" (Ref.at "writers" (.var "p")),   -- 280
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 281
      .assign "ev" (.lit 0),   -- 282
      .br (.ne (.var "ln") (.lit 0)) 286,   -- 283
      .assign "ev" (.add (.var "ev") (.sym "POLLIN" 1)),   -- 284
      .jmp 286,   -- 285
      .br (.eq (.var "wr") (.lit 0)) 289,   -- 286
      .assign "ev" (.add (.var "ev") (.sym "POLLHUP" 16)),   -- 287
      .jmp 289,   -- 288
      .jmp 290,   -- 289
      .jmp 313,   -- 290
      .br (.ne (.var "we") (.lit 0)) 313,   -- 291
      .assign "p" (.var "we"),   -- 292
      .assign "l" (.var "p"),   -- 293
      .assign "me" .cpu,   -- 294
      .load "self" (Ref.at "current" (.var "me")),   -- 295
      .br .tt 302,   -- 296
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 297
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 301,   -- 298
      .jmp 302,   -- 299
      .jmp 301,   -- 300
      .jmp 296,   -- 301
      .load "ln" (Ref.at "len" (.var "p")),   -- 302
      .load "rd" (Ref.at "readers" (.var "p")),   -- 303
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 304
      .assign "ev" (.lit 0),   -- 305
      .br (.lt (.var "ln") (.sym "PIPE_SIZE" 4096)) 309,   -- 306
      .assign "ev" (.add (.var "ev") (.sym "POLLOUT" 4)),   -- 307
      .jmp 309,   -- 308
      .br (.eq (.var "rd") (.lit 0)) 312,   -- 309
      .assign "ev" (.add (.var "ev") (.sym "POLLERR" 8)),   -- 310
      .jmp 312,   -- 311
      .jmp 313,   -- 312
      .jmp 2   -- 313
    ] := by
  decide

end Files.Pipe
