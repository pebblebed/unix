-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Sem
import model.Tactics

/-!
# files/eventfd.lean

The eventfd (files/INVARIANTS.md, "file_ops", eventfd; PLAN.md, n1d):
the program. An eventfd is a counter of at most EFD_MAX (2^64 - 2)
and a sequence word its one wait channel compares. The model's words,
per eventfd `e` (1..NE in the test): `count` and `seq`.

There is no lock. The pipe (files/pipe2.lean) keeps a ring under an
adaptive lock; a counter is one word, and every change of it here is
one compare-and-exchange: a read takes the whole count (the exchange
of the count it loaded, not zero, for zero), a write adds (the
exchange of the count it loaded for that plus `v`, when the sum is at
most EFD_MAX). A failed exchange starts the call again. The sequence
word is counted up by `eventfd_wake` after every exchange that
succeeded. So the program has no plain store, and its theorems hold of
x86-TSO runs by `Model.ReachT_storeFree` (files/eventfd_inv.lean).

## The calls the module makes and does not emit

`sleepq_wait(c, word, sq, 0, 0)` (scheduler/sleepq.h), to this
module as to the pipe: it returns SLEEPQ_INTR, or it returns once the
word is no longer `sq` (`waitBody`). `eventfd_wake(e)`
(files/eventfd_prims.h, trusted): the sequence word counted up under
the channel's sleep-queue lock, everyone on the channel woken, poll
notified (`wakeBody`: the count). A caller sleeps only after it has
read the sequence word and then found, by a second load of the count,
that it still cannot go on; `no_lost_wakeup` (eventfd_inv.lean) is
what that order buys.

The record is made by eventfd_create and freed by its file's release
(files/eventfd_alloc.c, trusted): a caller inside an operation holds a
reference to the open file (files/fdg.lean), so the record outlives
every call on it. The model's eventfds are there from the start.

## What a call answers

`r = eventfd_read(e, nb)`: the count taken, never zero; or 0 on a
non-blocking eventfd whose count is zero (the caller's EAGAIN); or
EVENTFD_INTR, 2^64 - 1, which no count is, when a signal ends the
sleep. `r = eventfd_write(e, v, nb)`: 0, or ERR(EINVAL) for a `v` of
2^64 - 1, ERR(EAGAIN), ERR(ERESTARTSYS). `ev = eventfd_poll(e)`:
POLLIN with a count not zero, POLLOUT with room for a write of 1.

## The test

Every CPU, forever: picks an eventfd and reads it, writes it or polls
it, with any value and either blocking mode.
-/

set_option warningAsError true

namespace Files.Eventfd
open Model

/-- Eventfds are 1..NE in the test. -/
def NE : Nat := 2
/-- `EFD_MAX`, the largest count: 2^64 - 2, as Linux has it. -/
def EMAX : Nat := 2 ^ 64 - 2

def efdMax : Expr := .sym "EFD_MAX" EMAX
def efdIntr : Expr := .sym "EVENTFD_INTR" (2 ^ 64 - 1)
def u64Max : Expr := .sym "UINT64_MAX" (2 ^ 64 - 1)
def errEAGAIN : Expr := .sym "ERR(EAGAIN)" (2 ^ 64 - 11)
def errEINVAL : Expr := .sym "ERR(EINVAL)" (2 ^ 64 - 22)
def errRESTART : Expr := .sym "ERR(ERESTARTSYS)" (2 ^ 64 - 512)
def sqWOKEN : Expr := .sym "SLEEPQ_WOKEN" 1
def sqINTR : Expr := .sym "SLEEPQ_INTR" 3
def pollIN : Expr := .sym "POLLIN" 1
def pollOUT : Expr := .sym "POLLOUT" 4

def v (x : String) : Expr := .var x

def countOf (e : Expr) : Ref := Ref.at "count" e
def seqOf (e : Expr) : Ref := Ref.at "seq" e

/-- A statement list as a sequence. -/
def seqs : List Stmt → Stmt
  | [] => .skip
  | [s] => s
  | s :: r => .seq s (seqs r)

/-- `ws = sleepq_wait(c, word, sq, 0, 0)`: interrupted, or back once
the word is no longer `sq`. -/
def waitBody : Stmt := seqs [
  .assign "ws" sqWOKEN,
  .load "cs" (seqOf (v "e")),
  .«while» (.and (.eq (v "cs") (v "sq")) (.ne (v "ws") sqINTR)) (seqs [
    .choose "sg" (.lit 2),
    .ite (.ne (v "sg") (.lit 0)) (.assign "ws" sqINTR) .skip,
    .load "cs" (seqOf (v "e"))])]

def wait : Stmt := .call "ws = sleepq_wait(eventfd_chan(e), &e->seq, sq, 0, 0)" waitBody

/-- `eventfd_wake(e)`: the sequence word counted up and everyone on
the channel woken. -/
def wake : Stmt := .call "eventfd_wake(e)" (.fetchAdd "_" (seqOf (v "e")) (.lit 1))

/-- `r = eventfd_read(e, nb)`: the whole count, taken by one exchange;
with the count zero, 0 on a non-blocking eventfd, and otherwise a
sleep until a write. -/
def read : Stmt := .block (
  .«while» .tt (seqs [
    .load "c" (countOf (v "e")),
    .ite (.ne (v "c") (.lit 0))
      (seqs [
        .cas "old" (countOf (v "e")) (v "c") (.lit 0),
        .ite (.eq (v "old") (v "c")) (seqs [wake, .assign "r" (v "c"), .ret]) .skip])
      (seqs [
        .ite (.ne (v "nb") (.lit 0)) (seqs [.assign "r" (.lit 0), .ret]) .skip,
        .load "sq" (seqOf (v "e")),
        .load "c" (countOf (v "e")),
        .ite (.eq (v "c") (.lit 0))
          (seqs [
            wait,
            .ite (.eq (v "ws") sqINTR) (seqs [.assign "r" efdIntr, .ret]) .skip])
          .skip])]))

/-- `r = eventfd_write(e, v, nb)`: `v` added by one exchange when the
sum is at most EFD_MAX; with no room, EAGAIN on a non-blocking
eventfd, and otherwise a sleep until a read. -/
def write : Stmt := .block (seqs [
  .ite (.eq (v "v") u64Max) (seqs [.assign "r" errEINVAL, .ret]) .skip,
  .«while» .tt (seqs [
    .load "c" (countOf (v "e")),
    .ite (.lt (.sub efdMax (v "c")) (v "v"))
      (seqs [
        .ite (.ne (v "nb") (.lit 0)) (seqs [.assign "r" errEAGAIN, .ret]) .skip,
        .load "sq" (seqOf (v "e")),
        .load "c" (countOf (v "e")),
        .ite (.lt (.sub efdMax (v "c")) (v "v"))
          (seqs [
            wait,
            .ite (.eq (v "ws") sqINTR) (seqs [.assign "r" errRESTART, .ret]) .skip])
          .skip])
      (seqs [
        .cas "old" (countOf (v "e")) (v "c") (.add (v "c") (v "v")),
        .ite (.eq (v "old") (v "c")) (seqs [wake, .assign "r" (.lit 0), .ret]) .skip])])])

/-- `ev = eventfd_poll(e)`: readable with a count, writable with room
for a write of 1. -/
def poll : Stmt := seqs [
  .load "c" (countOf (v "e")),
  .assign "ev" (.lit 0),
  .ite (.ne (v "c") (.lit 0)) (.assign "ev" (.add (v "ev") pollIN)) .skip,
  .ite (.lt (v "c") efdMax) (.assign "ev" (.add (v "ev") pollOUT)) .skip]

/-- What every CPU in the proof runs, forever. -/
def test : Stmt :=
  .«while» .tt (seqs [
    .choose "e" (.lit (NE + 1)),
    .choose "op" (.lit 3),
    .ite (.ne (v "e") (.lit 0))
      (.ite (.eq (v "op") (.lit 0))
        (seqs [.choose "nb" (.lit 2), .call "r = eventfd_read(e, nb)" read])
        (.ite (.eq (v "op") (.lit 1))
          (seqs [.choose "v" (.lit (2 ^ 64)), .choose "nb" (.lit 2),
                 .call "r = eventfd_write(e, v, nb)" write])
          (.call "ev = eventfd_poll(e)" poll)))
      .skip])

def prog : List Instr := compile test 0

set_option maxRecDepth 16000 in
/-- The flat form, so pcs can be named in the invariant
(`#eval IO.println (progEqSource prog)` prints it). -/
theorem prog_eq : prog =
    [
      .br .tt 89,   -- 0
      .choose "e" (.lit 3),   -- 1
      .choose "op" (.lit 3),   -- 2
      .br (.ne (.var "e") (.lit 0)) 88,   -- 3
      .br (.eq (.var "op") (.lit 0)) 39,   -- 4
      .choose "nb" (.lit 2),   -- 5
      .br .tt 38,   -- 6
      .load "c" (Ref.at "count" (.var "e")),   -- 7
      .br (.ne (.var "c") (.lit 0)) 16,   -- 8
      .cas "old" (Ref.at "count" (.var "e")) (.var "c") (.lit 0),   -- 9
      .br (.eq (.var "old") (.var "c")) 15,   -- 10
      .fetchAdd "_" (Ref.at "seq" (.var "e")) (.lit 1),   -- 11
      .assign "r" (.var "c"),   -- 12
      .jmp 38,   -- 13
      .jmp 15,   -- 14
      .jmp 37,   -- 15
      .br (.ne (.var "nb") (.lit 0)) 20,   -- 16
      .assign "r" (.lit 0),   -- 17
      .jmp 38,   -- 18
      .jmp 20,   -- 19
      .load "sq" (Ref.at "seq" (.var "e")),   -- 20
      .load "c" (Ref.at "count" (.var "e")),   -- 21
      .br (.eq (.var "c") (.lit 0)) 37,   -- 22
      .assign "ws" (.sym "SLEEPQ_WOKEN" 1),   -- 23
      .load "cs" (Ref.at "seq" (.var "e")),   -- 24
      .br (.and (.eq (.var "cs") (.var "sq")) (.ne (.var "ws") (.sym "SLEEPQ_INTR" 3))) 32,   -- 25
      .choose "sg" (.lit 2),   -- 26
      .br (.ne (.var "sg") (.lit 0)) 30,   -- 27
      .assign "ws" (.sym "SLEEPQ_INTR" 3),   -- 28
      .jmp 30,   -- 29
      .load "cs" (Ref.at "seq" (.var "e")),   -- 30
      .jmp 25,   -- 31
      .br (.eq (.var "ws") (.sym "SLEEPQ_INTR" 3)) 36,   -- 32
      .assign "r" (.sym "EVENTFD_INTR" 18446744073709551615),   -- 33
      .jmp 38,   -- 34
      .jmp 36,   -- 35
      .jmp 37,   -- 36
      .jmp 6,   -- 37
      .jmp 87,   -- 38
      .br (.eq (.var "op") (.lit 1)) 79,   -- 39
      .choose "v" (.lit 18446744073709551616),   -- 40
      .choose "nb" (.lit 2),   -- 41
      .br (.eq (.var "v") (.sym "UINT64_MAX" 18446744073709551615)) 46,   -- 42
      .assign "r" (.sym "ERR(EINVAL)" 18446744073709551594),   -- 43
      .jmp 78,   -- 44
      .jmp 46,   -- 45
      .br .tt 78,   -- 46
      .load "c" (Ref.at "count" (.var "e")),   -- 47
      .br (.lt (.sub (.sym "EFD_MAX" 18446744073709551614) (.var "c")) (.var "v")) 71,   -- 48
      .br (.ne (.var "nb") (.lit 0)) 53,   -- 49
      .assign "r" (.sym "ERR(EAGAIN)" 18446744073709551605),   -- 50
      .jmp 78,   -- 51
      .jmp 53,   -- 52
      .load "sq" (Ref.at "seq" (.var "e")),   -- 53
      .load "c" (Ref.at "count" (.var "e")),   -- 54
      .br (.lt (.sub (.sym "EFD_MAX" 18446744073709551614) (.var "c")) (.var "v")) 70,   -- 55
      .assign "ws" (.sym "SLEEPQ_WOKEN" 1),   -- 56
      .load "cs" (Ref.at "seq" (.var "e")),   -- 57
      .br (.and (.eq (.var "cs") (.var "sq")) (.ne (.var "ws") (.sym "SLEEPQ_INTR" 3))) 65,   -- 58
      .choose "sg" (.lit 2),   -- 59
      .br (.ne (.var "sg") (.lit 0)) 63,   -- 60
      .assign "ws" (.sym "SLEEPQ_INTR" 3),   -- 61
      .jmp 63,   -- 62
      .load "cs" (Ref.at "seq" (.var "e")),   -- 63
      .jmp 58,   -- 64
      .br (.eq (.var "ws") (.sym "SLEEPQ_INTR" 3)) 69,   -- 65
      .assign "r" (.sym "ERR(ERESTARTSYS)" 18446744073709551104),   -- 66
      .jmp 78,   -- 67
      .jmp 69,   -- 68
      .jmp 70,   -- 69
      .jmp 77,   -- 70
      .cas "old" (Ref.at "count" (.var "e")) (.var "c") (.add (.var "c") (.var "v")),   -- 71
      .br (.eq (.var "old") (.var "c")) 77,   -- 72
      .fetchAdd "_" (Ref.at "seq" (.var "e")) (.lit 1),   -- 73
      .assign "r" (.lit 0),   -- 74
      .jmp 78,   -- 75
      .jmp 77,   -- 76
      .jmp 46,   -- 77
      .jmp 87,   -- 78
      .load "c" (Ref.at "count" (.var "e")),   -- 79
      .assign "ev" (.lit 0),   -- 80
      .br (.ne (.var "c") (.lit 0)) 84,   -- 81
      .assign "ev" (.add (.var "ev") (.sym "POLLIN" 1)),   -- 82
      .jmp 84,   -- 83
      .br (.lt (.var "c") (.sym "EFD_MAX" 18446744073709551614)) 87,   -- 84
      .assign "ev" (.add (.var "ev") (.sym "POLLOUT" 4)),   -- 85
      .jmp 87,   -- 86
      .jmp 88,   -- 87
      .jmp 0   -- 88
    ] := by
  decide

end Files.Eventfd
