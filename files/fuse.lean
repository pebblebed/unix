-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Sem
import model.Tactics

/-!
# files/fuse.lean

The kernel's side of a FUSE connection (files/INVARIANTS.md,
"file_ops", fuse; PLAN.md, u1c; doc/fuse-survey.md, section 2): the
program. A connection is what one open of /dev/fuse makes: requests
the kernel sends, a daemon's threads read, and the daemon answers by
their unique ids. No filesystem is attached to it here: a request is
bytes.

## The structure, and why there is no lock

A connection holds FUSE_REQ_MAX request slots. A slot is one word,
`state[i]`, and the request's fields beside it (files/fuse_prims.h,
not modelled). The word is 0 for a free slot and otherwise

    ticket * FUSE_UNIQ_STEP + phase + i

with `i` the slot's own index (below FUSE_REQ_MAX), the phase a
multiple of FUSE_REQ_MAX below FUSE_UNIQ_STEP, and the ticket the
value a sender drew from the connection's counter `ctr`, plus one.
A request's unique id, the number the daemon reads and must answer
with, is its word with the phase taken out: `ticket *
FUSE_UNIQ_STEP + i`. The counter only counts up, so a unique id is
never used twice in a connection. It is 64 bits wide with the low
ten for the phase and the slot: a wrap needs 2^54 requests on one
connection.

The phases, and who moves a word from each:

    FREE (0)   a sender's claim, by compare-and-swap, to FILL
    FILL       the claiming sender, writing the fields: to PEND, or
               to PENDN for a request that expects no reply
    PEND       queued. A reader's claim to READ; the abort to DONEA;
               the sender itself to FREE (a fatal signal)
    PENDN      queued, no reply expected and no sender waiting. A
               reader's claim to READN; the abort, or the sender on
               seeing the abort, to FREE
    READ       one reader, copying the request out: to SENT
    READN      one reader, copying it out: to FREE
    SENT       with the daemon. A reply's claim, by a
               compare-and-swap of the unique id it names, to ANSW;
               the abort (or the reader on seeing it) to DONEA; the
               sender to FREE (a fatal signal: the request forgotten)
    ANSW       one writer, copying the reply in: to DONE
    DONE       answered: the sender collects and frees
    DONEA      the connection was aborted first: the sender answers
               ENOTCONN and frees

Every one of these moves is one compare-and-swap of the whole word
from the value the mover saw, or an exchange by the one CPU the
phase gives the slot to (FILL, READ, READN, ANSW, and DONE and
DONEA, which are the sender's). So "the queue of pending requests"
is the slots in PEND and PENDN, "the table of requests sent" is the
slots in SENT, and a reply finds its request without a search: the
unique id's low digits are the slot, and the compare-and-swap of
`unique + SENT` succeeds only on that request while it is awaited.
A reply's id is the daemon's to choose, so `fuse_reply` first checks
that it has no phase in it (`uq % FUSE_UNIQ_STEP` is a slot index):
without that an id with a phase added would pass for the request in
another phase (files/fuse_sim.py, `nocheck`).

No lock is taken, so none is held across a sleep, and a daemon that
stops, dies or lies holds nothing of the kernel's. What a lock's
section would bound is here the scans, FUSE_REQ_MAX words each: a
sender's for a free slot, a reader's for a queued request, the
abort's over every slot. The order requests are read in is the
slots' and not the order they were queued in (the reference
kernel's queue is first in, first out); a queued request is passed
over only for one in a lower slot. A sender that finds every slot
taken (FUSE_REQ_MAX requests in flight on the connection) does not
sleep on a word: it pauses a tick (`fuse_pause`) and looks again,
unless its thread is dying or the connection is aborted.

The program has no plain store: every word is written by an
exchange, a compare-and-swap or a counted add. Its theorems
therefore hold of x86-TSO runs (files/fuse_step.lean, `fuse_tso`).
The request's fields are plain memory, written and read only by the
CPU a phase gives the slot to (`own_excl`), and every phase is
entered and left by a locked instruction, which drains the writer's
store buffer first: the fields are not in the model, and that
argument is this paragraph's, not a theorem.

## The words

`mounted`, 0 until the mount; `abort`, 0 until the connection ends;
`ctr`, the tickets drawn; `rseq`, the readers' wait word;
`state[i]`; `seq[i]`, the wait word of slot `i`'s sender. One
connection is modelled: a call names its connection and touches that
connection's words only, so two connections share nothing and the
theorems are of each.

## The calls the module makes and does not emit

* `fuse_wake_readers(c)`, `fuse_wake_slot(c, i)`: the wait word
  counted up under its channel's sleep-queue lock and everyone on
  the channel woken (the first also notifies poll); as the
  eventfd's wake (`fetchAdd`).
* `ws = fuse_wait_readers(c, sq)`, `fuse_wait_slot(c, i, sq)`: back
  with SLEEPQ_INTR, or back once the word is no longer `sq`
  (`waitBody`, the eventfd's). The readers' is sleepq_wait as it
  is. The sender's returns when a fatal signal's kick arrives and
  does not end a wait for a signal that is caught
  (files/fuse_prims.h says how); the program asks of it only what
  `waitBody` says, and tests again whatever it answers.
* `fuse_pause()`: a sleep of a tick; nothing of the model's.
* `fat = fuse_fatal()`: whether the calling thread is dying (its
  group has a fatal signal, is exiting, or is being replaced by an
  exec): any answer at any time (`choose`).
* `fuse_slot_fill(c, i, uq, q)`, `fuse_slot_out(c, i)`, `r =
  fuse_slot_in(c, i, buf, len)`, `r = fuse_slot_result(c, i, q)`:
  the fields written from the request `q`; the request's header and
  argument copied to the calling thread's stage; the reply's error
  and bytes copied to the sender's buffer, the answer the write's;
  the reply's error or length handed to the sender. Each touches
  only slot `i`'s fields and the caller's own memory, and is called
  only in a phase that gives its caller the slot.

## What a call answers

`r = fuse_send(c, q, nr)`: the request `q` sent. With `nr` not 0 no
reply is expected and the answer is 0 at once (ERR(ENOTCONN) on an
aborted connection). Otherwise the sender sleeps for the reply and
answers what `fuse_slot_result` hands it; ERR(ENOTCONN) when the
connection is or becomes aborted; ERR(EINTR) when the thread is
dying, the request then forgotten. `r = fuse_take(c, nb)`: 1, one
request in the caller's stage; 0 with none queued on a non-blocking
file (the caller's EAGAIN); ERR(ERESTARTSYS) when a signal ends the
sleep; ERR(EPERM) before the mount; ERR(ENODEV) once aborted. `r =
fuse_reply(c, uq, buf, len)`: `fuse_slot_in`'s answer for the
request `uq` names while it is awaited; ERR(ENOENT) for any other
id, a second reply, a reply to a request that expects none, a late
one; ERR(EPERM) before the mount. `fuse_abort(c)`: the connection
ended, every waiter answered. `ev = fuse_poll(c)`: POLLERR before
the mount and after the abort; otherwise POLLOUT, and POLLIN with a
request queued. `old = fuse_mount(c)`: 0, the connection now
mounted, or 1 if it was.

## The test

Every CPU, forever: sends (either kind), takes (either mode),
replies with any id at all, aborts, polls or mounts. So the daemon
is any adversary: it answers in any order, with ids it never read,
twice, or never, and the connection ends at any moment.
-/

set_option warningAsError true

namespace Files.Fuse
open Model

def RM : Expr := .sym "FUSE_REQ_MAX" 64
def K : Expr := .sym "FUSE_UNIQ_STEP" 1024
def pFILL : Expr := .sym "FUSE_FILL" 64
def pPEND : Expr := .sym "FUSE_PEND" 128
def pPENDN : Expr := .sym "FUSE_PENDN" 192
def pSENT : Expr := .sym "FUSE_SENT" 384
def pANSW : Expr := .sym "FUSE_ANSW" 448
def pDONE : Expr := .sym "FUSE_DONE" 512
def pDONEA : Expr := .sym "FUSE_DONEA" 576
/-- A queued word to its reader's phase (PEND to READ, PENDN to
READN). -/
def dREAD : Expr := .sym "FUSE_TO_READ" 128
/-- A PEND word to SENT, to DONEA; a SENT word to DONEA. -/
def dSENT : Expr := .sym "FUSE_PEND_TO_SENT" 256
def dPDA : Expr := .sym "FUSE_PEND_TO_DONEA" 448
def dSDA : Expr := .sym "FUSE_SENT_TO_DONEA" 192
def errRESTART : Expr := .sym "ERR(ERESTARTSYS)" (2 ^ 64 - 512)
def errEPERM : Expr := .sym "ERR(EPERM)" (2 ^ 64 - 1)
def errENOENT : Expr := .sym "ERR(ENOENT)" (2 ^ 64 - 2)
def errEINTR : Expr := .sym "ERR(EINTR)" (2 ^ 64 - 4)
def errENODEV : Expr := .sym "ERR(ENODEV)" (2 ^ 64 - 19)
def errENOTCONN : Expr := .sym "ERR(ENOTCONN)" (2 ^ 64 - 107)
def sqWOKEN : Expr := .sym "SLEEPQ_WOKEN" 1
def sqINTR : Expr := .sym "SLEEPQ_INTR" 3
def pollIN : Expr := .sym "POLLIN" 1
def pollOUT : Expr := .sym "POLLOUT" 4
def pollERR : Expr := .sym "POLLERR" 8

def v (x : String) : Expr := .var x

def mountedR : Ref := Ref.scalar "mounted"
def abortR : Ref := Ref.scalar "abort"
def ctrR : Ref := Ref.scalar "ctr"
def rseqR : Ref := Ref.scalar "rseq"
def stateOf (e : Expr) : Ref := Ref.at "state" e
def seqOf (e : Expr) : Ref := Ref.at "seq" e

/-- A statement list as a sequence. -/
def seqs : List Stmt → Stmt
  | [] => .skip
  | [s] => s
  | s :: r => .seq s (seqs r)

/-- A wait on the word `w`: interrupted, or back once the word is no
longer `sq`. -/
def waitBody (w : Ref) : Stmt := seqs [
  .assign "ws" sqWOKEN,
  .load "cs" w,
  .«while» (.and (.eq (v "cs") (v "sq")) (.ne (v "ws") sqINTR)) (seqs [
    .choose "sg" (.lit 2),
    .ite (.ne (v "sg") (.lit 0)) (.assign "ws" sqINTR) .skip,
    .load "cs" w])]

def waitR : Stmt := .call "ws = fuse_wait_readers(c, sq)" (waitBody rseqR)
def waitS : Stmt := .call "fuse_wait_slot(c, i, sq)" (waitBody (seqOf (v "i")))

def wakeR : Stmt := .call "fuse_wake_readers(c)" (.fetchAdd "_" rseqR (.lit 1))
def wakeS : Stmt := .call "fuse_wake_slot(c, i)" (.fetchAdd "_" (seqOf (v "i")) (.lit 1))

def fatal : Stmt := .call "fat = fuse_fatal()" (.choose "fat" (.lit 2))

/-- The unique id of the request with ticket `u + 1` in slot `i`. -/
def uqE : Expr := .add (.add (.mul (v "u") K) K) (v "i")

def st (i : Expr) : Ref := stateOf i

/-- `r = fuse_send(c, q, nr)`. -/
def send : Stmt := .block (seqs [
  .load "ab" abortR,
  .ite (.ne (v "ab") (.lit 0)) (seqs [.assign "r" errENOTCONN, .ret]) .skip,
  .fetchAdd "u" ctrR (.lit 1),
  .assign "got" (.lit 0),
  .«while» (.eq (v "got") (.lit 0)) (seqs [
    .assign "i" (.lit 0),
    .«while» (.and (.lt (v "i") RM) (.eq (v "got") (.lit 0))) (seqs [
      .cas "old" (st (v "i")) (.lit 0) (.add uqE pFILL),
      .ite (.eq (v "old") (.lit 0))
        (.assign "got" (.lit 1))
        (.assign "i" (.add (v "i") (.lit 1)))]),
    .ite (.eq (v "got") (.lit 0)) (seqs [
      .call "fuse_pause()" .skip,
      fatal,
      .ite (.ne (v "fat") (.lit 0)) (seqs [.assign "r" errEINTR, .ret]) .skip,
      .load "ab" abortR,
      .ite (.ne (v "ab") (.lit 0)) (seqs [.assign "r" errENOTCONN, .ret]) .skip]) .skip]),
  .assign "uq" uqE,
  .call "fuse_slot_fill(c, i, uq, q)" .skip,
  .ite (.ne (v "nr") (.lit 0))
    (.xchg "_" (st (v "i")) (.add (v "uq") pPENDN))
    (.xchg "_" (st (v "i")) (.add (v "uq") pPEND)),
  wakeR,
  .load "ab" abortR,
  .ite (.ne (v "nr") (.lit 0)) (seqs [
    .assign "r" (.lit 0),
    .ite (.ne (v "ab") (.lit 0)) (seqs [
      .assign "r" errENOTCONN,
      .cas "old" (st (v "i")) (.add (v "uq") pPENDN) (.lit 0)]) .skip,
    .ret]) .skip,
  .ite (.ne (v "ab") (.lit 0))
    (.cas "old" (st (v "i")) (.add (v "uq") pPEND) (.add (v "uq") pDONEA)) .skip,
  .assign "fin" (.lit 0),
  .«while» (.eq (v "fin") (.lit 0)) (seqs [
    .load "sq" (seqOf (v "i")),
    .load "st" (st (v "i")),
    .ite (.eq (v "st") (.add (v "uq") pDONE))
      (seqs [.call "r = fuse_slot_result(c, i, q)" (.choose "r" (.lit (2 ^ 64))),
             .assign "fin" (.lit 1)])
      (.ite (.eq (v "st") (.add (v "uq") pDONEA))
        (seqs [.assign "r" errENOTCONN, .assign "fin" (.lit 1)])
        (seqs [
          fatal,
          .ite (.and (.ne (v "fat") (.lit 0))
                 (.or (.eq (v "st") (.add (v "uq") pPEND)) (.eq (v "st") (.add (v "uq") pSENT))))
            (seqs [
              .cas "old" (st (v "i")) (v "st") (.lit 0),
              .ite (.eq (v "old") (v "st")) (seqs [.assign "r" errEINTR, .ret]) .skip])
            waitS]))]),
  .xchg "_" (st (v "i")) (.lit 0)])

/-- `r = fuse_take(c, nb)`. -/
def take : Stmt := .block (seqs [
  .load "m" mountedR,
  .ite (.eq (v "m") (.lit 0)) (seqs [.assign "r" errEPERM, .ret]) .skip,
  .assign "armed" (.lit 0),
  .«while» .tt (seqs [
    .load "ab" abortR,
    .ite (.ne (v "ab") (.lit 0)) (seqs [.assign "r" errENODEV, .ret]) .skip,
    .assign "i" (.lit 0),
    .«while» (.lt (v "i") RM) (seqs [
      .load "st" (st (v "i")),
      .ite (.eq (.mod (v "st") K) (.add pPEND (v "i")))
        (seqs [
          .cas "old" (st (v "i")) (v "st") (.add (v "st") dREAD),
          .ite (.eq (v "old") (v "st")) (seqs [
            .call "fuse_slot_out(c, i)" .skip,
            .xchg "_" (st (v "i")) (.add (v "st") dSENT),
            wakeS,
            .load "ab" abortR,
            .ite (.ne (v "ab") (.lit 0)) (seqs [
              .cas "old" (st (v "i")) (.add (v "st") dSENT) (.add (v "st") dPDA),
              .ite (.eq (v "old") (.add (v "st") dSENT)) wakeS .skip]) .skip,
            .assign "r" (.lit 1),
            .ret]) .skip])
        (.ite (.eq (.mod (v "st") K) (.add pPENDN (v "i"))) (seqs [
          .cas "old" (st (v "i")) (v "st") (.add (v "st") dREAD),
          .ite (.eq (v "old") (v "st")) (seqs [
            .call "fuse_slot_out(c, i)" .skip,
            .xchg "_" (st (v "i")) (.lit 0),
            .assign "r" (.lit 1),
            .ret]) .skip]) .skip),
      .assign "i" (.add (v "i") (.lit 1))]),
    .ite (.ne (v "armed") (.lit 0))
      (seqs [waitR, .ite (.eq (v "ws") sqINTR) (seqs [.assign "r" errRESTART, .ret]) .skip])
      (seqs [.ite (.ne (v "nb") (.lit 0)) (seqs [.assign "r" (.lit 0), .ret]) .skip,
             .assign "armed" (.lit 1)]),
    .load "sq" rseqR])])

/-- `r = fuse_reply(c, uq, buf, len)`. -/
def reply : Stmt := .block (seqs [
  .load "m" mountedR,
  .ite (.eq (v "m") (.lit 0)) (seqs [.assign "r" errEPERM, .ret]) .skip,
  .assign "i" (.mod (v "uq") RM),
  .ite (.ne (.mod (v "uq") K) (v "i")) (seqs [.assign "r" errENOENT, .ret]) .skip,
  .cas "old" (st (v "i")) (.add (v "uq") pSENT) (.add (v "uq") pANSW),
  .ite (.ne (v "old") (.add (v "uq") pSENT)) (seqs [.assign "r" errENOENT, .ret]) .skip,
  .call "r = fuse_slot_in(c, i, buf, len)" (.choose "r" (.lit (2 ^ 64))),
  .xchg "_" (st (v "i")) (.add (v "uq") pDONE),
  wakeS])

/-- `fuse_abort(c)`. -/
def abort : Stmt := .block (seqs [
  .xchg "old" abortR (.lit 1),
  wakeR,
  .ite (.ne (v "old") (.lit 0)) .ret .skip,
  .assign "i" (.lit 0),
  .«while» (.lt (v "i") RM) (seqs [
    .load "st" (st (v "i")),
    .ite (.eq (.mod (v "st") K) (.add pPEND (v "i")))
      (seqs [
        .cas "old" (st (v "i")) (v "st") (.add (v "st") dPDA),
        .ite (.eq (v "old") (v "st")) wakeS .skip])
      (.ite (.eq (.mod (v "st") K) (.add pSENT (v "i")))
        (seqs [
          .cas "old" (st (v "i")) (v "st") (.add (v "st") dSDA),
          .ite (.eq (v "old") (v "st")) wakeS .skip])
        (.ite (.eq (.mod (v "st") K) (.add pPENDN (v "i")))
          (.cas "old" (st (v "i")) (v "st") (.lit 0)) .skip)),
    .assign "i" (.add (v "i") (.lit 1))])])

/-- `ev = fuse_poll(c)`. -/
def poll : Stmt := seqs [
  .load "m" mountedR,
  .load "ab" abortR,
  .ite (.or (.eq (v "m") (.lit 0)) (.ne (v "ab") (.lit 0)))
    (.assign "ev" pollERR)
    (seqs [
      .assign "ev" pollOUT,
      .assign "i" (.lit 0),
      .assign "got" (.lit 0),
      .«while» (.and (.lt (v "i") RM) (.eq (v "got") (.lit 0))) (seqs [
        .load "st" (st (v "i")),
        .ite (.or (.eq (.mod (v "st") K) (.add pPEND (v "i")))
                  (.eq (.mod (v "st") K) (.add pPENDN (v "i"))))
          (.assign "got" (.lit 1)) .skip,
        .assign "i" (.add (v "i") (.lit 1))]),
      .ite (.ne (v "got") (.lit 0)) (.assign "ev" (.add (v "ev") pollIN)) .skip])]

/-- `old = fuse_mount(c)`. -/
def mount : Stmt := .cas "old" mountedR (.lit 0) (.lit 1)

/-- What every CPU in the proof runs, forever. -/
def test : Stmt :=
  .«while» .tt (seqs [
    .choose "op" (.lit 6),
    .ite (.eq (v "op") (.lit 0))
      (seqs [.choose "nr" (.lit 2), .call "r = fuse_send(c, q, nr)" send])
      (.ite (.eq (v "op") (.lit 1))
        (seqs [.choose "nb" (.lit 2), .call "r = fuse_take(c, nb)" take])
        (.ite (.eq (v "op") (.lit 2))
          (seqs [.choose "uq" (.lit (2 ^ 64)), .call "r = fuse_reply(c, uq, buf, len)" reply])
          (.ite (.eq (v "op") (.lit 3))
            (.call "fuse_abort(c)" abort)
            (.ite (.eq (v "op") (.lit 4))
              (.call "ev = fuse_poll(c)" poll)
              (.call "old = fuse_mount(c)" mount)))))])

def prog : List Instr := compile test 0

set_option maxRecDepth 16000 in
/-- The flat form, so pcs can be named in the invariant
(`#eval IO.println (progEqSource prog)` prints it). -/
theorem prog_eq : prog =
    [
      .br .tt 219,   -- 0
      .choose "op" (.lit 6),   -- 1
      .br (.eq (.var "op") (.lit 0)) 83,   -- 2
      .choose "nr" (.lit 2),   -- 3
      .load "ab" (Ref.scalar "abort"),   -- 4
      .br (.ne (.var "ab") (.lit 0)) 9,   -- 5
      .assign "r" (.sym "ERR(ENOTCONN)" 18446744073709551509),   -- 6
      .jmp 82,   -- 7
      .jmp 9,   -- 8
      .fetchAdd "u" (Ref.scalar "ctr") (.lit 1),   -- 9
      .assign "got" (.lit 0),   -- 10
      .br (.eq (.var "got") (.lit 0)) 33,   -- 11
      .assign "i" (.lit 0),   -- 12
      .br (.and (.lt (.var "i") (.sym "FUSE_REQ_MAX" 64)) (.eq (.var "got") (.lit 0))) 20,   -- 13
      .cas "old" (Ref.at "state" (.var "i")) (.lit 0) (.add (.add (.add (.mul (.var "u") (.sym "FUSE_UNIQ_STEP" 1024)) (.sym "FUSE_UNIQ_STEP" 1024)) (.var "i")) (.sym "FUSE_FILL" 64)),   -- 14
      .br (.eq (.var "old") (.lit 0)) 18,   -- 15
      .assign "got" (.lit 1),   -- 16
      .jmp 19,   -- 17
      .assign "i" (.add (.var "i") (.lit 1)),   -- 18
      .jmp 13,   -- 19
      .br (.eq (.var "got") (.lit 0)) 32,   -- 20
      .choose "fat" (.lit 2),   -- 21
      .br (.ne (.var "fat") (.lit 0)) 26,   -- 22
      .assign "r" (.sym "ERR(EINTR)" 18446744073709551612),   -- 23
      .jmp 82,   -- 24
      .jmp 26,   -- 25
      .load "ab" (Ref.scalar "abort"),   -- 26
      .br (.ne (.var "ab") (.lit 0)) 31,   -- 27
      .assign "r" (.sym "ERR(ENOTCONN)" 18446744073709551509),   -- 28
      .jmp 82,   -- 29
      .jmp 31,   -- 30
      .jmp 32,   -- 31
      .jmp 11,   -- 32
      .assign "uq" (.add (.add (.mul (.var "u") (.sym "FUSE_UNIQ_STEP" 1024)) (.sym "FUSE_UNIQ_STEP" 1024)) (.var "i")),   -- 33
      .br (.ne (.var "nr") (.lit 0)) 37,   -- 34
      .xchg "_" (Ref.at "state" (.var "i")) (.add (.var "uq") (.sym "FUSE_PENDN" 192)),   -- 35
      .jmp 38,   -- 36
      .xchg "_" (Ref.at "state" (.var "i")) (.add (.var "uq") (.sym "FUSE_PEND" 128)),   -- 37
      .fetchAdd "_" (Ref.scalar "rseq") (.lit 1),   -- 38
      .load "ab" (Ref.scalar "abort"),   -- 39
      .br (.ne (.var "nr") (.lit 0)) 48,   -- 40
      .assign "r" (.lit 0),   -- 41
      .br (.ne (.var "ab") (.lit 0)) 46,   -- 42
      .assign "r" (.sym "ERR(ENOTCONN)" 18446744073709551509),   -- 43
      .cas "old" (Ref.at "state" (.var "i")) (.add (.var "uq") (.sym "FUSE_PENDN" 192)) (.lit 0),   -- 44
      .jmp 46,   -- 45
      .jmp 82,   -- 46
      .jmp 48,   -- 47
      .br (.ne (.var "ab") (.lit 0)) 51,   -- 48
      .cas "old" (Ref.at "state" (.var "i")) (.add (.var "uq") (.sym "FUSE_PEND" 128)) (.add (.var "uq") (.sym "FUSE_DONEA" 576)),   -- 49
      .jmp 51,   -- 50
      .assign "fin" (.lit 0),   -- 51
      .br (.eq (.var "fin") (.lit 0)) 81,   -- 52
      .load "sq" (Ref.at "seq" (.var "i")),   -- 53
      .load "st" (Ref.at "state" (.var "i")),   -- 54
      .br (.eq (.var "st") (.add (.var "uq") (.sym "FUSE_DONE" 512))) 59,   -- 55
      .choose "r" (.lit 18446744073709551616),   -- 56
      .assign "fin" (.lit 1),   -- 57
      .jmp 80,   -- 58
      .br (.eq (.var "st") (.add (.var "uq") (.sym "FUSE_DONEA" 576))) 63,   -- 59
      .assign "r" (.sym "ERR(ENOTCONN)" 18446744073709551509),   -- 60
      .assign "fin" (.lit 1),   -- 61
      .jmp 80,   -- 62
      .choose "fat" (.lit 2),   -- 63
      .br (.and (.ne (.var "fat") (.lit 0)) (.or (.eq (.var "st") (.add (.var "uq") (.sym "FUSE_PEND" 128))) (.eq (.var "st") (.add (.var "uq") (.sym "FUSE_SENT" 384))))) 71,   -- 64
      .cas "old" (Ref.at "state" (.var "i")) (.var "st") (.lit 0),   -- 65
      .br (.eq (.var "old") (.var "st")) 70,   -- 66
      .assign "r" (.sym "ERR(EINTR)" 18446744073709551612),   -- 67
      .jmp 82,   -- 68
      .jmp 70,   -- 69
      .jmp 80,   -- 70
      .assign "ws" (.sym "SLEEPQ_WOKEN" 1),   -- 71
      .load "cs" (Ref.at "seq" (.var "i")),   -- 72
      .br (.and (.eq (.var "cs") (.var "sq")) (.ne (.var "ws") (.sym "SLEEPQ_INTR" 3))) 80,   -- 73
      .choose "sg" (.lit 2),   -- 74
      .br (.ne (.var "sg") (.lit 0)) 78,   -- 75
      .assign "ws" (.sym "SLEEPQ_INTR" 3),   -- 76
      .jmp 78,   -- 77
      .load "cs" (Ref.at "seq" (.var "i")),   -- 78
      .jmp 73,   -- 79
      .jmp 52,   -- 80
      .xchg "_" (Ref.at "state" (.var "i")) (.lit 0),   -- 81
      .jmp 218,   -- 82
      .br (.eq (.var "op") (.lit 1)) 149,   -- 83
      .choose "nb" (.lit 2),   -- 84
      .load "m" (Ref.scalar "mounted"),   -- 85
      .br (.eq (.var "m") (.lit 0)) 90,   -- 86
      .assign "r" (.sym "ERR(EPERM)" 18446744073709551615),   -- 87
      .jmp 148,   -- 88
      .jmp 90,   -- 89
      .assign "armed" (.lit 0),   -- 90
      .br .tt 148,   -- 91
      .load "ab" (Ref.scalar "abort"),   -- 92
      .br (.ne (.var "ab") (.lit 0)) 97,   -- 93
      .assign "r" (.sym "ERR(ENODEV)" 18446744073709551597),   -- 94
      .jmp 148,   -- 95
      .jmp 97,   -- 96
      .assign "i" (.lit 0),   -- 97
      .br (.lt (.var "i") (.sym "FUSE_REQ_MAX" 64)) 126,   -- 98
      .load "st" (Ref.at "state" (.var "i")),   -- 99
      .br (.eq (.mod (.var "st") (.sym "FUSE_UNIQ_STEP" 1024)) (.add (.sym "FUSE_PEND" 128) (.var "i"))) 116,   -- 100
      .cas "old" (Ref.at "state" (.var "i")) (.var "st") (.add (.var "st") (.sym "FUSE_TO_READ" 128)),   -- 101
      .br (.eq (.var "old") (.var "st")) 115,   -- 102
      .xchg "_" (Ref.at "state" (.var "i")) (.add (.var "st") (.sym "FUSE_PEND_TO_SENT" 256)),   -- 103
      .fetchAdd "_" (Ref.at "seq" (.var "i")) (.lit 1),   -- 104
      .load "ab" (Ref.scalar "abort"),   -- 105
      .br (.ne (.var "ab") (.lit 0)) 112,   -- 106
      .cas "old" (Ref.at "state" (.var "i")) (.add (.var "st") (.sym "FUSE_PEND_TO_SENT" 256)) (.add (.var "st") (.sym "FUSE_PEND_TO_DONEA" 448)),   -- 107
      .br (.eq (.var "old") (.add (.var "st") (.sym "FUSE_PEND_TO_SENT" 256))) 111,   -- 108
      .fetchAdd "_" (Ref.at "seq" (.var "i")) (.lit 1),   -- 109
      .jmp 111,   -- 110
      .jmp 112,   -- 111
      .assign "r" (.lit 1),   -- 112
      .jmp 148,   -- 113
      .jmp 115,   -- 114
      .jmp 124,   -- 115
      .br (.eq (.mod (.var "st") (.sym "FUSE_UNIQ_STEP" 1024)) (.add (.sym "FUSE_PENDN" 192) (.var "i"))) 124,   -- 116
      .cas "old" (Ref.at "state" (.var "i")) (.var "st") (.add (.var "st") (.sym "FUSE_TO_READ" 128)),   -- 117
      .br (.eq (.var "old") (.var "st")) 123,   -- 118
      .xchg "_" (Ref.at "state" (.var "i")) (.lit 0),   -- 119
      .assign "r" (.lit 1),   -- 120
      .jmp 148,   -- 121
      .jmp 123,   -- 122
      .jmp 124,   -- 123
      .assign "i" (.add (.var "i") (.lit 1)),   -- 124
      .jmp 98,   -- 125
      .br (.ne (.var "armed") (.lit 0)) 141,   -- 126
      .assign "ws" (.sym "SLEEPQ_WOKEN" 1),   -- 127
      .load "cs" (Ref.scalar "rseq"),   -- 128
      .br (.and (.eq (.var "cs") (.var "sq")) (.ne (.var "ws") (.sym "SLEEPQ_INTR" 3))) 136,   -- 129
      .choose "sg" (.lit 2),   -- 130
      .br (.ne (.var "sg") (.lit 0)) 134,   -- 131
      .assign "ws" (.sym "SLEEPQ_INTR" 3),   -- 132
      .jmp 134,   -- 133
      .load "cs" (Ref.scalar "rseq"),   -- 134
      .jmp 129,   -- 135
      .br (.eq (.var "ws") (.sym "SLEEPQ_INTR" 3)) 140,   -- 136
      .assign "r" (.sym "ERR(ERESTARTSYS)" 18446744073709551104),   -- 137
      .jmp 148,   -- 138
      .jmp 140,   -- 139
      .jmp 146,   -- 140
      .br (.ne (.var "nb") (.lit 0)) 145,   -- 141
      .assign "r" (.lit 0),   -- 142
      .jmp 148,   -- 143
      .jmp 145,   -- 144
      .assign "armed" (.lit 1),   -- 145
      .load "sq" (Ref.scalar "rseq"),   -- 146
      .jmp 91,   -- 147
      .jmp 218,   -- 148
      .br (.eq (.var "op") (.lit 2)) 170,   -- 149
      .choose "uq" (.lit 18446744073709551616),   -- 150
      .load "m" (Ref.scalar "mounted"),   -- 151
      .br (.eq (.var "m") (.lit 0)) 156,   -- 152
      .assign "r" (.sym "ERR(EPERM)" 18446744073709551615),   -- 153
      .jmp 169,   -- 154
      .jmp 156,   -- 155
      .assign "i" (.mod (.var "uq") (.sym "FUSE_REQ_MAX" 64)),   -- 156
      .br (.ne (.mod (.var "uq") (.sym "FUSE_UNIQ_STEP" 1024)) (.var "i")) 161,   -- 157
      .assign "r" (.sym "ERR(ENOENT)" 18446744073709551614),   -- 158
      .jmp 169,   -- 159
      .jmp 161,   -- 160
      .cas "old" (Ref.at "state" (.var "i")) (.add (.var "uq") (.sym "FUSE_SENT" 384)) (.add (.var "uq") (.sym "FUSE_ANSW" 448)),   -- 161
      .br (.ne (.var "old") (.add (.var "uq") (.sym "FUSE_SENT" 384))) 166,   -- 162
      .assign "r" (.sym "ERR(ENOENT)" 18446744073709551614),   -- 163
      .jmp 169,   -- 164
      .jmp 166,   -- 165
      .choose "r" (.lit 18446744073709551616),   -- 166
      .xchg "_" (Ref.at "state" (.var "i")) (.add (.var "uq") (.sym "FUSE_DONE" 512)),   -- 167
      .fetchAdd "_" (Ref.at "seq" (.var "i")) (.lit 1),   -- 168
      .jmp 218,   -- 169
      .br (.eq (.var "op") (.lit 3)) 197,   -- 170
      .xchg "old" (Ref.scalar "abort") (.lit 1),   -- 171
      .fetchAdd "_" (Ref.scalar "rseq") (.lit 1),   -- 172
      .br (.ne (.var "old") (.lit 0)) 176,   -- 173
      .jmp 196,   -- 174
      .jmp 176,   -- 175
      .assign "i" (.lit 0),   -- 176
      .br (.lt (.var "i") (.sym "FUSE_REQ_MAX" 64)) 196,   -- 177
      .load "st" (Ref.at "state" (.var "i")),   -- 178
      .br (.eq (.mod (.var "st") (.sym "FUSE_UNIQ_STEP" 1024)) (.add (.sym "FUSE_PEND" 128) (.var "i"))) 185,   -- 179
      .cas "old" (Ref.at "state" (.var "i")) (.var "st") (.add (.var "st") (.sym "FUSE_PEND_TO_DONEA" 448)),   -- 180
      .br (.eq (.var "old") (.var "st")) 184,   -- 181
      .fetchAdd "_" (Ref.at "seq" (.var "i")) (.lit 1),   -- 182
      .jmp 184,   -- 183
      .jmp 194,   -- 184
      .br (.eq (.mod (.var "st") (.sym "FUSE_UNIQ_STEP" 1024)) (.add (.sym "FUSE_SENT" 384) (.var "i"))) 191,   -- 185
      .cas "old" (Ref.at "state" (.var "i")) (.var "st") (.add (.var "st") (.sym "FUSE_SENT_TO_DONEA" 192)),   -- 186
      .br (.eq (.var "old") (.var "st")) 190,   -- 187
      .fetchAdd "_" (Ref.at "seq" (.var "i")) (.lit 1),   -- 188
      .jmp 190,   -- 189
      .jmp 194,   -- 190
      .br (.eq (.mod (.var "st") (.sym "FUSE_UNIQ_STEP" 1024)) (.add (.sym "FUSE_PENDN" 192) (.var "i"))) 194,   -- 191
      .cas "old" (Ref.at "state" (.var "i")) (.var "st") (.lit 0),   -- 192
      .jmp 194,   -- 193
      .assign "i" (.add (.var "i") (.lit 1)),   -- 194
      .jmp 177,   -- 195
      .jmp 218,   -- 196
      .br (.eq (.var "op") (.lit 4)) 217,   -- 197
      .load "m" (Ref.scalar "mounted"),   -- 198
      .load "ab" (Ref.scalar "abort"),   -- 199
      .br (.or (.eq (.var "m") (.lit 0)) (.ne (.var "ab") (.lit 0))) 203,   -- 200
      .assign "ev" (.sym "POLLERR" 8),   -- 201
      .jmp 216,   -- 202
      .assign "ev" (.sym "POLLOUT" 4),   -- 203
      .assign "i" (.lit 0),   -- 204
      .assign "got" (.lit 0),   -- 205
      .br (.and (.lt (.var "i") (.sym "FUSE_REQ_MAX" 64)) (.eq (.var "got") (.lit 0))) 213,   -- 206
      .load "st" (Ref.at "state" (.var "i")),   -- 207
      .br (.or (.eq (.mod (.var "st") (.sym "FUSE_UNIQ_STEP" 1024)) (.add (.sym "FUSE_PEND" 128) (.var "i"))) (.eq (.mod (.var "st") (.sym "FUSE_UNIQ_STEP" 1024)) (.add (.sym "FUSE_PENDN" 192) (.var "i")))) 211,   -- 208
      .assign "got" (.lit 1),   -- 209
      .jmp 211,   -- 210
      .assign "i" (.add (.var "i") (.lit 1)),   -- 211
      .jmp 206,   -- 212
      .br (.ne (.var "got") (.lit 0)) 216,   -- 213
      .assign "ev" (.add (.var "ev") (.sym "POLLIN" 1)),   -- 214
      .jmp 216,   -- 215
      .jmp 218,   -- 216
      .cas "old" (Ref.scalar "mounted") (.lit 0) (.lit 1),   -- 217
      .jmp 0   -- 218
    ] := by
  decide

end Files.Fuse
