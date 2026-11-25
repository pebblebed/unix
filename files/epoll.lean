-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Refine
import model.Tactics
import concurrency.adaptive_spec

/-!
# files/epoll.lean

The epoll object (files/INVARIANTS.md, "file_ops", epoll; PLAN.md,
n1d): the program. An epoll is an interest list of EPOLL_WATCH_MAX
slots under one adaptive lock (class epoll) and a cursor. A slot in
use is a registration: the descriptor it was made for (`sfd`), the
serial of the open file that descriptor named then (`sid`), the
events asked (`sev`), whether edge-triggered (`set`), the caller's
data (`sdata`), and for an edge-triggered one whether it is armed
(`sarm`) and the file's event generation at its last report (`sgen`).

## The design, and what a program sees

* A registration is of a descriptor, and holds no reference to the
  file. Every scan asks the caller's descriptor table for the
  descriptor again (`epoll_probe`: a get, the file's serial, its
  generation, its poll operation, a put), so the file examined is
  live by the table's own theorem (files/fdg.lean) and the list never
  holds a pointer. A registration whose descriptor is closed, or
  names another file now (the serial differs), is stale: the scan
  that meets it takes it out. Linux's registration is of the open
  file and outlives the descriptor while a duplicate is open
  (syscall/ABI.md says so).
* A registration is keyed by its descriptor and serial, as Linux's
  is by its file and descriptor (PLAN.md, e4): an epoll_ctl acts on
  the registration of its own descriptor and serial only, and
  leaves every other alone. So one descriptor can have two
  registrations at once, a stale one and the one made after a close
  and an open of the same number; an ADD beside a stale one is not
  EEXIST, a MOD or DEL that meets only another's is ENOENT. An
  epoll_ctl cannot tell a stale serial from a new one (the serials a
  descriptor names are not in order, and the epoll lock is held
  across no call), so it clears none: e3 found an epoll_ctl that
  read its serial before a close, an open and an ADD on another
  thread clearing that ADD's registration. A list holding stale
  slots can be full; sys_epoll_ctl (files/calls.c) then runs a
  peek, a scan that takes the stale ones out, and adds again once
  before it answers ENOSPC.
* A file's readiness change reaches a waiter by the poll wait queue
  (scheduler/pollwait.h), one channel for every poll: the waiter
  reads the sequence before its scan and sleeps comparing it. So an
  event anywhere wakes every epoll waiter, and each scans its whole
  list: at most EPOLL_WATCH_MAX probes a waiter for an event.
* Edge-triggering is a generation per file (file_ops' `gen`: a pipe
  end's sequence word, an eventfd's), counted up at every event that
  can make its poll operation answer more. An edge-triggered
  registration is reported when its file is ready and it is armed
  (new, or modified) or the generation is not the one recorded at its
  last report. The report records its probe's generation only if it
  is newer than the one recorded, and an ADD records 0, so the
  recorded generation of a slot in use never decreases and never
  passes its file's (PLAN.md, e2; e1 found a report from a stale
  probe recording an older one). The probe reads the generation
  before the readiness.
* Every store to a slot is an atomic exchange, so the program has no
  plain store and its theorems hold of x86-TSO runs by
  `Model.ReachT_storeFree`; the cost is a locked instruction a word
  written, at most eight for an epoll_ctl and two for a report.
* The lock is taken twice a slot and held across no call: the probe,
  which takes the descriptor table's lock and the file's own, runs
  between the two sections with no lock of the epoll held. A slot
  changed meanwhile (its descriptor, its events or its file's
  serial) is passed over; whoever changed it notifies the poll
  queue. So a scan clears as stale only the registration its first
  look saw (PLAN.md, e3; e2 found a scan whose probe came before a
  close, an open of the same number and an ADD clearing that ADD's
  registration, its serial not the probe's).

## The calls the module makes and does not emit

`adaptive_acquire` and `adaptive_release`, through the lock's
specification. `m = epoll_probe(fd, ev, &pid, &pgen)`
(files/epoll_prims.h, trusted): the descriptor's file's serial (0
for none), its generation, read first, and the events ready among
those asked, EPOLLERR and EPOLLHUP (`probeBody`: three loads of the
model's `ftab`, `fgen`, `frdy`). `sq = poll_seq()`, `poll_notify()`
(scheduler/pollwait.h; a load of `pseq`, its count). `ws =
epoll_block(sq)`: the poll wait under the caller's deadline; it
returns SLEEPQ_INTR, SLEEPQ_TIMEOUT, or once the sequence is no
longer `sq` (`blockBody`). `epoll_event_put(m, d)`: the event in the
thread's scratch area; `left = copy_out_scratch(q, EPOLL_EVENT_LEN)`
(syscall/ucopy.c, emitted).

## The test

Every CPU, forever: an epoll_ctl, a wait (or a peek: the epoll's own
poll operation and the wait with no buffer), or one of the things
the rest of the kernel does to a file: an event (`frdy` set, the
file's generation and then the poll sequence counted up), a drain
(`frdy` cleared, nothing counted), a close of a descriptor, an open
(a new serial).
-/

set_option warningAsError true

namespace Files.Epoll
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec

/-- Epolls are 1..NEP in the test, descriptors 1..NFD. -/
def NEP : Nat := 2
def NFD : Nat := 3
/-- `EPOLL_WATCH_MAX`, an epoll's slots. -/
def WMAX : Nat := 64

def wMax : Expr := .sym "EPOLL_WATCH_MAX" WMAX
def evLen : Expr := .sym "EPOLL_EVENT_LEN" 12
def opADD : Expr := .sym "EPOLL_CTL_ADD" 1
def opMOD : Expr := .sym "EPOLL_CTL_MOD" 3
def errEEXIST : Expr := .sym "ERR(EEXIST)" (2 ^ 64 - 17)
def errENOENT : Expr := .sym "ERR(ENOENT)" (2 ^ 64 - 2)
def errENOSPC : Expr := .sym "ERR(ENOSPC)" (2 ^ 64 - 28)
def errEFAULT : Expr := .sym "ERR(EFAULT)" (2 ^ 64 - 14)
def errRESTART : Expr := .sym "ERR(ERESTARTNOHAND)" (2 ^ 64 - 514)
def sqWOKEN : Expr := .sym "SLEEPQ_WOKEN" 1
def sqTIMEOUT : Expr := .sym "SLEEPQ_TIMEOUT" 2
def sqINTR : Expr := .sym "SLEEPQ_INTR" 3

def v (x : String) : Expr := .var x

/-- A word of slot `j` of epoll `ep`. -/
def slot (name : String) : Ref := Ref.at name (.add (.mul (v "ep") wMax) (v "j"))
def curOf : Ref := Ref.at "cur" (v "ep")
/-- The rest of the kernel, to this module: a descriptor's file (its
serial, 0 for none), a file's event generation and its readiness,
the serials handed out, and the poll wait queue's sequence. -/
def ftabOf (fd : Expr) : Ref := Ref.at "ftab" fd
def fgenOf (f : Expr) : Ref := Ref.at "fgen" f
def frdyOf (f : Expr) : Ref := Ref.at "frdy" f
def nser : Ref := Ref.scalar "nser"
def pseq : Ref := Ref.scalar "pseq"

/-- A statement list as a sequence. -/
def seqs : List Stmt → Stmt
  | [] => .skip
  | [s] => s
  | s :: r => .seq s (seqs r)

def lockE (acq : Stmt) : Stmt :=
  .seq (.ghost (.assign "l" (v "ep"))) (.call "adaptive_acquire(&ep->lock)" acq)
def unlockE (rel : Stmt) : Stmt := .call "adaptive_release(&ep->lock)" rel

def notify : Stmt := .call "poll_notify()" (.fetchAdd "_" pseq (.lit 1))

/-- `r = epoll_ctl_slot(ep, op, fd, id, ev, et, data)`: the list
searched under the lock for the registration of `fd` whose serial is
`id`, the caller's (one at most); then the operation on it. A
registration of `fd` with another serial is another's (a stale one,
or one made after the caller read its serial) and is left alone: the
scan takes a stale one out. The poll queue is notified after a
change. -/
def ctl (acq rel : Stmt) : Stmt := seqs [
  lockE acq,
  .assign "j" (.lit 0),
  .assign "hit" wMax,
  .assign "fr" wMax,
  .«while» (.lt (v "j") wMax) (seqs [
    .load "u" (slot "used"),
    .ite (.ne (v "u") (.lit 0))
      (seqs [.load "f" (slot "sfd"), .load "fi" (slot "sid"),
        .ite (.and (.eq (v "f") (v "fd")) (.eq (v "fi") (v "id"))) (.assign "hit" (v "j")) .skip])
      (.ite (.eq (v "fr") wMax) (.assign "fr" (v "j")) .skip),
    .assign "j" (.add (v "j") (.lit 1))]),
  .ite (.eq (v "op") opADD)
    (.ite (.ne (v "hit") wMax)
      (.assign "r" errEEXIST)
      (.ite (.eq (v "fr") wMax)
        (.assign "r" errENOSPC)
        (seqs [
          .assign "j" (v "fr"),
          .xchg "_" (slot "sfd") (v "fd"),
          .xchg "_" (slot "sid") (v "id"),
          .xchg "_" (slot "sev") (v "ev"),
          .xchg "_" (slot "set") (v "et"),
          .xchg "_" (slot "sdata") (v "data"),
          .xchg "_" (slot "sarm") (.lit 1),
          .xchg "_" (slot "sgen") (.lit 0),
          .xchg "_" (slot "used") (.lit 1),
          .assign "r" (.lit 0)])))
    (.ite (.eq (v "hit") wMax)
      (.assign "r" errENOENT)
      (seqs [
        .assign "j" (v "hit"),
        .ite (.eq (v "op") opMOD)
          (seqs [
            .xchg "_" (slot "sev") (v "ev"),
            .xchg "_" (slot "set") (v "et"),
            .xchg "_" (slot "sdata") (v "data"),
            .xchg "_" (slot "sarm") (.lit 1)])
          (.xchg "_" (slot "used") (.lit 0)),
        .assign "r" (.lit 0)])),
  unlockE rel,
  .ite (.eq (v "r") (.lit 0)) notify .skip]

/-- `m = epoll_probe(fd, ev, &pid, &pgen)`. -/
def probeBody : Stmt := seqs [
  .load "pid" (ftabOf (v "fd")),
  .ite (.ne (v "pid") (.lit 0))
    (seqs [.load "pgen" (fgenOf (v "pid")), .load "m" (frdyOf (v "pid"))])
    (.assign "m" (.lit 0))]

/-- Slot `j` examined: `got` is 1 with the events `m` and the data
`d` when it is to be reported. Its descriptor, events and serial
are read under the lock, the probe made with no lock held, and the
slot read again under the lock: if it is still that registration
(the same descriptor, events and serial), a stale one leaves, and a
ready one is reported unless it is edge-triggered, disarmed and at
the generation recorded. A report of an edge-triggered slot disarms
it and records the generation if it is newer than the one recorded
(neither when `peek`). -/
def take (acq rel : Stmt) : Stmt := seqs [
  .assign "got" (.lit 0),
  lockE acq,
  .load "u" (slot "used"),
  .load "fd" (slot "sfd"),
  .load "ev" (slot "sev"),
  .load "id0" (slot "sid"),
  unlockE rel,
  .ite (.ne (v "u") (.lit 0))
    (seqs [
      .call "m = epoll_probe(fd, ev, &pid, &pgen)" probeBody,
      lockE acq,
      .load "u" (slot "used"),
      .load "f" (slot "sfd"),
      .load "e2" (slot "sev"),
      .load "id" (slot "sid"),
      .ite (.and (.ne (v "u") (.lit 0))
          (.and (.eq (v "f") (v "fd")) (.and (.eq (v "e2") (v "ev")) (.eq (v "id") (v "id0")))))
        (.ite (.ne (v "id") (v "pid"))
          (.xchg "_" (slot "used") (.lit 0))
          (.ite (.ne (v "m") (.lit 0))
            (seqs [
              .load "et" (slot "set"),
              .load "a" (slot "sarm"),
              .load "g" (slot "sgen"),
              .ite (.or (.eq (v "et") (.lit 0)) (.or (.ne (v "a") (.lit 0)) (.ne (v "g") (v "pgen"))))
                (seqs [
                  .ite (.and (.ne (v "et") (.lit 0)) (.eq (v "peek") (.lit 0)))
                    (seqs [.xchg "_" (slot "sarm") (.lit 0),
                      .ite (.lt (v "g") (v "pgen")) (.xchg "_" (slot "sgen") (v "pgen")) .skip])
                    .skip,
                  .load "d" (slot "sdata"),
                  .assign "got" (.lit 1)])
                .skip])
            .skip))
        .skip,
      unlockE rel])
    .skip]

/-- `ws = epoll_block(sq)`: interrupted, timed out, or back once the
poll sequence is no longer `sq`. -/
def blockBody : Stmt := seqs [
  .assign "ws" sqWOKEN,
  .load "cs" pseq,
  .«while» (.and (.eq (v "cs") (v "sq")) (.eq (v "ws") sqWOKEN)) (seqs [
    .choose "sg" (.lit 3),
    .ite (.eq (v "sg") (.lit 1)) (.assign "ws" sqINTR)
      (.ite (.eq (v "sg") (.lit 2)) (.assign "ws" sqTIMEOUT) .skip),
    .load "cs" pseq])]

/-- `ret = epoll_wait_user(ep, p, max, zero, peek)`: scans of the
list from the cursor, each event copied to the caller's array as it
is taken, until one finds something, the copy faults, `zero` says
not to wait, or the wait ends. With `peek` nothing is copied and no
slot disarmed: the count alone (at most `max`). A copy that faults
re-arms its slot and notifies. -/
def waitUser (acq rel : Stmt) : Stmt := .block (
  .«while» .tt (seqs [
    .call "sq = poll_seq()" (.load "sq" pseq),
    .load "st" curOf,
    .assign "i" (.lit 0),
    .assign "cnt" (.lit 0),
    .assign "ret" (.lit 0),
    .«while» (.and (.lt (v "i") wMax) (.and (.lt (v "cnt") (v "max")) (.eq (v "ret") (.lit 0)))) (seqs [
      .assign "j" (.mod (.add (v "st") (v "i")) wMax),
      take acq rel,
      .ite (.ne (v "got") (.lit 0))
        (.ite (.ne (v "peek") (.lit 0))
          (.assign "cnt" (.add (v "cnt") (.lit 1)))
          (seqs [
            .prim "epoll_event_put(m, d)",
            .assign "q" (.add (v "p") (.mul evLen (v "cnt"))),
            .call "left = copy_out_scratch(q, EPOLL_EVENT_LEN)" (.choose "left" (.lit 2)),
            .ite (.ne (v "left") (.lit 0))
              (seqs [
                .assign "ret" errEFAULT,
                lockE acq,
                .xchg "_" (slot "sarm") (.lit 1),
                unlockE rel,
                notify])
              (seqs [
                .assign "cnt" (.add (v "cnt") (.lit 1)),
                .xchg "_" curOf (.mod (.add (v "j") (.lit 1)) wMax)])]))
        .skip,
      .assign "i" (.add (v "i") (.lit 1))]),
    .ite (.ne (v "cnt") (.lit 0)) (.assign "ret" (v "cnt")) .skip,
    .ite (.or (.ne (v "ret") (.lit 0)) (.ne (v "zero") (.lit 0))) .ret .skip,
    .call "ws = epoll_block(sq, deadline, forever)" blockBody,
    .ite (.eq (v "ws") sqINTR) (seqs [.assign "ret" errRESTART, .ret]) .skip,
    .ite (.eq (v "ws") sqTIMEOUT) .ret .skip]))

/-- An `if` chain on the test's operation. -/
def opChain : Nat → List Stmt → Stmt
  | _, [] => .skip
  | _, [s] => s
  | k, s :: r => .ite (.eq (v "op") (.lit k)) s (opChain (k + 1) r)

/-- What every CPU in the proof runs, forever. -/
def test (acq rel : Stmt) : Stmt :=
  .seq initCpu
  (.«while» .tt (seqs [
    .choose "ep" (.lit (NEP + 1)),
    .choose "tfd" (.lit (NFD + 1)),
    .choose "op" (.lit 6),
    .ite (.and (.ne (v "ep") (.lit 0)) (.ne (v "tfd") (.lit 0)))
      (opChain 0 [
        -- 0: the rest of the kernel: an event on a descriptor's file
        seqs [.load "tf" (ftabOf (v "tfd")),
              .ite (.ne (v "tf") (.lit 0))
                (seqs [.choose "x" (.lit 4),
                       .ite (.eq (v "x") (.lit 0)) (.assign "x" (.lit 1)) .skip,
                       .xchg "_" (frdyOf (v "tf")) (v "x"),
                       .fetchAdd "_" (fgenOf (v "tf")) (.lit 1),
                       .fetchAdd "_" pseq (.lit 1)])
                .skip],
        -- 1: a drain
        seqs [.load "tf" (ftabOf (v "tfd")),
              .ite (.ne (v "tf") (.lit 0)) (.xchg "_" (frdyOf (v "tf")) (.lit 0)) .skip],
        -- 2: a close
        .xchg "_" (ftabOf (v "tfd")) (.lit 0),
        -- 3: an open: a new serial
        seqs [.load "tf" (ftabOf (v "tfd")),
              .ite (.eq (v "tf") (.lit 0))
                (seqs [.fetchAdd "tf" nser (.lit 1),
                       .cas "_" (ftabOf (v "tfd")) (.lit 0) (.add (v "tf") (.lit 1))])
                .skip],
        -- 4: epoll_ctl, on a descriptor that is open
        seqs [.assign "fd" (v "tfd"),
              .load "id" (ftabOf (v "fd")),
              .ite (.ne (v "id") (.lit 0))
                (seqs [.choose "op" (.lit 4), .choose "ev" (.lit 4), .choose "et" (.lit 2),
                       .choose "data" (.lit 8),
                       .ite (.ne (v "op") (.lit 0))
                         (.call "r = epoll_ctl_slot(ep, op, fd, id, ev, et, data)" (ctl acq rel)) .skip])
                .skip],
        -- 5: a wait or a peek
        seqs [.choose "max" (.lit (WMAX + 1)), .choose "zero" (.lit 2), .choose "peek" (.lit 2),
              .assign "p" (.lit 0),
              .ite (.ne (v "max") (.lit 0))
                (.call "ret = epoll_wait_user(ep, p, max, zero, peek)" (waitUser acq rel)) .skip]])
      .skip]))

/-- The program the proofs are about: the lock by its specification. -/
def prog : List Instr := compile (test absAcquire absRelease) 0

set_option maxRecDepth 16000 in
/-- The flat form, so pcs can be named in the invariant
(`#eval IO.println (progEqSource prog)` prints it). -/
theorem prog_eq : prog =
    [
      .xchg "_" (Ref.at "current" .cpu) (.add .cpu (.lit 1)),   -- 0
      .xchg "_" (Ref.at "state" (.add .cpu (.lit 1))) (.lit 1),   -- 1
      .br .tt 233,   -- 2
      .choose "ep" (.lit 3),   -- 3
      .choose "tfd" (.lit 4),   -- 4
      .choose "op" (.lit 6),   -- 5
      .br (.and (.ne (.var "ep") (.lit 0)) (.ne (.var "tfd") (.lit 0))) 232,   -- 6
      .br (.eq (.var "op") (.lit 0)) 19,   -- 7
      .load "tf" (Ref.at "ftab" (.var "tfd")),   -- 8
      .br (.ne (.var "tf") (.lit 0)) 18,   -- 9
      .choose "x" (.lit 4),   -- 10
      .br (.eq (.var "x") (.lit 0)) 14,   -- 11
      .assign "x" (.lit 1),   -- 12
      .jmp 14,   -- 13
      .xchg "_" (Ref.at "frdy" (.var "tf")) (.var "x"),   -- 14
      .fetchAdd "_" (Ref.at "fgen" (.var "tf")) (.lit 1),   -- 15
      .fetchAdd "_" (Ref.scalar "pseq") (.lit 1),   -- 16
      .jmp 18,   -- 17
      .jmp 231,   -- 18
      .br (.eq (.var "op") (.lit 1)) 25,   -- 19
      .load "tf" (Ref.at "ftab" (.var "tfd")),   -- 20
      .br (.ne (.var "tf") (.lit 0)) 24,   -- 21
      .xchg "_" (Ref.at "frdy" (.var "tf")) (.lit 0),   -- 22
      .jmp 24,   -- 23
      .jmp 231,   -- 24
      .br (.eq (.var "op") (.lit 2)) 28,   -- 25
      .xchg "_" (Ref.at "ftab" (.var "tfd")) (.lit 0),   -- 26
      .jmp 231,   -- 27
      .br (.eq (.var "op") (.lit 3)) 35,   -- 28
      .load "tf" (Ref.at "ftab" (.var "tfd")),   -- 29
      .br (.eq (.var "tf") (.lit 0)) 34,   -- 30
      .fetchAdd "tf" (Ref.scalar "nser") (.lit 1),   -- 31
      .cas "_" (Ref.at "ftab" (.var "tfd")) (.lit 0) (.add (.var "tf") (.lit 1)),   -- 32
      .jmp 34,   -- 33
      .jmp 231,   -- 34
      .br (.eq (.var "op") (.lit 4)) 107,   -- 35
      .assign "fd" (.var "tfd"),   -- 36
      .load "id" (Ref.at "ftab" (.var "fd")),   -- 37
      .br (.ne (.var "id") (.lit 0)) 106,   -- 38
      .choose "op" (.lit 4),   -- 39
      .choose "ev" (.lit 4),   -- 40
      .choose "et" (.lit 2),   -- 41
      .choose "data" (.lit 8),   -- 42
      .br (.ne (.var "op") (.lit 0)) 105,   -- 43
      .assign "l" (.var "ep"),   -- 44
      .assign "me" .cpu,   -- 45
      .load "self" (Ref.at "current" (.var "me")),   -- 46
      .br .tt 53,   -- 47
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 48
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 52,   -- 49
      .jmp 53,   -- 50
      .jmp 52,   -- 51
      .jmp 47,   -- 52
      .assign "j" (.lit 0),   -- 53
      .assign "hit" (.sym "EPOLL_WATCH_MAX" 64),   -- 54
      .assign "fr" (.sym "EPOLL_WATCH_MAX" 64),   -- 55
      .br (.lt (.var "j") (.sym "EPOLL_WATCH_MAX" 64)) 70,   -- 56
      .load "u" (Ref.at "used" (.add (.mul (.var "ep") (.sym "EPOLL_WATCH_MAX" 64)) (.var "j"))),   -- 57
      .br (.ne (.var "u") (.lit 0)) 65,   -- 58
      .load "f" (Ref.at "sfd" (.add (.mul (.var "ep") (.sym "EPOLL_WATCH_MAX" 64)) (.var "j"))),   -- 59
      .load "fi" (Ref.at "sid" (.add (.mul (.var "ep") (.sym "EPOLL_WATCH_MAX" 64)) (.var "j"))),   -- 60
      .br (.and (.eq (.var "f") (.var "fd")) (.eq (.var "fi") (.var "id"))) 64,   -- 61
      .assign "hit" (.var "j"),   -- 62
      .jmp 64,   -- 63
      .jmp 68,   -- 64
      .br (.eq (.var "fr") (.sym "EPOLL_WATCH_MAX" 64)) 68,   -- 65
      .assign "fr" (.var "j"),   -- 66
      .jmp 68,   -- 67
      .assign "j" (.add (.var "j") (.lit 1)),   -- 68
      .jmp 56,   -- 69
      .br (.eq (.var "op") (.sym "EPOLL_CTL_ADD" 1)) 88,   -- 70
      .br (.ne (.var "hit") (.sym "EPOLL_WATCH_MAX" 64)) 74,   -- 71
      .assign "r" (.sym "ERR(EEXIST)" 18446744073709551599),   -- 72
      .jmp 87,   -- 73
      .br (.eq (.var "fr") (.sym "EPOLL_WATCH_MAX" 64)) 77,   -- 74
      .assign "r" (.sym "ERR(ENOSPC)" 18446744073709551588),   -- 75
      .jmp 87,   -- 76
      .assign "j" (.var "fr"),   -- 77
      .xchg "_" (Ref.at "sfd" (.add (.mul (.var "ep") (.sym "EPOLL_WATCH_MAX" 64)) (.var "j"))) (.var "fd"),   -- 78
      .xchg "_" (Ref.at "sid" (.add (.mul (.var "ep") (.sym "EPOLL_WATCH_MAX" 64)) (.var "j"))) (.var "id"),   -- 79
      .xchg "_" (Ref.at "sev" (.add (.mul (.var "ep") (.sym "EPOLL_WATCH_MAX" 64)) (.var "j"))) (.var "ev"),   -- 80
      .xchg "_" (Ref.at "set" (.add (.mul (.var "ep") (.sym "EPOLL_WATCH_MAX" 64)) (.var "j"))) (.var "et"),   -- 81
      .xchg "_" (Ref.at "sdata" (.add (.mul (.var "ep") (.sym "EPOLL_WATCH_MAX" 64)) (.var "j"))) (.var "data"),   -- 82
      .xchg "_" (Ref.at "sarm" (.add (.mul (.var "ep") (.sym "EPOLL_WATCH_MAX" 64)) (.var "j"))) (.lit 1),   -- 83
      .xchg "_" (Ref.at "sgen" (.add (.mul (.var "ep") (.sym "EPOLL_WATCH_MAX" 64)) (.var "j"))) (.lit 0),   -- 84
      .xchg "_" (Ref.at "used" (.add (.mul (.var "ep") (.sym "EPOLL_WATCH_MAX" 64)) (.var "j"))) (.lit 1),   -- 85
      .assign "r" (.lit 0),   -- 86
      .jmp 100,   -- 87
      .br (.eq (.var "hit") (.sym "EPOLL_WATCH_MAX" 64)) 91,   -- 88
      .assign "r" (.sym "ERR(ENOENT)" 18446744073709551614),   -- 89
      .jmp 100,   -- 90
      .assign "j" (.var "hit"),   -- 91
      .br (.eq (.var "op") (.sym "EPOLL_CTL_MOD" 3)) 98,   -- 92
      .xchg "_" (Ref.at "sev" (.add (.mul (.var "ep") (.sym "EPOLL_WATCH_MAX" 64)) (.var "j"))) (.var "ev"),   -- 93
      .xchg "_" (Ref.at "set" (.add (.mul (.var "ep") (.sym "EPOLL_WATCH_MAX" 64)) (.var "j"))) (.var "et"),   -- 94
      .xchg "_" (Ref.at "sdata" (.add (.mul (.var "ep") (.sym "EPOLL_WATCH_MAX" 64)) (.var "j"))) (.var "data"),   -- 95
      .xchg "_" (Ref.at "sarm" (.add (.mul (.var "ep") (.sym "EPOLL_WATCH_MAX" 64)) (.var "j"))) (.lit 1),   -- 96
      .jmp 99,   -- 97
      .xchg "_" (Ref.at "used" (.add (.mul (.var "ep") (.sym "EPOLL_WATCH_MAX" 64)) (.var "j"))) (.lit 0),   -- 98
      .assign "r" (.lit 0),   -- 99
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 100
      .br (.eq (.var "r") (.lit 0)) 104,   -- 101
      .fetchAdd "_" (Ref.scalar "pseq") (.lit 1),   -- 102
      .jmp 104,   -- 103
      .jmp 105,   -- 104
      .jmp 106,   -- 105
      .jmp 231,   -- 106
      .choose "max" (.lit 65),   -- 107
      .choose "zero" (.lit 2),   -- 108
      .choose "peek" (.lit 2),   -- 109
      .assign "p" (.lit 0),   -- 110
      .br (.ne (.var "max") (.lit 0)) 231,   -- 111
      .br .tt 230,   -- 112
      .load "sq" (Ref.scalar "pseq"),   -- 113
      .load "st" (Ref.at "cur" (.var "ep")),   -- 114
      .assign "i" (.lit 0),   -- 115
      .assign "cnt" (.lit 0),   -- 116
      .assign "ret" (.lit 0),   -- 117
      .br (.and (.lt (.var "i") (.sym "EPOLL_WATCH_MAX" 64)) (.and (.lt (.var "cnt") (.var "max")) (.eq (.var "ret") (.lit 0)))) 204,   -- 118
      .assign "j" (.mod (.add (.var "st") (.var "i")) (.sym "EPOLL_WATCH_MAX" 64)),   -- 119
      .assign "got" (.lit 0),   -- 120
      .assign "l" (.var "ep"),   -- 121
      .assign "me" .cpu,   -- 122
      .load "self" (Ref.at "current" (.var "me")),   -- 123
      .br .tt 130,   -- 124
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 125
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 129,   -- 126
      .jmp 130,   -- 127
      .jmp 129,   -- 128
      .jmp 124,   -- 129
      .load "u" (Ref.at "used" (.add (.mul (.var "ep") (.sym "EPOLL_WATCH_MAX" 64)) (.var "j"))),   -- 130
      .load "fd" (Ref.at "sfd" (.add (.mul (.var "ep") (.sym "EPOLL_WATCH_MAX" 64)) (.var "j"))),   -- 131
      .load "ev" (Ref.at "sev" (.add (.mul (.var "ep") (.sym "EPOLL_WATCH_MAX" 64)) (.var "j"))),   -- 132
      .load "id0" (Ref.at "sid" (.add (.mul (.var "ep") (.sym "EPOLL_WATCH_MAX" 64)) (.var "j"))),   -- 133
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 134
      .br (.ne (.var "u") (.lit 0)) 177,   -- 135
      .load "pid" (Ref.at "ftab" (.var "fd")),   -- 136
      .br (.ne (.var "pid") (.lit 0)) 141,   -- 137
      .load "pgen" (Ref.at "fgen" (.var "pid")),   -- 138
      .load "m" (Ref.at "frdy" (.var "pid")),   -- 139
      .jmp 142,   -- 140
      .assign "m" (.lit 0),   -- 141
      .assign "l" (.var "ep"),   -- 142
      .assign "me" .cpu,   -- 143
      .load "self" (Ref.at "current" (.var "me")),   -- 144
      .br .tt 151,   -- 145
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 146
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 150,   -- 147
      .jmp 151,   -- 148
      .jmp 150,   -- 149
      .jmp 145,   -- 150
      .load "u" (Ref.at "used" (.add (.mul (.var "ep") (.sym "EPOLL_WATCH_MAX" 64)) (.var "j"))),   -- 151
      .load "f" (Ref.at "sfd" (.add (.mul (.var "ep") (.sym "EPOLL_WATCH_MAX" 64)) (.var "j"))),   -- 152
      .load "e2" (Ref.at "sev" (.add (.mul (.var "ep") (.sym "EPOLL_WATCH_MAX" 64)) (.var "j"))),   -- 153
      .load "id" (Ref.at "sid" (.add (.mul (.var "ep") (.sym "EPOLL_WATCH_MAX" 64)) (.var "j"))),   -- 154
      .br (.and (.ne (.var "u") (.lit 0)) (.and (.eq (.var "f") (.var "fd")) (.and (.eq (.var "e2") (.var "ev")) (.eq (.var "id") (.var "id0"))))) 175,   -- 155
      .br (.ne (.var "id") (.var "pid")) 159,   -- 156
      .xchg "_" (Ref.at "used" (.add (.mul (.var "ep") (.sym "EPOLL_WATCH_MAX" 64)) (.var "j"))) (.lit 0),   -- 157
      .jmp 174,   -- 158
      .br (.ne (.var "m") (.lit 0)) 174,   -- 159
      .load "et" (Ref.at "set" (.add (.mul (.var "ep") (.sym "EPOLL_WATCH_MAX" 64)) (.var "j"))),   -- 160
      .load "a" (Ref.at "sarm" (.add (.mul (.var "ep") (.sym "EPOLL_WATCH_MAX" 64)) (.var "j"))),   -- 161
      .load "g" (Ref.at "sgen" (.add (.mul (.var "ep") (.sym "EPOLL_WATCH_MAX" 64)) (.var "j"))),   -- 162
      .br (.or (.eq (.var "et") (.lit 0)) (.or (.ne (.var "a") (.lit 0)) (.ne (.var "g") (.var "pgen")))) 173,   -- 163
      .br (.and (.ne (.var "et") (.lit 0)) (.eq (.var "peek") (.lit 0))) 170,   -- 164
      .xchg "_" (Ref.at "sarm" (.add (.mul (.var "ep") (.sym "EPOLL_WATCH_MAX" 64)) (.var "j"))) (.lit 0),   -- 165
      .br (.lt (.var "g") (.var "pgen")) 169,   -- 166
      .xchg "_" (Ref.at "sgen" (.add (.mul (.var "ep") (.sym "EPOLL_WATCH_MAX" 64)) (.var "j"))) (.var "pgen"),   -- 167
      .jmp 169,   -- 168
      .jmp 170,   -- 169
      .load "d" (Ref.at "sdata" (.add (.mul (.var "ep") (.sym "EPOLL_WATCH_MAX" 64)) (.var "j"))),   -- 170
      .assign "got" (.lit 1),   -- 171
      .jmp 173,   -- 172
      .jmp 174,   -- 173
      .jmp 175,   -- 174
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 175
      .jmp 177,   -- 176
      .br (.ne (.var "got") (.lit 0)) 202,   -- 177
      .br (.ne (.var "peek") (.lit 0)) 181,   -- 178
      .assign "cnt" (.add (.var "cnt") (.lit 1)),   -- 179
      .jmp 201,   -- 180
      .prim "epoll_event_put(m, d)",   -- 181
      .assign "q" (.add (.var "p") (.mul (.sym "EPOLL_EVENT_LEN" 12) (.var "cnt"))),   -- 182
      .choose "left" (.lit 2),   -- 183
      .br (.ne (.var "left") (.lit 0)) 199,   -- 184
      .assign "ret" (.sym "ERR(EFAULT)" 18446744073709551602),   -- 185
      .assign "l" (.var "ep"),   -- 186
      .assign "me" .cpu,   -- 187
      .load "self" (Ref.at "current" (.var "me")),   -- 188
      .br .tt 195,   -- 189
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 190
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 194,   -- 191
      .jmp 195,   -- 192
      .jmp 194,   -- 193
      .jmp 189,   -- 194
      .xchg "_" (Ref.at "sarm" (.add (.mul (.var "ep") (.sym "EPOLL_WATCH_MAX" 64)) (.var "j"))) (.lit 1),   -- 195
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 196
      .fetchAdd "_" (Ref.scalar "pseq") (.lit 1),   -- 197
      .jmp 201,   -- 198
      .assign "cnt" (.add (.var "cnt") (.lit 1)),   -- 199
      .xchg "_" (Ref.at "cur" (.var "ep")) (.mod (.add (.var "j") (.lit 1)) (.sym "EPOLL_WATCH_MAX" 64)),   -- 200
      .jmp 202,   -- 201
      .assign "i" (.add (.var "i") (.lit 1)),   -- 202
      .jmp 118,   -- 203
      .br (.ne (.var "cnt") (.lit 0)) 207,   -- 204
      .assign "ret" (.var "cnt"),   -- 205
      .jmp 207,   -- 206
      .br (.or (.ne (.var "ret") (.lit 0)) (.ne (.var "zero") (.lit 0))) 210,   -- 207
      .jmp 230,   -- 208
      .jmp 210,   -- 209
      .assign "ws" (.sym "SLEEPQ_WOKEN" 1),   -- 210
      .load "cs" (Ref.scalar "pseq"),   -- 211
      .br (.and (.eq (.var "cs") (.var "sq")) (.eq (.var "ws") (.sym "SLEEPQ_WOKEN" 1))) 222,   -- 212
      .choose "sg" (.lit 3),   -- 213
      .br (.eq (.var "sg") (.lit 1)) 217,   -- 214
      .assign "ws" (.sym "SLEEPQ_INTR" 3),   -- 215
      .jmp 220,   -- 216
      .br (.eq (.var "sg") (.lit 2)) 220,   -- 217
      .assign "ws" (.sym "SLEEPQ_TIMEOUT" 2),   -- 218
      .jmp 220,   -- 219
      .load "cs" (Ref.scalar "pseq"),   -- 220
      .jmp 212,   -- 221
      .br (.eq (.var "ws") (.sym "SLEEPQ_INTR" 3)) 226,   -- 222
      .assign "ret" (.sym "ERR(ERESTARTNOHAND)" 18446744073709551102),   -- 223
      .jmp 230,   -- 224
      .jmp 226,   -- 225
      .br (.eq (.var "ws") (.sym "SLEEPQ_TIMEOUT" 2)) 229,   -- 226
      .jmp 230,   -- 227
      .jmp 229,   -- 228
      .jmp 112,   -- 229
      .jmp 231,   -- 230
      .jmp 232,   -- 231
      .jmp 2   -- 232
    ] := by
  decide

end Files.Epoll
