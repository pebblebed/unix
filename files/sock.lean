-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Sem
import model.Tactics

/-!
# files/sock.lean

The kernel's sockets of one network connection (files/INVARIANTS.md,
"file_ops", sock; PLAN.md, n2b; doc/sock-survey.md, section 2 (b);
doc/netsock.md): the program. The kernel holds no protocol. A socket
here is a slot of a table: an id the daemon names it by, and one word
of readiness that the daemon's notifications write and that poll,
epoll and every blocking call read, without asking the daemon.

## The words

Per table (what one open of /dev/netsock makes): `down`, 0 until the
connection ends; `ctr`, the tickets drawn. Per slot `i`, below
NETSOCK_SOCK_MAX:

* `st[i]`: 0 for a free slot; SOCK_CLAIM while a creator is making a
  socket in it; else the socket's id, `ticket * NETSOCK_SOCK_MAX +
  i`, the ticket the counter's value at the draw plus one. The
  counter only counts up, so an id is drawn once in a table (the
  glue draws from one counter for every table, so once at all), and
  an id's low digits are its slot: a notification finds its socket
  with no search, and an old id is refused by a compare with `st[i]`.
* `word[i]`: the readiness, `seq * SOCK_SEQ_STEP + mask`: the
  sequence number and mask of the newest notification taken; 0 for
  a socket no notification has named; SOCK_DEAD, greater than any
  of them, once the connection has ended.
* `wseq[i]`: the wait word of the slot's one channel, counted up
  (under the channel's sleep-queue lock, poll notified) after every
  change of `word[i]`. It is the file's event generation
  (file_ops.gen).
* `pin[i]`, `pout[i]`: the notifications that have entered and left
  slot `i`. Both only count up.

## Why the pins

A notification names a socket by an id of the daemon's choosing, and
may be handled long after the socket was closed. Its check of the id
(`st[i]`) and its write of the readiness (`word[i]`) are two
instructions; between them the socket may be closed and the slot
taken by a new socket, whose word the late write must not touch. So
a notification counts `pin[i]` up before it reads `st[i]` and
`pout[i]` up when it is done, and a creator that has claimed a slot
(its compare-and-swap of `st[i]` from 0 to SOCK_CLAIM) reads
`pout[i]` and then `pin[i]`: equal, and no notification was inside
when `pin[i]` was read, and any that enters later reads `st[i]`
after the claim and is refused; not equal, and the creator gives the
slot back and tries the next. Then the creator resets the word,
draws the id and publishes it. Nothing waits and nothing retries: a
daemon that floods notifications can make socket(2) find no slot (an
error to its caller), and nothing else.

No lock is taken and there is no plain store: every word is loaded,
exchanged, compared-and-swapped or counted. The theorems
(files/sock_inv.lean) therefore hold of x86-TSO runs.

## The calls the module makes and does not emit

* `sock_wake(n, i)` (files/sock_prims.h, trusted): `wseq[i]`
  counted up under the channel's sleep-queue lock, everyone on the
  channel woken, poll notified; the eventfd's wake.
* `ws = sleepq_wait(sock_chan(n, i), &wseq, sq, 0, 0)`: back with
  SLEEPQ_INTR, or back once the word is no longer `sq` (`waitBody`,
  the eventfd's).

## What a call answers

`r = sock_alloc(n)`: a new socket's id, or 0 with no slot to be had.
On a table that is down the socket is made dead. `sock_free(n, id)`:
the slot of `id` freed; its caller is the one holder of `id`
(the open file's release), once. `r = sock_notify(n, id, sq, m)`: a
notification `sq`, `m` for `id`: 1, taken, or not newer than the
word and ignored; ERR(ENOENT), `id` names no socket. The caller has
checked `1 <= sq <= NETSOCK_SEQ_MAX` and `m < SOCK_SEQ_STEP`.
`sock_abort(n)`: the table down, every slot's word dead and its
sleepers woken. `r = sock_wait(n, i, w0)`: 0 once `word[i]` is not
`w0`; ERR(ERESTARTSYS) when a signal ends the sleep.

## The test

Every CPU, forever: makes a socket when it holds none, frees the one
it holds, notifies any id with any sequence and mask, waits on any
slot for any word to change, or aborts. A CPU holds at most one
socket at a time in the test (`mine`); the theorems are of a slot,
and name no holder but through `st`.
-/

set_option warningAsError true

namespace Files.Sock
open Model

/-- `NETSOCK_SOCK_MAX`: the slots of a table, and an id's modulus. -/
def SM : Nat := 1024
/-- `SOCK_SEQ_STEP`: a sequence number's unit in a word. -/
def KW : Nat := 65536
/-- One more than `NETSOCK_SEQ_MAX`. -/
def SQB : Nat := 2 ^ 47
/-- `SOCK_DEAD`: the word of a socket whose connection has ended. -/
def DEADV : Nat := 2 ^ 63 + 29

def sockMax : Expr := .sym "NETSOCK_SOCK_MAX" SM
def seqStep : Expr := .sym "SOCK_SEQ_STEP" KW
def sockClaim : Expr := .sym "SOCK_CLAIM" 1
def sockDead : Expr := .sym "SOCK_DEAD" DEADV
def errENOENT : Expr := .sym "ERR(ENOENT)" (2 ^ 64 - 2)
def errRESTART : Expr := .sym "ERR(ERESTARTSYS)" (2 ^ 64 - 512)
def sqWOKEN : Expr := .sym "SLEEPQ_WOKEN" 1
def sqINTR : Expr := .sym "SLEEPQ_INTR" 3

def v (x : String) : Expr := .var x

def stOf (i : Expr) : Ref := Ref.at "st" i
def wordOf (i : Expr) : Ref := Ref.at "word" i
def wseqOf (i : Expr) : Ref := Ref.at "wseq" i
def pinOf (i : Expr) : Ref := Ref.at "pin" i
def poutOf (i : Expr) : Ref := Ref.at "pout" i
def downR : Ref := Ref.scalar "down"
def ctrR : Ref := Ref.scalar "ctr"

/-- A statement list as a sequence. -/
def seqs : List Stmt → Stmt
  | [] => .skip
  | [s] => s
  | s :: r => .seq s (seqs r)

/-- `ws = sleepq_wait(c, word, sq, 0, 0)`: interrupted, or back once
the word is no longer `sq`. -/
def waitBody : Stmt := seqs [
  .assign "ws" sqWOKEN,
  .load "cs" (wseqOf (v "i")),
  .«while» (.and (.eq (v "cs") (v "sq")) (.ne (v "ws") sqINTR)) (seqs [
    .choose "sg" (.lit 2),
    .ite (.ne (v "sg") (.lit 0)) (.assign "ws" sqINTR) .skip,
    .load "cs" (wseqOf (v "i"))])]

def wait : Stmt :=
  .call "ws = sleepq_wait(sock_chan(n, i), sock_wseq(n, i), sq, 0, 0)" waitBody

/-- `sock_wake(n, i)`: the wait word counted up and everyone on the
channel woken. -/
def wake : Stmt := .call "sock_wake(n, i)" (.fetchAdd "_" (wseqOf (v "i")) (.lit 1))

/-- `r = sock_alloc(n)`: the first free slot no notification is
inside, claimed, its word reset, an id drawn and published; then the
look at `down`. -/
def alloc : Stmt := .block (seqs [
  .assign "r" (.lit 0),
  .assign "i" (.lit 0),
  .«while» (.lt (v "i") sockMax) (seqs [
    .cas "old" (stOf (v "i")) (.lit 0) sockClaim,
    .ite (.eq (v "old") (.lit 0))
      (seqs [
        .load "po" (poutOf (v "i")),
        .load "pi" (pinOf (v "i")),
        .ite (.eq (v "pi") (v "po"))
          (seqs [
            .xchg "_" (wordOf (v "i")) (.lit 0),
            wake,
            .fetchAdd "t" ctrR (.lit 1),
            .assign "t" (.add (v "t") (.lit 1)),
            .assign "r" (.add (.mul (v "t") sockMax) (v "i")),
            .xchg "_" (stOf (v "i")) (v "r"),
            .load "d" downR,
            .ite (.ne (v "d") (.lit 0))
              (seqs [.xchg "_" (wordOf (v "i")) sockDead, wake])
              .skip,
            .ret])
          (.xchg "_" (stOf (v "i")) (.lit 0))])
      .skip,
    .assign "i" (.add (v "i") (.lit 1))])])

/-- `sock_free(n, id)`: the slot free again. -/
def free : Stmt := .xchg "_" (stOf (.mod (v "id") sockMax)) (.lit 0)

/-- `r = sock_notify(n, id, sq, m)`: the word made `sq`, `m` by one
exchange from a word with an older sequence, inside the pins. -/
def notify : Stmt := .block (seqs [
  .ite (.lt (v "id") sockMax) (seqs [.assign "r" errENOENT, .ret]) .skip,
  .assign "i" (.mod (v "id") sockMax),
  .fetchAdd "_" (pinOf (v "i")) (.lit 1),
  .load "t" (stOf (v "i")),
  .ite (.ne (v "t") (v "id"))
    (seqs [.fetchAdd "_" (poutOf (v "i")) (.lit 1), .assign "r" errENOENT, .ret])
    .skip,
  .assign "lo" (.mul (v "sq") seqStep),
  .assign "nw" (.add (v "lo") (v "m")),
  .«while» .tt (seqs [
    .load "w" (wordOf (v "i")),
    .ite (.lt (v "w") (v "lo"))
      (seqs [
        .cas "old" (wordOf (v "i")) (v "w") (v "nw"),
        .ite (.eq (v "old") (v "w"))
          (seqs [wake, .fetchAdd "_" (poutOf (v "i")) (.lit 1), .assign "r" (.lit 1), .ret])
          .skip])
      (seqs [.fetchAdd "_" (poutOf (v "i")) (.lit 1), .assign "r" (.lit 1), .ret])])])

/-- `sock_abort(n)`: the table down, then every slot's word dead and
its sleepers woken. -/
def abort : Stmt := seqs [
  .xchg "_" downR (.lit 1),
  .assign "i" (.lit 0),
  .«while» (.lt (v "i") sockMax) (seqs [
    .xchg "_" (wordOf (v "i")) sockDead,
    wake,
    .assign "i" (.add (v "i") (.lit 1))])]

/-- `r = sock_wait(n, i, w0)`: a sleep until slot `i`'s word is not
`w0`: the wait word read, then the word, then the sleep. -/
def waitw : Stmt := .block (
  .«while» .tt (seqs [
    .load "sq" (wseqOf (v "i")),
    .load "w" (wordOf (v "i")),
    .ite (.ne (v "w") (v "w0")) (seqs [.assign "r" (.lit 0), .ret]) .skip,
    wait,
    .ite (.eq (v "ws") sqINTR) (seqs [.assign "r" errRESTART, .ret]) .skip]))

/-- What every CPU in the proof runs, forever. -/
def test : Stmt :=
  .«while» .tt (seqs [
    .choose "op" (.lit 5),
    .ite (.eq (v "op") (.lit 0))
      (.ite (.eq (v "mine") (.lit 0))
        (seqs [.call "r = sock_alloc(n)" alloc, .assign "mine" (v "r")])
        (seqs [.assign "id" (v "mine"), .call "sock_free(n, id)" free,
               .assign "mine" (.lit 0)]))
      (.ite (.eq (v "op") (.lit 1))
        (seqs [.choose "id" (.lit (2 ^ 64)), .choose "sq" (.lit SQB),
               .choose "m" (.lit KW),
               .call "r = sock_notify(n, id, sq, m)" notify])
        (.ite (.eq (v "op") (.lit 2))
          (seqs [.choose "i" sockMax, .choose "w0" (.lit (2 ^ 64)),
                 .call "r = sock_wait(n, i, w0)" waitw])
          (.ite (.eq (v "op") (.lit 3))
            (.call "sock_abort(n)" abort)
            .skip)))])

def prog : List Instr := compile test 0

set_option maxRecDepth 16000 in
/-- The flat form, so pcs can be named in the invariant
(`#eval IO.println (progEqSource prog)` prints it). -/
theorem prog_eq : prog =
    [
      .br .tt 104,   -- 0
      .choose "op" (.lit 5),   -- 1
      .br (.eq (.var "op") (.lit 0)) 35,   -- 2
      .br (.eq (.var "mine") (.lit 0)) 31,   -- 3
      .assign "r" (.lit 0),   -- 4
      .assign "i" (.lit 0),   -- 5
      .br (.lt (.var "i") (.sym "NETSOCK_SOCK_MAX" 1024)) 29,   -- 6
      .cas "old" (Ref.at "st" (.var "i")) (.lit 0) (.sym "SOCK_CLAIM" 1),   -- 7
      .br (.eq (.var "old") (.lit 0)) 27,   -- 8
      .load "po" (Ref.at "pout" (.var "i")),   -- 9
      .load "pi" (Ref.at "pin" (.var "i")),   -- 10
      .br (.eq (.var "pi") (.var "po")) 25,   -- 11
      .xchg "_" (Ref.at "word" (.var "i")) (.lit 0),   -- 12
      .fetchAdd "_" (Ref.at "wseq" (.var "i")) (.lit 1),   -- 13
      .fetchAdd "t" (Ref.scalar "ctr") (.lit 1),   -- 14
      .assign "t" (.add (.var "t") (.lit 1)),   -- 15
      .assign "r" (.add (.mul (.var "t") (.sym "NETSOCK_SOCK_MAX" 1024)) (.var "i")),   -- 16
      .xchg "_" (Ref.at "st" (.var "i")) (.var "r"),   -- 17
      .load "d" (Ref.scalar "down"),   -- 18
      .br (.ne (.var "d") (.lit 0)) 23,   -- 19
      .xchg "_" (Ref.at "word" (.var "i")) (.sym "SOCK_DEAD" 9223372036854775837),   -- 20
      .fetchAdd "_" (Ref.at "wseq" (.var "i")) (.lit 1),   -- 21
      .jmp 23,   -- 22
      .jmp 29,   -- 23
      .jmp 26,   -- 24
      .xchg "_" (Ref.at "st" (.var "i")) (.lit 0),   -- 25
      .jmp 27,   -- 26
      .assign "i" (.add (.var "i") (.lit 1)),   -- 27
      .jmp 6,   -- 28
      .assign "mine" (.var "r"),   -- 29
      .jmp 34,   -- 30
      .assign "id" (.var "mine"),   -- 31
      .xchg "_" (Ref.at "st" (.mod (.var "id") (.sym "NETSOCK_SOCK_MAX" 1024))) (.lit 0),   -- 32
      .assign "mine" (.lit 0),   -- 33
      .jmp 103,   -- 34
      .br (.eq (.var "op") (.lit 1)) 69,   -- 35
      .choose "id" (.lit 18446744073709551616),   -- 36
      .choose "sq" (.lit 140737488355328),   -- 37
      .choose "m" (.lit 65536),   -- 38
      .br (.lt (.var "id") (.sym "NETSOCK_SOCK_MAX" 1024)) 43,   -- 39
      .assign "r" (.sym "ERR(ENOENT)" 18446744073709551614),   -- 40
      .jmp 68,   -- 41
      .jmp 43,   -- 42
      .assign "i" (.mod (.var "id") (.sym "NETSOCK_SOCK_MAX" 1024)),   -- 43
      .fetchAdd "_" (Ref.at "pin" (.var "i")) (.lit 1),   -- 44
      .load "t" (Ref.at "st" (.var "i")),   -- 45
      .br (.ne (.var "t") (.var "id")) 51,   -- 46
      .fetchAdd "_" (Ref.at "pout" (.var "i")) (.lit 1),   -- 47
      .assign "r" (.sym "ERR(ENOENT)" 18446744073709551614),   -- 48
      .jmp 68,   -- 49
      .jmp 51,   -- 50
      .assign "lo" (.mul (.var "sq") (.sym "SOCK_SEQ_STEP" 65536)),   -- 51
      .assign "nw" (.add (.var "lo") (.var "m")),   -- 52
      .br .tt 68,   -- 53
      .load "w" (Ref.at "word" (.var "i")),   -- 54
      .br (.lt (.var "w") (.var "lo")) 64,   -- 55
      .cas "old" (Ref.at "word" (.var "i")) (.var "w") (.var "nw"),   -- 56
      .br (.eq (.var "old") (.var "w")) 63,   -- 57
      .fetchAdd "_" (Ref.at "wseq" (.var "i")) (.lit 1),   -- 58
      .fetchAdd "_" (Ref.at "pout" (.var "i")) (.lit 1),   -- 59
      .assign "r" (.lit 1),   -- 60
      .jmp 68,   -- 61
      .jmp 63,   -- 62
      .jmp 67,   -- 63
      .fetchAdd "_" (Ref.at "pout" (.var "i")) (.lit 1),   -- 64
      .assign "r" (.lit 1),   -- 65
      .jmp 68,   -- 66
      .jmp 53,   -- 67
      .jmp 103,   -- 68
      .br (.eq (.var "op") (.lit 2)) 94,   -- 69
      .choose "i" (.sym "NETSOCK_SOCK_MAX" 1024),   -- 70
      .choose "w0" (.lit 18446744073709551616),   -- 71
      .br .tt 93,   -- 72
      .load "sq" (Ref.at "wseq" (.var "i")),   -- 73
      .load "w" (Ref.at "word" (.var "i")),   -- 74
      .br (.ne (.var "w") (.var "w0")) 79,   -- 75
      .assign "r" (.lit 0),   -- 76
      .jmp 93,   -- 77
      .jmp 79,   -- 78
      .assign "ws" (.sym "SLEEPQ_WOKEN" 1),   -- 79
      .load "cs" (Ref.at "wseq" (.var "i")),   -- 80
      .br (.and (.eq (.var "cs") (.var "sq")) (.ne (.var "ws") (.sym "SLEEPQ_INTR" 3))) 88,   -- 81
      .choose "sg" (.lit 2),   -- 82
      .br (.ne (.var "sg") (.lit 0)) 86,   -- 83
      .assign "ws" (.sym "SLEEPQ_INTR" 3),   -- 84
      .jmp 86,   -- 85
      .load "cs" (Ref.at "wseq" (.var "i")),   -- 86
      .jmp 81,   -- 87
      .br (.eq (.var "ws") (.sym "SLEEPQ_INTR" 3)) 92,   -- 88
      .assign "r" (.sym "ERR(ERESTARTSYS)" 18446744073709551104),   -- 89
      .jmp 93,   -- 90
      .jmp 92,   -- 91
      .jmp 72,   -- 92
      .jmp 103,   -- 93
      .br (.eq (.var "op") (.lit 3)) 103,   -- 94
      .xchg "_" (Ref.scalar "down") (.lit 1),   -- 95
      .assign "i" (.lit 0),   -- 96
      .br (.lt (.var "i") (.sym "NETSOCK_SOCK_MAX" 1024)) 102,   -- 97
      .xchg "_" (Ref.at "word" (.var "i")) (.sym "SOCK_DEAD" 9223372036854775837),   -- 98
      .fetchAdd "_" (Ref.at "wseq" (.var "i")) (.lit 1),   -- 99
      .assign "i" (.add (.var "i") (.lit 1)),   -- 100
      .jmp 97,   -- 101
      .jmp 103,   -- 102
      .jmp 0   -- 103
    ] := by
  decide

end Files.Sock
