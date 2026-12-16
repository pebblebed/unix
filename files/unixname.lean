-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Refine
import model.Tactics
import concurrency.adaptive_spec

/-!
# files/unixname.lean

The names of local sockets and their listeners' queues
(files/INVARIANTS.md, "file_ops", local socket; PLAN.md, n2f.3): the
program. Nine functions, emitted as files/unixname.c, by which a
local socket is bound to an abstract name or vnode, listens, is connected to
by name, accepts, and gives its name back at its close, while other
CPUs do the same.

## The design

* The records are a pool, UNIX_NAMES_MAX of them (1..NR; 0 is no
  record), each with UNIX_BACKLOG_MAX queue cells, static and never
  freed (files/unix_glue.c holds the storage). So a record's address
  is a record's for ever and nothing here is a question of memory's
  lifetime. What changes is a record's words: `nst` (0 free, else the
  token of the socket that claimed it), `nkey` (0, or the name it is
  published under), `nbl` (0, or the most connections that may wait:
  the listener's backlog and one, cut to UNIX_BACKLOG_MAX), its cells
  `q` (0, or the server half of a connection waiting to be accepted)
  with their stamps `qs`, the stamp counter `nstamp` and the wait
  word `nseq`.
* A record is claimed by a compare-and-swap of `nst` from 0 to the
  claimer's token (`unix_name_alloc`) and is its claimer's alone
  until `unix_name_free`: only the owner publishes it, sets its
  backlog, unpublishes it and frees it.
* Publication, the lookup of a name and the queue are under one
  adaptive lock, the name lock (concurrency/LOCKORDER, class
  unixname). `unix_name_bind` scans every record for the name and
  publishes its own only if none has it: no two published records
  have one name. `unix_name_connect` finds the record published
  under a name and puts a connection in a free cell of it in the
  same section: so a connect in flight holds no reference to a
  listener. It is wholly before the listener's unpublication, whose
  drain then finds what it queued, or wholly after, and finds no
  such name.
* A cell owns what it holds. The enqueue is a compare-and-swap of an
  empty cell (the scan under the lock found it empty; the exchange
  is what makes the count's equation hold of the text alone), the
  dequeue (`unix_name_accept`, the cell with the least stamp: the
  connection that has waited longest) and the close's drain
  (`unix_name_drain`) are exchanges for empty. So a connection
  queued is taken once, by one accept or by the drain.
* The close of a bound socket: `unix_name_unbind` (the name and the
  backlog cleared under the lock), `unix_name_drain` until it
  answers 0 (each connection it answers is the caller's to release),
  `unix_name_free`.

## A name is a key

A name's bytes are not words of the model. The model's `nkey` word
of a record is 0 or a key, and a caller's name is a key in the local
`key`; in the C, `key` is a pointer to the caller's name (its type
and abstract bytes or pinned vnode), `unix_name_same(j, key)` answers `key` when record `j`
is published under that identity and type and NULL otherwise, which is
equal to `key` exactly when the model's load of `nkey[j]` is;
`unix_name_publish(r, key)` copies the name into the record and marks
it published, and `unix_name_unpublish(r)` clears the mark. That the
three are the model's load and exchanges of `nkey` is by reading
(files/unix_glue.c; arch/x86_64/INVARIANTS.md): they are called only
under the name lock.

## What a call answers

`r = unix_name_alloc(tok)`: a record claimed for `tok` (not 0), or 0
with none free. `x = unix_name_bind(r, key)`: 0 and `r` is published
under `key`, or ERR(EADDRINUSE). `unix_name_listen(r, bl)`.
`x = unix_name_connect(key, e)`: 0 and `e` is queued at the record
published under `key`; ERR(ECONNREFUSED) with no such record or one
that does not listen; or that record's number (1..UNIX_NAMES_MAX,
which no error is) when its queue is full: the caller keeps `e` and
may wait on the record's wait word. `e = unix_name_accept(r)`: the
connection that waited longest, or 0. `unix_name_unbind(r)`,
`e = unix_name_drain(r)`, `unix_name_free(r)`: the close, above.
`unix_name_wake(r)` (files/unix_glue.c, trusted): the record's wait
word counted up, its sleepers woken, poll notified; called here after
every section that changed what a waiter waits for.

## The test

Every CPU, forever, with a record of its own in its hand (`hr`) or
none and a reference to a pair in its other hand (`hp`) or none. It
claims a record and binds it to any key (freeing it when the name is
taken), sets its record's backlog, closes its record (unbind, drain,
free, each drained connection put); makes a pair (a count from 0 to
1, then a second reference kept elsewhere: the client's half, `ext`),
takes back a reference kept elsewhere (a client's close), puts its
hand; connects its hand to any key; accepts from any record at all,
bound or not, its own or not. A pair's count is `refs`; a pair is a
number 1..NP here and a pointer in the C.

The lock is taken through its specification
(concurrency/adaptive_spec.lean). No plain store: every write is an
exchange, a compare-and-swap or an increment, so the theorems hold of
x86-TSO runs as stated (files/unixname_inv.lean, `prog_storeFree`).
-/

set_option warningAsError true

namespace Files.Unixname
open Model Concurrency.Adaptive Concurrency.Adaptive.Spec

/-- `UNIX_NAMES_MAX` and `UNIX_BACKLOG_MAX` (files/unix.h). -/
def NR : Nat := 64
def NB : Nat := 32
/-- Pairs are 1..NP and keys 1..NK in the test. -/
def NP : Nat := 2
/-- An abstract byte string (interned including its length) or a
pinned vnode number, tagged with stream, datagram or seqpacket.
The encoding labels equivalence classes. C tests equality directly. -/
inductive Name where
  | abstractName (bytes : Fin (2^64))
  | path (vnode : Fin (2^64))

def keyOf (kind : Fin 3) : Name → Nat
  | .abstractName b => 6 * b.val + kind.val + 1
  | .path v => 6 * v.val + kind.val + 4

def NK : Nat := 6 * 2^64

theorem key_range (t : Fin 3) (a : Name) : 0 < keyOf t a ∧ keyOf t a ≤ NK := by
  cases a <;> simp only [keyOf, NK] <;> omega

theorem key_same (t u : Fin 3) (a b : Name) :
    keyOf t a = keyOf u b ↔ t = u ∧ a = b := by
  cases a <;> cases b <;> simp [keyOf, Fin.ext_iff] <;> omega

def v (x : String) : Expr := .var x
def namesMax : Expr := .sym "UNIX_NAMES_MAX" NR
def backlogMax : Expr := .sym "UNIX_BACKLOG_MAX" NB
def errEADDRINUSE : Expr := .sym "ERR(EADDRINUSE)" (2 ^ 64 - 98)
def errECONNREFUSED : Expr := .sym "ERR(ECONNREFUSED)" (2 ^ 64 - 111)

def nstOf (r : Expr) : Ref := Ref.at "nst" r
def nkeyOf (r : Expr) : Ref := Ref.at "nkey" r
def nblOf (r : Expr) : Ref := Ref.at "nbl" r
def nstampOf (r : Expr) : Ref := Ref.at "nstamp" r
def nseqOf (r : Expr) : Ref := Ref.at "nseq" r
/-- Cell `j` of record `r`. -/
def cellAt (j : String) : Expr := .add (.mul (v "r") backlogMax) (v j)
def qOf (j : String) : Ref := Ref.at "q" (cellAt j)
def qsOf (j : String) : Ref := Ref.at "qs" (cellAt j)
def refsOf (x : Expr) : Ref := Ref.at "refs" x
def extOf (x : Expr) : Ref := Ref.at "ext" x

/-- A statement list as a sequence. -/
def seqs : List Stmt → Stmt
  | [] => .skip
  | [s] => s
  | s :: r => .seq s (seqs r)

def lockN (acq : Stmt) : Stmt :=
  .seq (.ghost (.assign "l" (.lit 0))) (.call "adaptive_acquire(&unix_name_lock)" acq)
def unlockN (rel : Stmt) : Stmt := .call "adaptive_release(&unix_name_lock)" rel

/-- `k2 = unix_name_same(j, key)`: the model's load of record `j`'s
name; in the C, `key` when `j` is published under `key`'s name. -/
def same : Stmt := .call "k2 = unix_name_same(j, key)" (.load "k2" (nkeyOf (v "j")))

/-- `unix_name_wake(r)`: the wait word counted up, the sleepers woken. -/
def wake : Stmt := .call "unix_name_wake(r)" (.fetchAdd "_" (nseqOf (v "r")) (.lit 1))

/-- `r = unix_name_alloc(tok)`: the first free record, claimed. -/
def allocS : Stmt := .block (seqs [
  .assign "r" (.lit 1),
  .«while» (.lt (v "r") (.add namesMax (.lit 1))) (seqs [
    .cas "ok" (nstOf (v "r")) (.lit 0) (v "tok"),
    .ite (.eq (v "ok") (.lit 0)) .ret .skip,
    .assign "r" (.add (v "r") (.lit 1))]),
  .assign "r" (.lit 0)])

/-- `x = unix_name_bind(r, key)`: the caller's record published
under `key` unless a record is. -/
def bindS (acq rel : Stmt) : Stmt := seqs [
  lockN acq,
  .assign "dup" (.lit 0),
  .assign "j" (.lit 1),
  .«while» (.lt (v "j") (.add namesMax (.lit 1))) (seqs [
    same,
    .ite (.eq (v "k2") (v "key")) (.assign "dup" (.lit 1)) .skip,
    .assign "j" (.add (v "j") (.lit 1))]),
  .ite (.ne (v "dup") (.lit 0))
    (.assign "x" errEADDRINUSE)
    (seqs [.call "unix_name_publish(r, key)" (.xchg "_" (nkeyOf (v "r")) (v "key")), .assign "x" (.lit 0)]),
  unlockN rel]

/-- `unix_name_listen(r, bl)`: the most that may wait, cut to the
cells there are. -/
def listenS : Stmt := seqs [
  .ite (.lt backlogMax (v "bl")) (.assign "bl" backlogMax) .skip,
  .xchg "_" (nblOf (v "r")) (v "bl")]

/-- The typed lookup shared by connect and datagram sends.
The caller holds the name lock through use of the result. -/
def lookupS : Stmt := seqs [
  .assign "r" (.lit 0),
  .assign "j" (.lit 1),
  .«while» (.lt (v "j") (.add namesMax (.lit 1))) (seqs [
    same,
    .ite (.eq (v "k2") (v "key")) (.assign "r" (v "j")) .skip,
    .assign "j" (.add (v "j") (.lit 1))])]

/-- `x = unix_name_connect(key, e)`: the connection `e` queued at the
record published under `key`, in one section. -/
def connectS (acq rel : Stmt) : Stmt := seqs [
  lockN acq,
  .call "r = unix_name_lookup(key)" lookupS,
  .assign "x" errECONNREFUSED,
  .ite (.ne (v "r") (.lit 0))
    (seqs [
      .load "bl" (nblOf (v "r")),
      .ite (.ne (v "bl") (.lit 0))
        (seqs [
          .assign "cn" (.lit 0),
          .assign "hf" (.lit 0),
          .assign "fj" (.lit 0),
          .assign "j" (.lit 0),
          .«while» (.lt (v "j") backlogMax) (seqs [
            .load "c" (qOf "j"),
            .ite (.ne (v "c") (.lit 0))
              (.assign "cn" (.add (v "cn") (.lit 1)))
              (.ite (.eq (v "hf") (.lit 0)) (seqs [.assign "fj" (v "j"), .assign "hf" (.lit 1)]) .skip),
            .assign "j" (.add (v "j") (.lit 1))]),
          .assign "x" (v "r"),
          .ite (.and (.ne (v "hf") (.lit 0)) (.lt (v "cn") (v "bl")))
            (seqs [
              .fetchAdd "s" (nstampOf (v "r")) (.lit 1),
              .xchg "_" (qsOf "fj") (v "s"),
              .cas "ok" (qOf "fj") (.lit 0) (v "e"),
              .ite (.eq (v "ok") (.lit 0)) (.assign "x" (.lit 0)) .skip])
            .skip])
        .skip])
    .skip,
  unlockN rel,
  .ite (.eq (v "x") (.lit 0)) wake .skip]

/-- `e = unix_name_accept(r)`: the waiting connection with the least
stamp, taken out of its cell. -/
def acceptS (acq rel : Stmt) : Stmt := seqs [
  lockN acq,
  .assign "hb" (.lit 0),
  .assign "bj" (.lit 0),
  .assign "bs" (.lit 0),
  .assign "j" (.lit 0),
  .«while» (.lt (v "j") backlogMax) (seqs [
    .load "c" (qOf "j"),
    .ite (.ne (v "c") (.lit 0))
      (seqs [
        .load "s" (qsOf "j"),
        .ite (.or (.eq (v "hb") (.lit 0)) (.lt (v "s") (v "bs")))
          (seqs [.assign "bj" (v "j"), .assign "bs" (v "s"), .assign "hb" (.lit 1)])
          .skip])
      .skip,
    .assign "j" (.add (v "j") (.lit 1))]),
  .assign "e" (.lit 0),
  .ite (.ne (v "hb") (.lit 0)) (.xchg "e" (qOf "bj") (.lit 0)) .skip,
  unlockN rel,
  .ite (.ne (v "e") (.lit 0)) wake .skip]

/-- `unix_name_unbind(r)`: the caller's record unpublished and its
backlog cleared. -/
def unbindS (acq rel : Stmt) : Stmt := seqs [
  lockN acq,
  .call "unix_name_unpublish(r)" (.xchg "_" (nkeyOf (v "r")) (.lit 0)),
  .xchg "_" (nblOf (v "r")) (.lit 0),
  unlockN rel,
  wake]

/-- `e = unix_name_drain(r)`: a connection still in a cell of the
caller's unpublished record, taken; 0 when every cell is empty. -/
def drainS : Stmt := .block (seqs [
  .assign "e" (.lit 0),
  .assign "j" (.lit 0),
  .«while» (.lt (v "j") backlogMax) (seqs [
    .xchg "e" (qOf "j") (.lit 0),
    .ite (.ne (v "e") (.lit 0)) .ret .skip,
    .assign "j" (.add (v "j") (.lit 1))])])

/-- `unix_name_free(r)`: the caller's record, unpublished and
drained, free again. -/
def freeS : Stmt := .xchg "_" (nstOf (v "r")) (.lit 0)

/-- A reference to the pair `x` put: the decrement, as a
compare-and-swap loop (files/flight.lean's `decr`). -/
def put (x : String) : Stmt := seqs [
  .load "ov" (refsOf (v x)),
  .cas "sn" (refsOf (v x)) (v "ov") (.sub (v "ov") (.lit 1)),
  .«while» (.ne (v "sn") (v "ov"))
    (.seq (.assign "ov" (v "sn")) (.cas "sn" (refsOf (v x)) (v "ov") (.sub (v "ov") (.lit 1))))]

/-- An `if` chain on the test's operation. -/
def opChain : Nat → List Stmt → Stmt
  | _, [] => .skip
  | _, [s] => s
  | k, s :: r => .ite (.eq (v "op") (.lit k)) s (opChain (k + 1) r)

def ops (acq rel : Stmt) : List Stmt := [
  -- 0: a record claimed and bound to any key
  .ite (.eq (v "hr") (.lit 0))
    (seqs [.assign "tok" (.add .cpu (.lit 1)),
           .call "r = unix_name_alloc(tok)" allocS,
           .ite (.ne (v "r") (.lit 0))
             (seqs [.choose "key" (.lit NK),
                    .assign "key" (.add (v "key") (.lit 1)),
                    .call "x = unix_name_bind(r, key)" (bindS acq rel),
                    .ite (.ne (v "x") (.lit 0))
                      (.call "unix_name_free(r)" freeS)
                      (.assign "hr" (v "r"))])
             .skip])
    .skip,
  -- 1: the hand's record listens, with any backlog
  .ite (.ne (v "hr") (.lit 0))
    (seqs [.assign "r" (v "hr"),
           .choose "bl" (.lit (NB + 3)),
           .call "unix_name_listen(r, bl)" listenS])
    .skip,
  -- 2: the hand's record closed
  .ite (.ne (v "hr") (.lit 0))
    (seqs [.assign "r" (v "hr"),
           .assign "hr" (.lit 0),
           .call "unix_name_unbind(r)" (unbindS acq rel),
           .call "e = unix_name_drain(r)" drainS,
           .«while» (.ne (v "e") (.lit 0)) (seqs [
             .assign "g" (v "e"),
             put "g",
             .call "e = unix_name_drain(r)" drainS]),
           .call "unix_name_free(r)" freeS])
    .skip,
  -- 3: a pair made, its second reference kept elsewhere
  .ite (.eq (v "hp") (.lit 0))
    (seqs [.choose "p" (.lit (NP + 1)),
           .ite (.ne (v "p") (.lit 0))
             (seqs [.cas "ok" (refsOf (v "p")) (.lit 0) (.lit 1),
                    .ite (.eq (v "ok") (.lit 0))
                      (seqs [.assign "hp" (v "p"),
                             .fetchAdd "_" (refsOf (v "hp")) (.lit 1),
                             .fetchAdd "_" (extOf (v "hp")) (.lit 1)])
                      .skip])
             .skip])
    .skip,
  -- 4: a reference kept elsewhere, into the hand
  .ite (.eq (v "hp") (.lit 0))
    (seqs [.choose "p" (.lit (NP + 1)),
           .ite (.ne (v "p") (.lit 0))
             (seqs [.load "ev" (extOf (v "p")),
                    .ite (.ne (v "ev") (.lit 0))
                      (seqs [.cas "ok" (extOf (v "p")) (v "ev") (.sub (v "ev") (.lit 1)),
                             .ite (.eq (v "ok") (v "ev")) (.assign "hp" (v "p")) .skip])
                      .skip])
             .skip])
    .skip,
  -- 5: the hand put
  .ite (.ne (v "hp") (.lit 0))
    (seqs [put "hp", .assign "hp" (.lit 0)])
    .skip,
  -- 6: the hand connected to any key
  .ite (.ne (v "hp") (.lit 0))
    (seqs [.assign "e" (v "hp"),
           .choose "key" (.lit NK),
           .assign "key" (.add (v "key") (.lit 1)),
           .call "x = unix_name_connect(key, e)" (connectS acq rel),
           .ite (.eq (v "x") (.lit 0)) (.assign "hp" (.lit 0)) .skip])
    .skip,
  -- 7: an accept from any record
  .ite (.eq (v "hp") (.lit 0))
    (seqs [.choose "r" (.add namesMax (.lit 1)),
           .call "e = unix_name_accept(r)" (acceptS acq rel),
           .assign "hp" (v "e")])
    .skip]

/-- What every CPU in the proof runs, forever. -/
def test (acq rel : Stmt) : Stmt :=
  .seq initCpu (.«while» .tt (seqs [.choose "op" (.lit 8), opChain 0 (ops acq rel)]))

/-- The program the invariant is proved of: the lock's
specification for its bodies. -/
def prog : List Instr := compile (test absAcquire absRelease) 0

set_option maxRecDepth 16000 in
/-- The flat form, so pcs can be named in the invariant
(`#eval IO.println (progEqSource prog)` prints it). -/
theorem prog_eq : prog =
    [
      .xchg "_" (Ref.at "current" .cpu) (.add .cpu (.lit 1)),   -- 0
      .xchg "_" (Ref.at "state" (.add .cpu (.lit 1))) (.lit 1),   -- 1
      .br .tt 245,   -- 2
      .choose "op" (.lit 8),   -- 3
      .br (.eq (.var "op") (.lit 0)) 50,   -- 4
      .br (.eq (.var "hr") (.lit 0)) 49,   -- 5
      .assign "tok" (.add .cpu (.lit 1)),   -- 6
      .assign "r" (.lit 1),   -- 7
      .br (.lt (.var "r") (.add (.sym "UNIX_NAMES_MAX" 64) (.lit 1))) 15,   -- 8
      .cas "ok" (Ref.at "nst" (.var "r")) (.lit 0) (.var "tok"),   -- 9
      .br (.eq (.var "ok") (.lit 0)) 13,   -- 10
      .jmp 16,   -- 11
      .jmp 13,   -- 12
      .assign "r" (.add (.var "r") (.lit 1)),   -- 13
      .jmp 8,   -- 14
      .assign "r" (.lit 0),   -- 15
      .br (.ne (.var "r") (.lit 0)) 48,   -- 16
      .choose "key" (.lit 110680464442257309696),   -- 17
      .assign "key" (.add (.var "key") (.lit 1)),   -- 18
      .assign "l" (.lit 0),   -- 19
      .assign "me" .cpu,   -- 20
      .load "self" (Ref.at "current" (.var "me")),   -- 21
      .br .tt 28,   -- 22
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 23
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 27,   -- 24
      .jmp 28,   -- 25
      .jmp 27,   -- 26
      .jmp 22,   -- 27
      .assign "dup" (.lit 0),   -- 28
      .assign "j" (.lit 1),   -- 29
      .br (.lt (.var "j") (.add (.sym "UNIX_NAMES_MAX" 64) (.lit 1))) 37,   -- 30
      .load "k2" (Ref.at "nkey" (.var "j")),   -- 31
      .br (.eq (.var "k2") (.var "key")) 35,   -- 32
      .assign "dup" (.lit 1),   -- 33
      .jmp 35,   -- 34
      .assign "j" (.add (.var "j") (.lit 1)),   -- 35
      .jmp 30,   -- 36
      .br (.ne (.var "dup") (.lit 0)) 40,   -- 37
      .assign "x" (.sym "ERR(EADDRINUSE)" 18446744073709551518),   -- 38
      .jmp 42,   -- 39
      .xchg "_" (Ref.at "nkey" (.var "r")) (.var "key"),   -- 40
      .assign "x" (.lit 0),   -- 41
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 42
      .br (.ne (.var "x") (.lit 0)) 46,   -- 43
      .xchg "_" (Ref.at "nst" (.var "r")) (.lit 0),   -- 44
      .jmp 47,   -- 45
      .assign "hr" (.var "r"),   -- 46
      .jmp 48,   -- 47
      .jmp 49,   -- 48
      .jmp 244,   -- 49
      .br (.eq (.var "op") (.lit 1)) 60,   -- 50
      .br (.ne (.var "hr") (.lit 0)) 59,   -- 51
      .assign "r" (.var "hr"),   -- 52
      .choose "bl" (.lit 35),   -- 53
      .br (.lt (.sym "UNIX_BACKLOG_MAX" 32) (.var "bl")) 57,   -- 54
      .assign "bl" (.sym "UNIX_BACKLOG_MAX" 32),   -- 55
      .jmp 57,   -- 56
      .xchg "_" (Ref.at "nbl" (.var "r")) (.var "bl"),   -- 57
      .jmp 59,   -- 58
      .jmp 244,   -- 59
      .br (.eq (.var "op") (.lit 2)) 107,   -- 60
      .br (.ne (.var "hr") (.lit 0)) 106,   -- 61
      .assign "r" (.var "hr"),   -- 62
      .assign "hr" (.lit 0),   -- 63
      .assign "l" (.lit 0),   -- 64
      .assign "me" .cpu,   -- 65
      .load "self" (Ref.at "current" (.var "me")),   -- 66
      .br .tt 73,   -- 67
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 68
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 72,   -- 69
      .jmp 73,   -- 70
      .jmp 72,   -- 71
      .jmp 67,   -- 72
      .xchg "_" (Ref.at "nkey" (.var "r")) (.lit 0),   -- 73
      .xchg "_" (Ref.at "nbl" (.var "r")) (.lit 0),   -- 74
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 75
      .fetchAdd "_" (Ref.at "nseq" (.var "r")) (.lit 1),   -- 76
      .assign "e" (.lit 0),   -- 77
      .assign "j" (.lit 0),   -- 78
      .br (.lt (.var "j") (.sym "UNIX_BACKLOG_MAX" 32)) 86,   -- 79
      .xchg "e" (Ref.at "q" (.add (.mul (.var "r") (.sym "UNIX_BACKLOG_MAX" 32)) (.var "j"))) (.lit 0),   -- 80
      .br (.ne (.var "e") (.lit 0)) 84,   -- 81
      .jmp 86,   -- 82
      .jmp 84,   -- 83
      .assign "j" (.add (.var "j") (.lit 1)),   -- 84
      .jmp 79,   -- 85
      .br (.ne (.var "e") (.lit 0)) 104,   -- 86
      .assign "g" (.var "e"),   -- 87
      .load "ov" (Ref.at "refs" (.var "g")),   -- 88
      .cas "sn" (Ref.at "refs" (.var "g")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 89
      .br (.ne (.var "sn") (.var "ov")) 94,   -- 90
      .assign "ov" (.var "sn"),   -- 91
      .cas "sn" (Ref.at "refs" (.var "g")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 92
      .jmp 90,   -- 93
      .assign "e" (.lit 0),   -- 94
      .assign "j" (.lit 0),   -- 95
      .br (.lt (.var "j") (.sym "UNIX_BACKLOG_MAX" 32)) 103,   -- 96
      .xchg "e" (Ref.at "q" (.add (.mul (.var "r") (.sym "UNIX_BACKLOG_MAX" 32)) (.var "j"))) (.lit 0),   -- 97
      .br (.ne (.var "e") (.lit 0)) 101,   -- 98
      .jmp 103,   -- 99
      .jmp 101,   -- 100
      .assign "j" (.add (.var "j") (.lit 1)),   -- 101
      .jmp 96,   -- 102
      .jmp 86,   -- 103
      .xchg "_" (Ref.at "nst" (.var "r")) (.lit 0),   -- 104
      .jmp 106,   -- 105
      .jmp 244,   -- 106
      .br (.eq (.var "op") (.lit 3)) 120,   -- 107
      .br (.eq (.var "hp") (.lit 0)) 119,   -- 108
      .choose "p" (.lit 3),   -- 109
      .br (.ne (.var "p") (.lit 0)) 118,   -- 110
      .cas "ok" (Ref.at "refs" (.var "p")) (.lit 0) (.lit 1),   -- 111
      .br (.eq (.var "ok") (.lit 0)) 117,   -- 112
      .assign "hp" (.var "p"),   -- 113
      .fetchAdd "_" (Ref.at "refs" (.var "hp")) (.lit 1),   -- 114
      .fetchAdd "_" (Ref.at "ext" (.var "hp")) (.lit 1),   -- 115
      .jmp 117,   -- 116
      .jmp 118,   -- 117
      .jmp 119,   -- 118
      .jmp 244,   -- 119
      .br (.eq (.var "op") (.lit 4)) 134,   -- 120
      .br (.eq (.var "hp") (.lit 0)) 133,   -- 121
      .choose "p" (.lit 3),   -- 122
      .br (.ne (.var "p") (.lit 0)) 132,   -- 123
      .load "ev" (Ref.at "ext" (.var "p")),   -- 124
      .br (.ne (.var "ev") (.lit 0)) 131,   -- 125
      .cas "ok" (Ref.at "ext" (.var "p")) (.var "ev") (.sub (.var "ev") (.lit 1)),   -- 126
      .br (.eq (.var "ok") (.var "ev")) 130,   -- 127
      .assign "hp" (.var "p"),   -- 128
      .jmp 130,   -- 129
      .jmp 131,   -- 130
      .jmp 132,   -- 131
      .jmp 133,   -- 132
      .jmp 244,   -- 133
      .br (.eq (.var "op") (.lit 5)) 145,   -- 134
      .br (.ne (.var "hp") (.lit 0)) 144,   -- 135
      .load "ov" (Ref.at "refs" (.var "hp")),   -- 136
      .cas "sn" (Ref.at "refs" (.var "hp")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 137
      .br (.ne (.var "sn") (.var "ov")) 142,   -- 138
      .assign "ov" (.var "sn"),   -- 139
      .cas "sn" (Ref.at "refs" (.var "hp")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 140
      .jmp 138,   -- 141
      .assign "hp" (.lit 0),   -- 142
      .jmp 144,   -- 143
      .jmp 244,   -- 144
      .br (.eq (.var "op") (.lit 6)) 207,   -- 145
      .br (.ne (.var "hp") (.lit 0)) 206,   -- 146
      .assign "e" (.var "hp"),   -- 147
      .choose "key" (.lit 110680464442257309696),   -- 148
      .assign "key" (.add (.var "key") (.lit 1)),   -- 149
      .assign "l" (.lit 0),   -- 150
      .assign "me" .cpu,   -- 151
      .load "self" (Ref.at "current" (.var "me")),   -- 152
      .br .tt 159,   -- 153
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 154
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 158,   -- 155
      .jmp 159,   -- 156
      .jmp 158,   -- 157
      .jmp 153,   -- 158
      .assign "r" (.lit 0),   -- 159
      .assign "j" (.lit 1),   -- 160
      .br (.lt (.var "j") (.add (.sym "UNIX_NAMES_MAX" 64) (.lit 1))) 168,   -- 161
      .load "k2" (Ref.at "nkey" (.var "j")),   -- 162
      .br (.eq (.var "k2") (.var "key")) 166,   -- 163
      .assign "r" (.var "j"),   -- 164
      .jmp 166,   -- 165
      .assign "j" (.add (.var "j") (.lit 1)),   -- 166
      .jmp 161,   -- 167
      .assign "x" (.sym "ERR(ECONNREFUSED)" 18446744073709551505),   -- 168
      .br (.ne (.var "r") (.lit 0)) 198,   -- 169
      .load "bl" (Ref.at "nbl" (.var "r")),   -- 170
      .br (.ne (.var "bl") (.lit 0)) 197,   -- 171
      .assign "cn" (.lit 0),   -- 172
      .assign "hf" (.lit 0),   -- 173
      .assign "fj" (.lit 0),   -- 174
      .assign "j" (.lit 0),   -- 175
      .br (.lt (.var "j") (.sym "UNIX_BACKLOG_MAX" 32)) 187,   -- 176
      .load "c" (Ref.at "q" (.add (.mul (.var "r") (.sym "UNIX_BACKLOG_MAX" 32)) (.var "j"))),   -- 177
      .br (.ne (.var "c") (.lit 0)) 181,   -- 178
      .assign "cn" (.add (.var "cn") (.lit 1)),   -- 179
      .jmp 185,   -- 180
      .br (.eq (.var "hf") (.lit 0)) 185,   -- 181
      .assign "fj" (.var "j"),   -- 182
      .assign "hf" (.lit 1),   -- 183
      .jmp 185,   -- 184
      .assign "j" (.add (.var "j") (.lit 1)),   -- 185
      .jmp 176,   -- 186
      .assign "x" (.var "r"),   -- 187
      .br (.and (.ne (.var "hf") (.lit 0)) (.lt (.var "cn") (.var "bl"))) 196,   -- 188
      .fetchAdd "s" (Ref.at "nstamp" (.var "r")) (.lit 1),   -- 189
      .xchg "_" (Ref.at "qs" (.add (.mul (.var "r") (.sym "UNIX_BACKLOG_MAX" 32)) (.var "fj"))) (.var "s"),   -- 190
      .cas "ok" (Ref.at "q" (.add (.mul (.var "r") (.sym "UNIX_BACKLOG_MAX" 32)) (.var "fj"))) (.lit 0) (.var "e"),   -- 191
      .br (.eq (.var "ok") (.lit 0)) 195,   -- 192
      .assign "x" (.lit 0),   -- 193
      .jmp 195,   -- 194
      .jmp 196,   -- 195
      .jmp 197,   -- 196
      .jmp 198,   -- 197
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 198
      .br (.eq (.var "x") (.lit 0)) 202,   -- 199
      .fetchAdd "_" (Ref.at "nseq" (.var "r")) (.lit 1),   -- 200
      .jmp 202,   -- 201
      .br (.eq (.var "x") (.lit 0)) 205,   -- 202
      .assign "hp" (.lit 0),   -- 203
      .jmp 205,   -- 204
      .jmp 206,   -- 205
      .jmp 244,   -- 206
      .br (.eq (.var "hp") (.lit 0)) 244,   -- 207
      .choose "r" (.add (.sym "UNIX_NAMES_MAX" 64) (.lit 1)),   -- 208
      .assign "l" (.lit 0),   -- 209
      .assign "me" .cpu,   -- 210
      .load "self" (Ref.at "current" (.var "me")),   -- 211
      .br .tt 218,   -- 212
      .cas "old" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0) (.var "self"),   -- 213
      .br (.eq (.var "old") (.sym "THREAD_NONE" 0)) 217,   -- 214
      .jmp 218,   -- 215
      .jmp 217,   -- 216
      .jmp 212,   -- 217
      .assign "hb" (.lit 0),   -- 218
      .assign "bj" (.lit 0),   -- 219
      .assign "bs" (.lit 0),   -- 220
      .assign "j" (.lit 0),   -- 221
      .br (.lt (.var "j") (.sym "UNIX_BACKLOG_MAX" 32)) 234,   -- 222
      .load "c" (Ref.at "q" (.add (.mul (.var "r") (.sym "UNIX_BACKLOG_MAX" 32)) (.var "j"))),   -- 223
      .br (.ne (.var "c") (.lit 0)) 232,   -- 224
      .load "s" (Ref.at "qs" (.add (.mul (.var "r") (.sym "UNIX_BACKLOG_MAX" 32)) (.var "j"))),   -- 225
      .br (.or (.eq (.var "hb") (.lit 0)) (.lt (.var "s") (.var "bs"))) 231,   -- 226
      .assign "bj" (.var "j"),   -- 227
      .assign "bs" (.var "s"),   -- 228
      .assign "hb" (.lit 1),   -- 229
      .jmp 231,   -- 230
      .jmp 232,   -- 231
      .assign "j" (.add (.var "j") (.lit 1)),   -- 232
      .jmp 222,   -- 233
      .assign "e" (.lit 0),   -- 234
      .br (.ne (.var "hb") (.lit 0)) 238,   -- 235
      .xchg "e" (Ref.at "q" (.add (.mul (.var "r") (.sym "UNIX_BACKLOG_MAX" 32)) (.var "bj"))) (.lit 0),   -- 236
      .jmp 238,   -- 237
      .xchg "_" (Ref.at "owner" (.var "l")) (.sym "THREAD_NONE" 0),   -- 238
      .br (.ne (.var "e") (.lit 0)) 242,   -- 239
      .fetchAdd "_" (Ref.at "nseq" (.var "r")) (.lit 1),   -- 240
      .jmp 242,   -- 241
      .assign "hp" (.var "e"),   -- 242
      .jmp 244,   -- 243
      .jmp 2   -- 244
    ] := by
  decide

end Files.Unixname
