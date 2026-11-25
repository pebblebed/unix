-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Sem
import model.Tactics
import model.Count

/-!
# files/flight.lean

Descriptors in flight (files/INVARIANTS.md, "file_ops", local socket;
PLAN.md, n2f): the program. A message queued on a local socket may
carry open files (SCM_RIGHTS). Each is a reference to the file that is
neither a descriptor slot's nor a CPU's: it is held by a *cell*, a
word of the message, from the send that parked it to the receive that
takes it, or to the close that drops it. This module is the three
operations on a cell, and files/flight_inv.lean proves that a cell is
a counted holder like any other.

The model's words: `refs f`, file `f`'s count (files/vfs.h, struct
file's `refs`); `cell i`, cell `i` (0 empty, else a file); and `ext
f`, proof only, the references to `f` the rest of the kernel keeps
(the descriptor tables' slots: files/fdg.lean has their theorem, and
this module takes them as a number, as files/vnode.lean does).

## The operations

`old = flight_park(c, f)`: one compare-and-swap of an empty cell for
`f`. It answers what the cell held: 0, and the caller's reference to
`f` is now the cell's; or the file already there, and the caller keeps
its reference (a message's cells are its sender's alone until the
message is queued, so the kernel's callers always park into an empty
cell; the answer is what makes the operation safe on its own).

`f = flight_take(c)`: one exchange of the cell for empty. The file it
held, whose reference is now the caller's, or 0. Two takers of one
cell cannot both get the file.

`flight_drop(c)`: a take, and `file_put` of what it took.

There is no lock and no plain store: every write of a cell is a
compare-and-swap or an exchange, and of a count an atomic add or
`file_put`'s compare-and-swap (files/fdg.lean's `decr`, the text of
files/vnode.c's file_put on the count). So the theorems hold of
x86-TSO runs by `Model.ReachT_storeFree`.

## The test

Every CPU, forever, with one hand (`f`, 0 when empty). Empty: it makes
a file (a count taken from 0 to 1: file_new), or takes back a
reference kept elsewhere (a descriptor's, as fd_lookup hands one out),
or takes a cell's file, or drops a cell. Holding a file: it takes a
second reference and gives it to the rest of the kernel (file_get,
then an install), or gives its own (fd_install), or parks it in a
cell, or puts it. Which, and which file and which cell, the
environment chooses.
-/

set_option warningAsError true

namespace Files.Flight
open Model

/-- Files are 1..NF and cells 0..NC-1 in the test. -/
def NF : Nat := 2
def NC : Nat := 3

def v (x : String) : Expr := .var x

def refsOf (e : Expr) : Ref := Ref.at "refs" e
def cellOf (e : Expr) : Ref := Ref.at "cell" e
def extOf (e : Expr) : Ref := Ref.at "ext" e

/-- A statement list as a sequence. -/
def seqs : List Stmt → Stmt
  | [] => .skip
  | [s] => s
  | s :: r => .seq s (seqs r)

/-- An atomic decrement, as a compare-and-swap loop (files/fdg.lean's
`decr`): `ov` is the value the successful exchange replaced. -/
def decr (r : Ref) : Stmt := seqs [
  .load "ov" r,
  .cas "sn" r (v "ov") (.sub (v "ov") (.lit 1)),
  .«while» (.ne (v "sn") (v "ov"))
    (.seq (.assign "ov" (v "sn")) (.cas "sn" r (v "ov") (.sub (v "ov") (.lit 1))))]

/-- files/vnode.c's `file_get` and `file_put` on the count, as
files/fdg.lean has them. -/
def fileGet (x : String) : Stmt := .call s!"file_get({x})" (.fetchAdd "_" (refsOf (v x)) (.lit 1))
def filePut (x : String) : Stmt := .call s!"file_put({x})" (decr (refsOf (v x)))

/-- `old = flight_park(c, f)`. -/
def park : Stmt := .cas "old" (cellOf (v "c")) (.lit 0) (v "f")

/-- `f = flight_take(c)`. -/
def take : Stmt := .xchg "f" (cellOf (v "c")) (.lit 0)

/-- `flight_drop(c)`. -/
def drop : Stmt := seqs [
  .xchg "g" (cellOf (v "c")) (.lit 0),
  .ite (.ne (v "g") (.lit 0)) (filePut "g") .skip]

/-- What every CPU in the proof runs, forever. -/
def test : Stmt :=
  .«while» .tt (seqs [
    .choose "op" (.lit 4),
    .ite (.eq (v "f") (.lit 0))
      (.ite (.eq (v "op") (.lit 0))
        (seqs [                                       -- a file made
          .choose "x" (.lit (NF + 1)),
          .ite (.ne (v "x") (.lit 0))
            (seqs [.cas "old" (refsOf (v "x")) (.lit 0) (.lit 1),
                   .ite (.eq (v "old") (.lit 0)) (.assign "f" (v "x")) .skip])
            .skip])
        (.ite (.eq (v "op") (.lit 1))
          (seqs [                                     -- a reference kept elsewhere, taken back
            .choose "x" (.lit (NF + 1)),
            .ite (.ne (v "x") (.lit 0))
              (seqs [.load "e" (extOf (v "x")),
                     .ite (.ne (v "e") (.lit 0))
                       (seqs [.cas "old" (extOf (v "x")) (v "e") (.sub (v "e") (.lit 1)),
                              .ite (.eq (v "old") (v "e")) (.assign "f" (v "x")) .skip])
                       .skip])
              .skip])
          (.ite (.eq (v "op") (.lit 2))
            (seqs [.choose "c" (.lit NC), .call "f = flight_take(c)" take])
            (seqs [.choose "c" (.lit NC), .call "flight_drop(c)" drop]))))
      (.ite (.eq (v "op") (.lit 0))
        (seqs [fileGet "f", .fetchAdd "_" (extOf (v "f")) (.lit 1)])
        (.ite (.eq (v "op") (.lit 1))
          (seqs [.fetchAdd "_" (extOf (v "f")) (.lit 1), .assign "f" (.lit 0)])
          (.ite (.eq (v "op") (.lit 2))
            (seqs [.choose "c" (.lit NC), .call "old = flight_park(c, f)" park,
                   .ite (.eq (v "old") (.lit 0)) (.assign "f" (.lit 0)) .skip])
            (seqs [filePut "f", .assign "f" (.lit 0)]))))])

def prog : List Instr := compile test 0

set_option maxRecDepth 16000 in
/-- The flat form, so pcs can be named in the invariant
(`#eval IO.println (progEqSource prog)` prints it). -/
theorem prog_eq : prog =
    [
      .br .tt 62,   -- 0
      .choose "op" (.lit 4),   -- 1
      .br (.eq (.var "f") (.lit 0)) 39,   -- 2
      .br (.eq (.var "op") (.lit 0)) 12,   -- 3
      .choose "x" (.lit 3),   -- 4
      .br (.ne (.var "x") (.lit 0)) 11,   -- 5
      .cas "old" (Ref.at "refs" (.var "x")) (.lit 0) (.lit 1),   -- 6
      .br (.eq (.var "old") (.lit 0)) 10,   -- 7
      .assign "f" (.var "x"),   -- 8
      .jmp 10,   -- 9
      .jmp 11,   -- 10
      .jmp 38,   -- 11
      .br (.eq (.var "op") (.lit 1)) 24,   -- 12
      .choose "x" (.lit 3),   -- 13
      .br (.ne (.var "x") (.lit 0)) 23,   -- 14
      .load "e" (Ref.at "ext" (.var "x")),   -- 15
      .br (.ne (.var "e") (.lit 0)) 22,   -- 16
      .cas "old" (Ref.at "ext" (.var "x")) (.var "e") (.sub (.var "e") (.lit 1)),   -- 17
      .br (.eq (.var "old") (.var "e")) 21,   -- 18
      .assign "f" (.var "x"),   -- 19
      .jmp 21,   -- 20
      .jmp 22,   -- 21
      .jmp 23,   -- 22
      .jmp 38,   -- 23
      .br (.eq (.var "op") (.lit 2)) 28,   -- 24
      .choose "c" (.lit 3),   -- 25
      .xchg "f" (Ref.at "cell" (.var "c")) (.lit 0),   -- 26
      .jmp 38,   -- 27
      .choose "c" (.lit 3),   -- 28
      .xchg "g" (Ref.at "cell" (.var "c")) (.lit 0),   -- 29
      .br (.ne (.var "g") (.lit 0)) 38,   -- 30
      .load "ov" (Ref.at "refs" (.var "g")),   -- 31
      .cas "sn" (Ref.at "refs" (.var "g")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 32
      .br (.ne (.var "sn") (.var "ov")) 37,   -- 33
      .assign "ov" (.var "sn"),   -- 34
      .cas "sn" (Ref.at "refs" (.var "g")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 35
      .jmp 33,   -- 36
      .jmp 38,   -- 37
      .jmp 61,   -- 38
      .br (.eq (.var "op") (.lit 0)) 43,   -- 39
      .fetchAdd "_" (Ref.at "refs" (.var "f")) (.lit 1),   -- 40
      .fetchAdd "_" (Ref.at "ext" (.var "f")) (.lit 1),   -- 41
      .jmp 61,   -- 42
      .br (.eq (.var "op") (.lit 1)) 47,   -- 43
      .fetchAdd "_" (Ref.at "ext" (.var "f")) (.lit 1),   -- 44
      .assign "f" (.lit 0),   -- 45
      .jmp 61,   -- 46
      .br (.eq (.var "op") (.lit 2)) 54,   -- 47
      .choose "c" (.lit 3),   -- 48
      .cas "old" (Ref.at "cell" (.var "c")) (.lit 0) (.var "f"),   -- 49
      .br (.eq (.var "old") (.lit 0)) 53,   -- 50
      .assign "f" (.lit 0),   -- 51
      .jmp 53,   -- 52
      .jmp 61,   -- 53
      .load "ov" (Ref.at "refs" (.var "f")),   -- 54
      .cas "sn" (Ref.at "refs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 55
      .br (.ne (.var "sn") (.var "ov")) 60,   -- 56
      .assign "ov" (.var "sn"),   -- 57
      .cas "sn" (Ref.at "refs" (.var "f")) (.var "ov") (.sub (.var "ov") (.lit 1)),   -- 58
      .jmp 56,   -- 59
      .assign "f" (.lit 0),   -- 60
      .jmp 0   -- 61
    ] := by
  decide

end Files.Flight
