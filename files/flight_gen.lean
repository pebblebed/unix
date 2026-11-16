-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import files.flight_inv

/-! The printer's entry point for files/flight.c, kept apart from the
proof modules so that an edit to model/Print.lean rebuilds the
generators alone (HACKING.md, "Build times"). It imports
files/flight_inv.lean, the invariant and its step theorem, so no C is
emitted from a failed proof.

What is emitted is flight.lean's three operations (`park`, `take`,
`drop`), not its `test`. A cell is `c` in the model, a number, and
`struct file **` in the C: the cell's word is `*c`. A file is a
number in the model and `struct file *` in the C; its count is
`f->refs`, which only `file_put` (files/vnode.c, by its text here)
touches. No word is plain: a cell is exchanged and compared-and-
swapped, with no lock. -/

namespace Files.Flight
open Model

def ctx : Ctx where
  global  := fun g => g
  indexed := fun g i => if g = "cell" then s!"*{i}" else s!"{i}->{g}"
  prim    := fun q => s!"{q}()"
  localType := fun x => if x = "c" then "struct file **" else "struct file *"
  wordType := fun g => if g = "cell" then "struct file *" else "uint64_t"
  indexType := fun g => if g = "cell" then "struct file **" else "struct file *"
  plain := fun _ => False

def parkFn : Fn :=
  { name := "flight_park", params := "struct file **c, struct file *f",
    paramNames := ["c", "f"], body := park,
    retType := "struct file *", retVal := some (.var "old") }
def takeFn : Fn :=
  { name := "flight_take", params := "struct file **c", paramNames := ["c"],
    body := take, retType := "struct file *", retVal := some (.var "f") }
def dropFn : Fn :=
  { name := "flight_drop", params := "struct file **c", paramNames := ["c"],
    body := drop, retType := "void" }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/flight.lean by `lake build flight_gen`. Do not
 * edit. The Lean files hold the three operations on a cell of a
 * message in flight, the proofs (flight_inv: flight_count,
 * freed_unnamed, cell_live, held_live, take_empties, park_fills,
 * park_refused, and flight_tso, the same under x86-TSO: the program
 * has no plain store) and the printer that produced this text.
 * file_put is files/vnode.c's.
 */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include \"files/vfs.h\"
#include \"files/unix.h\"
"

end Files.Flight

def main : IO Unit :=
  IO.print (Model.emit Files.Flight.ctx Files.Flight.header
    [Files.Flight.parkFn, Files.Flight.takeFn, Files.Flight.dropFn])
