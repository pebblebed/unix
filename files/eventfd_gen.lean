-- Copyright 2026 Pebblebed Management Company, LLC.
import model.Print
import files.eventfd_inv

/-! The printer's entry point for files/eventfd.c, kept apart from the
proof modules so that an edit to model/Print.lean rebuilds the
generators alone (HACKING.md, "Build times"). It imports
files/eventfd_inv.lean, the invariant and its step theorem, so no C
is emitted from a failed proof.

What is emitted is eventfd.lean's three operations (`read`, `write`,
`poll`), not its `test`. The calls print their text: the wait
(sleepq_wait on the channel and its sequence word) and the wake
(`eventfd_wake`) are files/eventfd_prims.h's, trusted
(arch/x86_64/INVARIANTS.md). An eventfd is `e` in the model, a number,
and `struct eventfd *` in the C; a word of eventfd `e` is `e->word`.
Neither word is plain: the count is loaded and exchanged, the
sequence word loaded by the wait and counted up by the wake, with no
lock, so both are atomic. -/

namespace Files.Eventfd
open Model

def ctx : Ctx where
  global  := fun g => g
  indexed := fun g i => s!"{i}->{g}"
  prim    := fun q => s!"{q}()"
  localType := fun x => if x = "e" then "struct eventfd *" else "uint64_t"
  wordType := fun _ => "uint64_t"
  indexType := fun _ => "struct eventfd *"
  plain := fun _ => False

def readFn : Fn :=
  { name := "eventfd_read", params := "struct eventfd *e, uint64_t nb",
    paramNames := ["e", "nb"], body := read,
    retType := "uint64_t", retVal := some (.var "r"), extraLocals := ["ws"] }
def writeFn : Fn :=
  { name := "eventfd_write", params := "struct eventfd *e, uint64_t v, uint64_t nb",
    paramNames := ["e", "v", "nb"], body := write,
    retType := "uint64_t", retVal := some (.var "r"), extraLocals := ["ws"] }
def pollFn : Fn :=
  { name := "eventfd_poll", params := "struct eventfd *e", paramNames := ["e"],
    body := poll, retType := "uint64_t", retVal := some (.var "ev") }

def header : String :=
"/* Copyright 2026 Pebblebed Management Company, LLC.
 * Generated from files/eventfd.lean by `lake build eventfd_gen`. Do
 * not edit. The Lean files hold the eventfd's operations, the proofs
 * (eventfd_inv: count_le, count_step, read_ret,
 * no_lost_wakeup_reader and _writer, owe_paid, and eventfd_tso, the
 * same under x86-TSO: the program has no plain store) and the
 * printer that produced this text. The wait and the wake are
 * files/eventfd_prims.h's; files/eventfd_alloc.c makes an eventfd
 * and its open file and frees it, trusted.
 */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include \"files/eventfd_prims.h\"
#include \"syscall/syscall.h\"
"

end Files.Eventfd

def main : IO Unit :=
  IO.print (Model.emit Files.Eventfd.ctx Files.Eventfd.header
    [Files.Eventfd.readFn, Files.Eventfd.writeFn, Files.Eventfd.pollFn])
